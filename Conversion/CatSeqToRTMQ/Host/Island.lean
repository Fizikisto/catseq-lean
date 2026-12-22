import CatSeq.Analysis.Control
import Conversion.CatSeqToScheduling.Bounds
import Conversion.CatSeqToRTMQ.Schedule.Projection
import Conversion.CatSeqToRTMQ.Host.Setup
import RTMQ.Conversion.ScheduleToMachine.IslandScheduler

/-! Choose Host slots before accepting placement. The same slots determine
setup time, bound reference packets and the eventual relocation layout. -/
namespace CatSeq.Source
open RTMQ.IR RTMQ.Spec Template Conversion.CatSeqToRTMQ.Host

variable {s : Schema} {r : Rig}
private def ticks (n : Nat) : Time s := .fixed ⟨n⟩

/-- One instruction group. Its last instruction commits the merged writes.
Preparation immediately precedes the issue. -/
structure Packet (r : Rig) (s : Schema) where
  private mk ::
  desired : Time s
  issue : Time s
  plan : PeripheralPlan
  work : List (Materialization s)
  present : work.flatMap Materialization.slots ≠ []
  staged : BitVec 4
  call : Option (CallEdge r s) := none

def Packet.setup (p : Packet r s) := p.work.flatMap Materialization.slots
def Packet.prep (p : Packet r s) := (p.work.map Materialization.cost).sum - 1
def Packet.budget (p : Packet r s) :=
  TimedOp.Budget.peripheral .commit {p.plan with prepare := []} p.prep
def Packet.start (p : Packet r s) := p.issue - ticks p.prep
def Packet.stop (p : Packet r s) := p.issue + ticks 1

def Packet.bind (p : Packet r s) (b : Binding s) : PeripheralPlan :=
  {p.plan with prepare := (p.setup.map (Setup.eval b)).dropLast
               issue := (p.setup.getLast p.present).eval b}

theorem Packet.bound_words (p : Packet r s) (b : Binding s) :
    (p.bind b).words = p.setup.map (Setup.eval b) := by
  have eq := congrArg (List.map (Setup.eval b)) (List.dropLast_concat_getLast
    (show p.setup ≠ [] from p.present))
  simpa only [List.map_append,List.map_singleton,List.map_dropLast] using! eq

theorem Packet.prep_bind (p : Packet r s) (b : Binding s) :
    (p.bind b).prepare.length = p.prep := by
  simp only [bind, List.length_dropLast, List.length_map, setup, Materialization.accounted, prep]

private def packet (desired issue : Time s) (plan : PeripheralPlan) (work : List (Materialization s))
    (call : Option (CallEdge r s)) (staged : BitVec 4 := 0) : Except String (Packet r s) :=
  if h : work.flatMap Materialization.slots = [] then .error "empty calendar interval"
  else .ok ⟨desired,issue,plan,work,h,staged,call⟩

def Packet.ports (p : Packet r s) := p.staged ||| p.plan.updatePorts

private def protects (p q : Packet r s) :=
  p.plan.updatePorts &&& q.ports == 0 ||
    (p.issue + ticks parUpdCycles).precedes q.start

private def fits (first last : Time s) : List (Packet r s) → Bool
  | [] => first.precedes last
  | p :: ps => first.precedes p.start && ps.all (protects p) && fits p.stop last ps

/-- Times in this predicate are concrete signed ticks. -/
def FitsAt (b : Binding s) (first last : Int) : List (Packet r s) → Prop
  | [] => first ≤ last
  | p :: ps =>
    first + p.prep ≤ (p.issue.eval b).cycles ∧
      (∀ q ∈ ps, p.plan.updatePorts &&& q.ports ≠ 0 →
        (p.issue.eval b).cycles + parUpdCycles ≤ (q.start.eval b).cycles) ∧
      FitsAt b ((p.issue.eval b).cycles + 1) last ps

private theorem fits_sound (b : Binding s) (first last : Time s) (ps : List (Packet r s))
    (h : fits first last ps = true) :
    FitsAt b (first.eval b).cycles (last.eval b).cycles ps := by
  induction ps generalizing first with
  | nil => exact Time.precedes_sound h b
  | cons p ps ih =>
    simp only [fits, Bool.and_eq_true] at h
    have start := Time.precedes_sound h.1.1 b
    have rest := ih p.stop h.2
    simp only [Packet.start, Packet.stop, ticks, Time.eval_sub, Time.eval_add, Time.eval_fixed] at start rest
    change (first.eval b).cycles ≤ (p.issue.eval b).cycles - (p.prep : Int) at start
    refine ⟨by omega, ?_, rest⟩
    intro q mem shared
    have gap := List.all_eq_true.mp h.1.2 q mem
    simp [protects] at gap
    simpa [ticks] using! Time.precedes_sound (gap.resolve_left shared) b

private structure Draft (r : Rig) (s : Schema) where
  exit : BoardCarry r s
  kind : BoardKind
  rows : List (ProjectedWrite r s kind × Packet r s × List (Capture s × List CsrAddr))

private def encodeRow (w : ProjectedWrite r s k) :
    Except String (ProjectedWrite r s k × Packet r s × List (Capture s × List CsrAddr)) := do
    let some plan := lowerBoardOp _ w.timed.payload 19 | throw "unsupported board operation"
    let setup ← w.captures.mapM fun x => do return (x, ← lowerCapture x)
    let p ← packet w.desired w.issue plan (setup.flatMap Prod.snd ++ plan.words.map .fixed) w.call
    return (w,p,setup.map fun (x,xs) => (x,varyingRows xs))

private def encodeWrites (i : BoardId r) (writes : List (ProjectedWrite r s r.boards[i].kind))
    (exit : BoardCarry r s) : Except String (Draft r s) := do
  let plan ← writes.mapM encodeRow
  return ⟨exit,r.boards[i].kind,plan⟩

private def packets (i : BoardId r) (t : UserTrace r {schema := s} (Time s))
    (entry : BoardCarry r s) : Except String (Draft r s) := do
  let (writes,exit) ← projectBoard i t entry
  encodeWrites i writes exit

private def staging (b : Binding s) (x : Capture s) :
    (k : BoardKind) → Except String (BoardOp k)
  | .rwg _ => pure (.rwgStage x.lane (x.concrete b))
  | _ => throw "capture requires RWG"

abbrev Captures (s : Schema) :=
  Std.HashMap (Nat × Nat) (Capture s × List CsrAddr)

open RTMQ.Lowering.IslandScheduler in
def recover (cs : Captures s) (due : Nat) :
    Work → Except String (List (Materialization s))
  | .words ws => pure (ws.map .fixed)
  | .tone rows => do
    let parts ← rows.mapM fun row => do
      let some (c,_) := cs[(due,row.lane.val)]? | throw "missing scheduled RF operands"
      lowerRow c row
    return parts.flatten
  | .call .. | .transfer .. => throw "unexpected transfer in peripheral placement"

open RTMQ.Lowering.IslandScheduler

private structure GapState (s : Schema) where
  left : Time s
  prev : Nat := 0
  width : Nat := 0
  splitAt : Nat := 0
  pending : Array (CalendarEntry Work) := #[]
  out : List (CalendarEntry Work × Time s) := []

private def addInterval (commits : Std.TreeMap Nat (Packet r s)) (state : GapState s)
    (key : Nat) (row : CalendarEntry Work) : GapState s := Id.run do
  let wider := key - state.prev > state.width
  let split := if wider then key else state.splitAt
  let pending := state.pending.push row
  let stop := key + row.length
  if let some p := commits[key]? then
    let right := p.issue - ticks key
    let mut out := state.out
    for interval in pending do
      out := (interval,if interval.start.b < split then state.left else right) :: out
    return {left := right, prev := stop, splitAt := stop, out}
  return {state with prev := stop, splitAt := split, pending, width := if wider then key - state.prev else state.width}

/-- Between commits, put the symbolic residual in the widest free interval.
The minimum layout already contains operand costs and port protection.
An early preload can stay with the left commit, a late mask setup with the
right one. Never stretch inside a calendar row. The delivery-specific TIM
limit applies to the full residual, not just to the excess over its minimum. -/
private def expandGaps (origin : Time s) (commits : Std.TreeMap Nat (Packet r s))
    (calendar : Calendar Work) : Except String (List (CalendarEntry Work × Time s)) := do
  let state := calendar.foldl (addInterval commits) {left := ticks 0 - origin}
  unless state.pending.isEmpty do throw "unanchored calendar interval"
  return state.out

open RTMQ.Lowering.IslandScheduler in
def stagedPorts : Work → BitVec 4
  | .tone rows => rows.foldl (fun bits row => bits ||| (1 <<< (row.lane.val / 32))) 0
  | _ => 0

private abbrev Placed (r : Rig) (s : Schema) :=
  List (Packet r s) × Option (Nat × Nat × Time s)

private def placeRow (commits : Std.TreeMap Nat (Packet r s)) (cs : Captures s)
    (state : Placed r s) (item : CalendarEntry Work × Time s) :
    Except String (Placed r s) := do
  let (row,offset) := item
  let due := row.context.calibratedIssueCycle.b
  let stop := row.start.b + row.length
  let some p := commits[due]? | throw "missing source deadline"
  let work ← recover cs due row.payload
  unless (work.map Materialization.cost).sum == row.length do throw "changed scheduled width"
  let commit := row.start.b == due
  let mask := stagedPorts row.payload
  let next := some (due,row.start.b,offset)
  if let q :: rest := state.1 then
    -- Do not charge one port for a different port's earlier setup.
    if !commit && state.2 == some (due,stop,offset) && (mask == 0 || mask == q.ports) then
      return ((← packet q.desired q.issue q.plan (work ++ q.work) q.call (q.staged ||| mask)) :: rest,next)
  let tick := if commit then p.issue else offset + ticks (stop - 1)
  let plan ← if commit then pure p.plan else do
    let some last := (work.flatMap Materialization.slots).getLast? | throw "empty interval"
    pure ({prepare := [],issue := last.eval s.lowerBinding} : PeripheralPlan)
  return ((← packet p.desired tick plan work (if commit then p.call else none) mask) :: state.1,next)

private def placedPackets (origin : Time s) (commits : Std.TreeMap Nat (Packet r s)) (cs : Captures s)
    (calendar : Calendar Work) : Except String (List (Packet r s)) := do
  let intervals ← expandGaps origin commits calendar
  let out ← intervals.foldlM (placeRow commits cs) ([],none)
  return out.1

private def GapState.rows (g : GapState s) :=
  g.pending.toList.reverse ++ g.out.map Prod.fst

private theorem addInterval_rows (commits : Std.TreeMap Nat (Packet r s)) (st : GapState s)
    (key : Nat) (row : CalendarEntry Work) :
    (addInterval commits st key row).rows = row :: st.rows := by
  have flush (xs : List (CalendarEntry Work)) (f : CalendarEntry Work → Time s)
      (acc : List (CalendarEntry Work × Time s)) :
      (xs.foldl (fun out x => (x,f x) :: out) acc).map Prod.fst =
        xs.reverse ++ acc.map Prod.fst := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih]; simp
  cases hit : commits[key]? with
  | none => simp [GapState.rows,addInterval,hit]
  | some p =>
    simp only [GapState.rows,addInterval,hit,Array.forIn_pure_yield_eq_foldl,
      pure_bind,Id.run_pure,← Array.foldl_toList]
    rw [flush]
    simp

private theorem expand_rows {commits : Std.TreeMap Nat (Packet r s)} {calendar : Calendar Work}
    (ok : expandGaps origin commits calendar = .ok out) :
    out.map Prod.fst = (calendar.toList.map Prod.snd).reverse := by
  have aux (ys : List (Nat × CalendarEntry Work)) (st : GapState s) :
      let endState := ys.foldl (fun q z => addInterval commits q z.1 z.2) st
      endState.rows = (ys.map Prod.snd).reverse ++ st.rows := by
    induction ys generalizing st with
    | nil => rfl
    | cons z ys ih =>
      dsimp only [List.foldl_cons] at *
      rw [ih,addInterval_rows]
      simp
  unfold expandGaps at ok
  simp only [Std.TreeMap.foldl_eq_foldl_toList] at ok
  split at ok <;> try contradiction
  cases ok
  rename_i h
  have eq := aux calendar.toList {left := ticks 0 - origin}
  simp at h
  simp [GapState.rows,h] at eq
  exact eq

/-- Each interval contributes its entire materialization. A fixed issue
ends a group. Coalescing a contiguous prefix changes neither its issue
time nor its effect, and accounts for every staged port. -/
inductive PacketGroup (commits : Std.TreeMap Nat (Packet r s)) (cs : Captures s) :
    Time s → Nat → Nat → List (CalendarEntry Work) → Packet r s → Prop where
  | last {offset : Time s} {row : CalendarEntry Work} {p q : Packet r s}
      (source : commits[row.context.calibratedIssueCycle.b]? = some p)
      (words : recover cs row.context.calibratedIssueCycle.b row.payload = .ok q.work)
      (width : (q.work.map Materialization.cost).sum = row.length)
      (ports : q.staged = stagedPorts row.payload)
      (anchor : if row.start.b = row.context.calibratedIssueCycle.b then
          q.desired = p.desired ∧ q.issue = p.issue ∧ q.plan = p.plan ∧ q.call = p.call
        else q.plan.updatePorts = 0 ∧ q.call = none ∧
          q.issue = offset + ticks (row.start.b + row.length - 1)) :
      PacketGroup commits cs offset row.context.calibratedIssueCycle.b row.start.b [row] q
  | prepend {offset : Time s} {row : CalendarEntry Work} {q next : Packet r s} {xs work}
      (more : PacketGroup commits cs offset row.context.calibratedIssueCycle.b
        (row.start.b + row.length) xs q)
      (setup : row.start.b ≠ row.context.calibratedIssueCycle.b)
      (words : recover cs row.context.calibratedIssueCycle.b row.payload = .ok work)
      (width : (work.map Materialization.cost).sum = row.length)
      (joined : next.work = work ++ q.work)
      (ports : next.staged = q.staged ||| stagedPorts row.payload)
      (effect : next.issue = q.issue ∧ next.plan = q.plan ∧ next.call = q.call) :
      PacketGroup commits cs offset row.context.calibratedIssueCycle.b row.start.b (row :: xs) next

inductive PacketGroups (commits : Std.TreeMap Nat (Packet r s)) (cs : Captures s) :
    List (CalendarEntry Work × Time s) → List (Packet r s) → Option (Nat × Nat × Time s) → Prop where
  | nil : PacketGroups commits cs [] [] none
  | cons {offset due key xs ys p ps tag} (part : PacketGroup commits cs offset due key xs p)
      (seam : ∀ row, xs.getLast? = some row → row.start.b ≠ row.context.calibratedIssueCycle.b →
        stagedPorts row.payload = 0 →
        tag ≠ some (row.context.calibratedIssueCycle.b,row.start.b+row.length,offset))
      (tail : PacketGroups commits cs ys ps tag) :
      PacketGroups commits cs (xs.map (·,offset) ++ ys) (p :: ps) (some (due,key,offset))

/-- Physical rows emitted by the machine scheduler. A symbolic row has
one owning lane and can only be rebound from its own source capture. -/
inductive RowImage (cs : Captures s) (b : Binding s) (row : CalendarEntry Work) :
    List Instr → Prop where
  | fixed (xs) (payload : row.payload = .words xs) : RowImage cs b row xs
  | tone (x : Capture s) (varying) (t : ToneRow)
      (lookup : cs[(row.context.calibratedIssueCycle.b,t.lane.val)]? = some (x,varying))
      (valid : x.AmpField)
      (payload : row.payload = .tone [rowAt (x.concrete s.lowerBinding) t]) :
      RowImage cs b row (rowAt (x.concrete b) t).words

private theorem recovered {row : CalendarEntry Work} {xs : List Instr}
    (image : RowImage cs b row xs)
    (ok : recover cs row.context.calibratedIssueCycle.b row.payload = .ok work) :
    (work.flatMap Materialization.slots).map (Setup.eval b) = xs := by
  cases image with
  | fixed xs h =>
    rw [h,recover] at ok
    cases ok
    clear h
    induction xs with
    | nil => rfl
    | cons a xs ih => exact congrArg (a :: ·) ih
  | tone x varying t lookup valid h =>
    rw [h,recover] at ok
    simp only [List.mapM_cons,List.mapM_nil] at ok
    erw [lookup] at ok
    obtain ⟨parts,first,done⟩ := Block.bind_ok ok
    obtain ⟨ws,made,tail⟩ := Block.bind_ok first
    cases tail
    cases done
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    exact row_bound x b t valid made

/-- Concatenation is the only change permitted by packet formation.
The lengths refer to the original reservations, including setup-only rows. -/
theorem PacketGroup.bound {commits : Std.TreeMap Nat (Packet r s)}
    {xs : List (CalendarEntry Work)} {q : Packet r s}
    (g : PacketGroup commits cs offset due key xs q) (b : Binding s)
    (emit : CalendarEntry Work → List Instr)
    (images : ∀ x ∈ xs, RowImage cs b x (emit x)) :
    (q.bind b).words = xs.flatMap emit ∧ ∀ x ∈ xs, (emit x).length = x.length := by
  rw [Packet.bound_words,Packet.setup]
  induction g with
  | @last row p q _ h width _ _ =>
    have e := recovered (images row (by simp)) h
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,e]
    refine ⟨True.intro,?_⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    rw [← e,List.length_map,Materialization.accounted,width]
  | @prepend row q next xs work _ _ h width joined _ _ ih =>
    obtain ⟨rest,len⟩ := ih (fun x hx => images x (List.mem_cons_of_mem _ hx))
    have e := recovered (images row (by simp)) h
    rw [joined,List.flatMap_append,List.map_append,e,rest,List.flatMap_cons]
    refine ⟨rfl,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · rw [← e,List.length_map,Materialization.accounted,width]
    · exact len x mem

theorem PacketGroup.present {commits : Std.TreeMap Nat (Packet r s)} {cs o d k xs q}
    (h : PacketGroup commits cs o d k xs q) : xs ≠ [] := by cases h <;> simp

private theorem PacketGroups.nonempty {commits : Std.TreeMap Nat (Packet r s)} {cs xs ps tag}
    (h : PacketGroups commits cs xs ps tag) (ne : tag ≠ none) : ps ≠ [] := by
  cases h <;> simp_all

private theorem place_group {commits : Std.TreeMap Nat (Packet r s)} {row : CalendarEntry Work}
    {state next : Placed r s} (old : PacketGroups commits cs xs state.1 state.2)
    (ok : placeRow commits cs state (row,offset) = .ok next) :
    PacketGroups commits cs ((row,offset) :: xs) next.1 next.2 := by
  simp only [placeRow] at ok
  split at ok <;> try contradiction
  rename_i p hp
  obtain ⟨work,hw,ok⟩ := Block.bind_ok ok
  split at ok <;> try contradiction
  rename_i width
  have len := beq_iff_eq.mp width
  split at ok
  case' h_1 q rest eq =>
    split at ok
    case isTrue hit =>
      obtain ⟨z,hp,done⟩ := Block.bind_ok ok
      cases done
      unfold packet at hp
      split at hp <;> try contradiction
      cases hp
      have matched : state.2 = some (row.context.calibratedIssueCycle.b,row.start.b+row.length,offset) :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).2
      rw [eq,matched] at old
      cases old with
      | @cons _ _ _ pre _ _ _ _ part seam tail =>
        have ne : row.start.b ≠ row.context.calibratedIssueCycle.b := by
          intro e
          simp [e] at hit
        have nonempty := part.present
        refine PacketGroups.cons (xs := row :: pre) ?_ ?_ tail
        case refine_2 =>
          cases pre with
          | nil => contradiction
          | cons => exact seam
        exact .prepend part ne hw len rfl rfl ⟨rfl,rfl,rfl⟩
  all_goals
    have seam : ∀ x, [row].getLast? = some x → x.start.b ≠ x.context.calibratedIssueCycle.b →
        stagedPorts x.payload = 0 →
        state.2 ≠ some (x.context.calibratedIssueCycle.b,x.start.b+x.length,offset) := by
      intro x h ne clear tag
      change some row = some x at h
      cases h
      first
      | rename_i miss; exact miss (by simp [ne,tag,clear])
      | have nz := old.nonempty (by rw [tag];simp)
        cases e : state.1 with
        | nil => exact nz e
        | cons => grind
  all_goals
    split at ok
    · rename_i e
      simp only [pure_bind] at ok
      obtain ⟨z,built,done⟩ := Block.bind_ok ok
      cases done
      unfold packet at built
      split at built <;> try contradiction
      cases built
      refine PacketGroups.cons (xs := [row]) ?_ seam old
      exact .last hp hw len rfl (by simp [beq_iff_eq.mp e])
    · rename_i e
      split at ok <;> try contradiction
      simp only [pure_bind] at ok
      obtain ⟨z,built,done⟩ := Block.bind_ok ok
      cases done
      unfold packet at built
      split at built <;> try contradiction
      cases built
      refine PacketGroups.cons (xs := [row]) ?_ seam old
      exact .last hp hw len rfl (by simp [show row.start.b ≠ _ from mt beq_iff_eq.mpr e])

private theorem place_groups {commits : Std.TreeMap Nat (Packet r s)}
    {items : List (CalendarEntry Work × Time s)} {state next : Placed r s}
    (old : PacketGroups commits cs xs state.1 state.2)
    (ok : items.foldlM (placeRow commits cs) state = .ok next) :
    PacketGroups commits cs (items.reverse ++ xs) next.1 next.2 := by
  induction items generalizing xs state with
  | nil => cases ok; exact old
  | cons x more ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,row,rest⟩ := Block.bind_ok ok
    simpa using ih (place_group old row) rest

private theorem placed_groups {commits : Std.TreeMap Nat (Packet r s)}
    (ok : placedPackets origin commits cs calendar = .ok ps) :
    ∃ items tag, expandGaps origin commits calendar = .ok items ∧
      items.reverse.map Prod.fst = calendar.toList.map Prod.snd ∧
      PacketGroups commits cs items.reverse ps tag := by
  unfold placedPackets at ok
  obtain ⟨items,h,ok⟩ := Block.bind_ok ok
  obtain ⟨state,hs,ok⟩ := Block.bind_ok ok
  cases ok
  have groups := place_groups (xs := []) .nil hs
  exact ⟨items,_,h,by rw [List.map_reverse,expand_rows h,List.reverse_reverse],by simpa using groups⟩

private def Single (commits : Std.TreeMap Nat (Packet r s)) (row : CalendarEntry Work) :=
  ∃ p w, commits[row.start.b]? = some p ∧ row.context.calibratedIssueCycle = row.start ∧
    row.length = 1 ∧ row.payload = .words [w] ∧ p.work = [.fixed w] ∧ p.staged = 0

private theorem PacketGroups.single {commits : Std.TreeMap Nat (Packet r s)}
    (groups : PacketGroups commits cs rows ps tag)
    (plain : ∀ z ∈ rows.map Prod.fst, Single commits z) :
    ps.map some = (rows.map Prod.fst).map fun row => commits[row.start.b]? := by
  induction groups with
  | nil => rfl
  | @cons _ _ _ xs ys q qs _ part _ _ ih =>
    simp only [List.map_append,List.map_map,Function.comp_def] at plain ⊢
    rw [List.map_cons,ih (fun z hz => plain z (List.mem_append_right _ hz))]
    cases part with
    | @prepend row _ _ _ _ _ setup =>
      obtain ⟨_,_,_,eq,_⟩ := plain row (by simp)
      exact (setup (congrArg (fun t : CycleExpr => t.b) eq.symm)).elim
    | @last row p _ source words _ ports anchor =>
      obtain ⟨z,w,found,due,_,payload,work,mask⟩ := plain row (by simp)
      rw [due,found] at source
      cases source
      simp only [due,↓reduceIte] at anchor
      rw [payload] at words ports
      rw [List.map_singleton,found]
      cases p
      cases q
      obtain ⟨h,i,j,k⟩ := anchor
      change Except.ok [Materialization.fixed w] = _ at words
      cases words
      simp only [stagedPorts] at ports work mask h i j k
      subst_vars
      simp only [List.map_map,Function.comp_def]
      rfl

private def Anchored (commits : Std.TreeMap Nat (Packet r s))
    (xs : List (CycleExpr × Instr)) (ps : List (Packet r s)) : Prop :=
  xs.map (fun x => commits[x.1.b]?) = ps.map some ∧
    ∀ x ∈ xs, ∃ p, commits[x.1.b]? = some p ∧ p.work = [.fixed x.2] ∧ p.staged = 0

private theorem packed_single {commits : Std.TreeMap Nat (Packet r s)} {sites xs ps}
    {calendar : Calendar Work} (ttl : MasterSites sites xs)
    (sorted : xs.Pairwise fun a b => a.1.b < b.1.b)
    (anchors : Anchored commits xs ps)
    (packed : packBoard lookup span board sites servo varying #[] = .ok (calendar,boundary))
    (placed : placedPackets origin commits cs calendar = .ok out) : out = ps := by
  have rows := packBoard_ordered ttl sorted packed
  have assigned : ∀ z ∈ calendar.toList, z.1 = z.2.start.b ∧ Single commits z.2 := by
    intro z hz
    obtain ⟨k,row⟩ := z
    have hit := List.mem_map_of_mem (f := fun z : Nat × CalendarEntry Work =>
      (z.1,z.2.start,z.2.context.calibratedIssueCycle,z.2.length,z.2.payload)) hz
    rw [rows] at hit
    obtain ⟨⟨due,instr⟩,mem,e⟩ := List.mem_map.mp hit
    simp only [Prod.mk.injEq] at e
    obtain ⟨p,found,work,mask⟩ := anchors.2 _ mem
    obtain ⟨key,rfl,ctx,width,words⟩ := e
    exact ⟨key.symm,p,instr,found,ctx.symm,width.symm,words.symm,work,mask⟩
  obtain ⟨items,tag,_,shape,groups⟩ := placed_groups placed
  have got := groups.single (by
    rw [shape]
    intro x hx
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp hx
    exact (assigned z mz).2)
  rw [shape] at got
  have order := congrArg (List.map fun p => commits[p.2.1.b]?) rows
  simp only [List.map_map,Function.comp_def] at order got
  rw [order,anchors.1] at got
  have inv (xs : List (Packet r s)) : (xs.map some).filterMap id = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact congrArg (a :: ·) ih
  simpa only [inv] using congrArg (List.filterMap id) got

private abbrev Row (r : Rig) (s : Schema) (k : BoardKind) :=
  ProjectedWrite r s k × Packet r s × List (Capture s × List CsrAddr)

private structure Batch (r : Rig) (s : Schema) (k : BoardKind) where
  sites : Array (CycleExpr × Site k) := #[]
  commits : Std.TreeMap Nat (Packet r s) := {}
  cs : Captures s := {}
  previous : Time s
  cycle : Nat := 0

private def addCaptures (i : BoardId r) (time : Time s) (cycle : Nat)
    (initial : Captures s × Array (CycleExpr × Site k))
    (operands : List (Capture s × List CsrAddr)) :
    Except String (Captures s × Array (CycleExpr × Site k)) :=
  operands.foldlM (fun (cs,sites) (x,varying) => do
    let port := x.lane.val / 32
    let due := time.lower.cycles + r.boards[i].issueDelay port
    if due < 0 then throw "negative stage after calibration"
    let op ← staging s.lowerBinding x _
    return (cs.insert (cycle,x.lane.val) (x,varying),
      sites.push (.fixed cycle,⟨.fixed due.toNat,port,.peripheral op⟩))) initial

private def addSite (i : BoardId r) (shift : Time s) (batch : Batch r s k)
    (row : Row r s k) : Except String (Batch r s k) := do
  let (w,p,operands) := row
  let gap := (w.issue - batch.previous).lower.cycles
  unless gap ≥ 0 && (batch.commits.isEmpty || gap > 0) do throw s!"board {i.val}: crossing deadlines"
  let cycle := batch.cycle + gap.toNat
  let desired := (shift + w.desired).lower.cycles
  unless desired ≥ 0 do throw "negative issue after calibration"
  let (cs,sites) ← addCaptures i (shift + w.issue) cycle (batch.cs,batch.sites) operands
  let sites := sites.push (.fixed cycle,⟨.fixed desired.toNat,w.timed.channel,.peripheral w.timed.payload⟩)
  return ⟨sites,batch.commits.insert cycle p,cs,w.issue,cycle⟩
/-- The minimum separation of adjacent deadlines is a conservative calendar
over the whole box. The final symbolic placement is checked by fits_sound.
A representative supplies fixed bits only. Varying rows are unknown both
on entry and exit and retain the full cost of their symbolic operands. -/
private def Draft.pack (d : Draft r s) (i : BoardId r) (entry : BoardCarry r s)
    (shift origin : Time s) : Except String (List (Packet r s)) := do
  let batch ← d.rows.foldlM (addSite i shift) {previous := ticks 0 - origin}
  let some lanes := entry.physical.servo | throw "unknown servo state at Host scheduling entry"
  let (calendar,_) ← (RTMQ.Lowering.IslandScheduler.packBoard (fun _ => none) 0 i.val
    batch.sites.toList lanes (fun due lane => batch.cs[(due.b,lane.val)]?.elim [] Prod.snd)).mapError
      fun e => if e.blocker == "preload bandwidth" then
        s!"board {i.val}: crossing deadlines, RF setup or PAR_UPD spacing: {e.render}" else e.render
  placedPackets origin batch.commits batch.cs calendar

private def Direct (row : Row r s .master) : Prop :=
  let (w,p,operands) := row
  ∃ m v a src, w.timed.payload = MasterOp.ttlWrite m v ∧ operands = [] ∧
    (MasterOp.lower (.ttlWrite m v) 19).prepare = [] ∧
    (MasterOp.lower (.ttlWrite m v) 19).issue = .amk ttlAddr a src .next ∧
    (MasterOp.lower (.ttlWrite m v) 19).servoWrites = [] ∧
    p.work = [.fixed (.amk ttlAddr a src .next)] ∧ p.staged = 0

private theorem batch_direct {i : BoardId r} {shift : Time s} {rows : List (Row r s .master)}
    {first last : Batch r s .master} (direct : ∀ row ∈ rows, Direct row)
    (ok : rows.foldlM (addSite i shift) first = .ok last) :
    (∀ k : Nat, k ≤ first.cycle → first.commits.isEmpty = false → last.commits[k]? = first.commits[k]?) ∧
    ∃ sites xs, last.sites.toList = first.sites.toList ++ sites ∧ MasterSites sites xs ∧
      xs.Pairwise (fun a b => a.1.b < b.1.b) ∧
      (∀ x ∈ xs, first.commits.isEmpty = false → first.cycle < x.1.b) ∧
      Anchored last.commits xs (rows.map (·.2.1)) := by
  induction rows generalizing first with
  | nil =>
    cases ok
    exact ⟨fun _ _ _ => rfl,[],[],by simp,.nil,.nil,by simp,by simp [Anchored]⟩
  | cons row rows ih =>
    obtain ⟨w,p,ops⟩ := row
    obtain ⟨m,v,a,src,payload,rfl,plain,issue,servo,work,mask⟩ :=
      direct (w,p,ops) (by simp)
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,head,tail⟩ := Block.bind_ok ok
    unfold addSite at head
    simp only [payload] at head
    split at head <;> try contradiction
    split at head <;> try contradiction
    cases head
    obtain ⟨past,sites,xs,eq,ttl,ordered,future,links⟩ :=
      ih (fun y hy => direct y (List.mem_cons_of_mem _ hy)) tail
    rename_i valid _
    let key := first.cycle + (w.issue - first.previous).lower.cycles.toNat
    let due : CycleExpr := .fixed key
    let instr := Instr.amk ttlAddr a src .next
    let desired : CycleExpr := .fixed (shift + w.desired).lower.cycles.toNat
    dsimp only at past eq future
    have rise : first.commits.isEmpty = false → first.cycle < key := by
      simp only [Bool.and_eq_true, Bool.or_eq_true,decide_eq_true_eq] at valid
      unfold key
      intro hn
      simp [hn] at valid
      omega
    have prev : ∀ k ≤ key, last.commits[k]? = (first.commits.insert key p)[k]? :=
      fun k hk => past k hk (by simp)
    have stored : last.commits[key]? = some p := by
      rw [prev key (Nat.le_refl _),Std.TreeMap.getElem?_insert_self]
    have lt : ∀ x ∈ xs, key < x.1.b := fun x hx => future x hx (by simp)
    refine ⟨?_, (due,⟨desired,w.timed.channel,.peripheral (.ttlWrite m v)⟩)::sites,
      (due,instr)::xs,?_, .cons plain issue servo ttl,List.pairwise_cons.mpr ⟨lt,ordered⟩,?_,?_,?_⟩
    · intro k hk hn
      have h := Nat.lt_of_le_of_lt hk (rise hn)
      rw [prev k (Nat.le_of_lt h),Std.TreeMap.getElem?_insert]
      simp [Nat.ne_of_gt h]
    · rw [eq,Array.toList_push,List.append_assoc]; rfl
    · intro x hx hn
      rcases List.mem_cons.mp hx with rfl | hx
      · exact rise hn
      · exact Nat.lt_trans (rise hn) (lt x hx)
    · exact congr (congrArg List.cons stored) links.1
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨p,stored,work,mask⟩
      · exact links.2 x hx

private theorem pack_direct {i : BoardId r} {shift origin : Time s} {rows : List (Row r s .master)}
    {entry exit : BoardCarry r s} {out : List (Packet r s)}
    (direct : ∀ row ∈ rows, Direct row)
    (ok : Draft.pack ⟨exit,.master,rows⟩ i entry shift origin = .ok out) :
    out = rows.map (·.2.1) := by
  unfold Draft.pack at ok
  obtain ⟨batch,hb,rest⟩ := Block.bind_ok ok
  split at rest <;> try contradiction
  obtain ⟨⟨cal,bound⟩,packed,st⟩ := Block.bind_ok rest
  obtain ⟨_,sites,xs,eq,ttl,ordered,_,anchors⟩ := batch_direct direct hb
  simp only [List.nil_append] at eq
  subst sites
  unfold Except.mapError at packed
  split at packed <;> try contradiction
  cases packed
  exact packed_single ttl ordered anchors (by assumption) st

private structure Edges (s : Schema) where
  starts : List (Time s) := []
  ends : List (Time s) := []
  work : Nat := 0
  prev : Option (Time s) := none

private def checkPrevious (ps : List (Packet r s)) (prev : Option (Time s)) (t : Time s) :
    Except String Unit := do
  if let some earlier := prev then
    unless earlier.precedes t do
      if ps.any (·.plan.strobePorts != 0) then throw "crossing desired RF deadlines"
      throw "crossing desired TTL deadlines"

private def extendEdges (ps : List (Packet r s)) (edge : Edges s) (p : Packet r s) :
    Except String (Edges s) := do
  checkPrevious ps edge.prev p.desired
  let (start,stop,used) := p.budget.envelope edge.work ticks p.issue p.desired
  let starts := start :: edge.starts
  let ends := stop :: edge.ends
  if let some (.enter _ c) := p.call then
    return ⟨(ticks edge.work - c.issue) :: starts,c.release :: ends,used,some p.desired⟩
  return ⟨starts,ends,used,some p.desired⟩

private def boardEdges (acc : Edges s) (ps : List (Packet r s)) : Except String (Edges s) :=
  (Scheduling.Placement.byDeadline (fun p => p.desired.lower.cycles) ps).foldlM
    (extendEdges ps) {starts := acc.starts, ends := acc.ends}

/-- Budget accumulated work in desired-time order after coalescing.
The physical order can differ due to channel delays. -/
private def envelope (cursor shift : Time s) (plans : Vector (List (Packet r s)) n) :
    Except String (Time s × Time s) := do
  let edges ← plans.foldlM boardEdges {}
  return (← Time.maximum "island lead" shift edges.starts,
    ← Time.maximum "island end" cursor edges.ends)

/-- Before moving setup to available slots, the prefix must fit by
each issue. Entering a CALL also reserves its independent exit window. -/
def PrefixFits (b : Binding s) (lead stop : Int) : Nat → List (Packet r s) → Prop
  | _, [] => True
  | work, p::ps =>
    work + ((p.bind b).prepare.length : Int) ≤ lead + (p.issue.eval b).cycles ∧
    (p.desired.eval b).cycles + p.budget.release ≤ stop ∧
    (∀ site c, p.call = some (.enter site c) →
      (work : Int) ≤ lead + (c.issue.eval b).cycles ∧ (c.release.eval b).cycles ≤ stop) ∧
    PrefixFits b lead stop (work + (p.bind b).prepare.length + 1) ps

private def Edges.within (e : Edges s) (b : Binding s) (l u : Int) :=
  (∀ x ∈ e.starts, (x.eval b).cycles ≤ l) ∧ (∀ x ∈ e.ends, (x.eval b).cycles ≤ u)

private theorem prefix_fits {orig ps : List (Packet r s)} {first last : Edges s}
    (ok : ps.foldlM (extendEdges orig) first = .ok last)
    (h : last.within b l u) :
    first.within b l u ∧ PrefixFits b l u first.work ps := by
  induction ps generalizing first with
  | nil => cases ok; exact ⟨h,trivial⟩
  | cons p ps ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,one,tail⟩ := Block.bind_ok ok
    obtain ⟨within,rest⟩ := ih tail
    unfold extendEdges at one
    obtain ⟨_,_,one⟩ := Block.bind_ok one
    have prep : p.budget.prepare = p.prep := by simp [Packet.budget,TimedOp.Budget.peripheral]
    have slots : p.budget.issueSlots = 1 := rfl
    rw [PrefixFits,p.prep_bind]
    dsimp only at one
    split at one <;> cases one <;>
      simp only [Edges.within,List.forall_mem_cons,TimedOp.Budget.envelope,
        TimedOp.Budget.reserve,prep,slots,ticks,Time.eval_sub,Time.eval_fixed,Time.eval_add] at within rest
    · rename_i j c he
      obtain ⟨⟨a,f,old⟩,g,z,prev⟩ := within
      change (first.work : Int) - _ ≤ l at a
      change (↑(first.work+p.prep) : Int) - _ ≤ l at f
      change (p.desired.eval b).cycles + (p.budget.release : Int) ≤ u at z
      refine ⟨⟨old,prev⟩,by omega,z,?_,rest⟩
      intro i d eq
      rw [he] at eq
      cases eq
      exact ⟨by omega,g⟩
    · rename_i absent
      obtain ⟨⟨f,old⟩,z,prev⟩ := within
      change (↑(first.work+p.prep) : Int) - _ ≤ l at f
      exact ⟨⟨old,prev⟩,by omega,z,fun i c eq => (absent i c eq).elim,rest⟩

private theorem all_prefixes {boards : List (List (Packet r s))} {first last : Edges s}
    (ok : boards.foldlM boardEdges first = .ok last)
    (h : last.within b l u) :
    first.within b l u ∧ ∀ ps ∈ boards, PrefixFits b l u 0
      (Scheduling.Placement.byDeadline (fun p => p.desired.lower.cycles) ps) := by
  induction boards generalizing first with
  | nil => cases ok; simp [h]
  | cons ps boards ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,step,tail⟩ := Block.bind_ok ok
    obtain ⟨hp,rest⟩ := ih tail
    obtain ⟨earlier,fit⟩ := prefix_fits step hp
    exact ⟨earlier,List.forall_mem_cons.mpr ⟨fit,rest⟩⟩

private theorem bound_of_max {label : String} {base winner : Time s} {xs : List (Time s)}
    (ok : Time.maximum label base xs = .ok winner) (b : Binding s) :
    ∀ t ∈ xs, (t.eval b).cycles ≤ (winner.eval b).cycles := by
  intro t ht
  exact (List.max?_eq_some_iff.mp (Time.maximum_sound ok b)).2 _
    (List.mem_map.mpr ⟨t,List.mem_cons_of_mem _ ht,rfl⟩)

/-- A register-backed pulse may be inlined only when the packet that
Host binds and the code that Onboard links contain the same fixed word.
In particular no dynamic patch may change the output mask or value. -/
def Packet.immediate (p : Packet r s) : Option Instr :=
  match p.setup with
  | [.fixed x] => some x
  | _ => none

private def pulseWord (mask value : Word) :=
  (MasterOp.lower (.ttlWrite mask value) 19).issue

structure PulsePlacement (c : Syscall.WidthCall r s) (high low : Packet r s) : Prop where
  rise : high.issue = c.risingIssue
  fall : low.issue = c.fallingIssue
  up : high.immediate = some (pulseWord c.profile.mask c.profile.mask)
  down : low.immediate = some (pulseWord c.profile.mask 0)
  rising : high.plan.words = [pulseWord c.profile.mask c.profile.mask]
  falling : low.plan.words = [pulseWord c.profile.mask 0]

theorem Packet.immediate_bind {p : Packet r s} {x} (h : p.immediate = some x)
    (b : Binding s) : (p.bind b).words = [x] ∧ p.prep = 0 := by
  unfold immediate at h
  split at h <;> try contradiction
  rename_i word fixed
  cases h
  have words := p.bound_words b
  rw [fixed] at words
  refine ⟨words,?_⟩
  rw [← p.prep_bind b]
  have len := congrArg List.length words
  simpa [PeripheralPlan.words] using len

theorem PulsePlacement.inline_exact {c : Syscall.WidthCall r s} {high low : Packet r s}
    (h : PulsePlacement c high low) (b : Binding s) :
    (high.bind b).words = high.plan.words ∧ (low.bind b).words = low.plan.words ∧
    high.prep = 0 ∧ low.prep = 0 ∧
    (high.issue.eval b).cycles = (c.risingIssue.eval b).cycles ∧
    (low.issue.eval b).cycles = (c.fallingIssue.eval b).cycles := by
  obtain ⟨x,u⟩ := Packet.immediate_bind h.up b
  obtain ⟨y,v⟩ := Packet.immediate_bind h.down b
  exact ⟨x.trans h.rising.symm,y.trans h.falling.symm,u,v,by rw [h.rise],by rw [h.fall]⟩

private def certifyPulse (c : Syscall.WidthCall r s) (high low : Packet r s) :
    Except String (PLift (PulsePlacement c high low)) :=
  let up := pulseWord c.profile.mask c.profile.mask
  let down := pulseWord c.profile.mask 0
  if h : high.issue = c.risingIssue ∧ low.issue = c.fallingIssue ∧
      high.immediate = some up ∧ low.immediate = some down ∧
      high.plan.words = [up] ∧ low.plan.words = [down] then
    .ok ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩⟩
  else .error "mismatched CALL projection"

/-- One issue-stream reservation. Host inlines the checked projections.
The prepared-register ABI uses a linked service for an explicit invocation. -/
inductive Reservation (r : Rig) (s : Schema) where
  | ordinary (p : Packet r s)
  | invoke (c : Syscall.WidthCall r s) (high low : Packet r s) (placed : PulsePlacement c high low)

def Reservation.start : Reservation r s → Time s
  | .ordinary p => p.start
  | .invoke c .. => c.issue

def Reservation.stop : Reservation r s → Time s
  | .ordinary p => p.stop
  | .invoke c .. => c.completion

private def reservations (first last : Time s) (ps : List (Packet r s)) :
    Except String (List (Reservation r s)) := do
  unless ps.any (·.call.isSome) do return ps.map Reservation.ordinary
  let mut rows := []
  let mut pending := none
  for p in ps do
    match p.call, pending with
    | none, none => rows := Reservation.ordinary p :: rows
    | some (.enter site c), none => pending := some (site,c,p)
    | some (.leave site), some (entry,c,high) =>
      unless entry == site do
        throw "mismatched CALL projection"
      let placed ← certifyPulse c high p
      rows := .invoke c high p placed.down :: rows
      pending := none
    | _, _ => throw "interleaved operations inside a CALL"
  if pending.isSome then throw "incomplete CALL"
  let mut next := last
  for x in rows do
    if let .invoke c .. := x then discard (c.requireReady next)
    unless x.stop.before next do throw "overlapping CALL reservation"
    next := x.start
  unless first.before next do throw "missed CALL entry"
  return rows.reverse

/-- Retain the ordered, merged effect for resident admission. A split
preload carries no effect, and its instruction shape is irrelevant. -/
private def ttlTrace : (k : BoardKind) → List (ProjectedWrite r s k) → Option (List (Word × Word))
  | .master, rows => rows.mapM fun w => match w.timed.payload with
    | .ttlWrite mask value => some (mask,value)
    | _ => none
  | _, _ => none

structure Island (r : Rig) (s : Schema) where
  private mk ::
  trace : UserTrace r {schema := s} (Time s)
  latestEffect : Option (Time s)
  shift : Time s
  origin : Time s
  finish : Time s
  boards : BoardId r → List (Packet r s)
  reservations : BoardId r → List (Reservation r s)
  ttlWrites : BoardId r → Option (List (Word × Word))
  exit : BoardId r → BoardCarry r s
  checked : ∀ i, fits (ticks 0 - origin) finish (boards i) = true

structure FetchGap (s : Schema) where
  arm : Time s
  fetch : Time s

def FetchGap.delay (g : FetchGap s) := g.fetch - g.arm

def callInterior (high low : Packet r s) : FetchGap s := ⟨high.stop,low.start⟩

structure FetchStream (s : Schema) (α : Type) where
  steps : Array (FetchGap s × α)
  drain : FetchGap s

private structure Streams (r : Rig) (s : Schema) where
  arm : Time s
  direct : Time s
  linked : Array (FetchGap s × Reservation r s) := #[]
  inlineSteps : Array (FetchGap s × Packet r s) := #[]

private def appendStream (acc : Streams r s) (row : Reservation r s) : Streams r s :=
  let linked := acc.linked.push (⟨acc.arm,row.start⟩,row)
  match row with
  | .ordinary p =>
    ⟨row.stop,p.stop,linked,acc.inlineSteps.push (⟨acc.direct,p.start⟩,p)⟩
  | .invoke _ high low _ =>
    ⟨row.stop,low.stop,linked,acc.inlineSteps.push (⟨acc.direct,high.start⟩,high) |>.push
      (callInterior high low,low)⟩

private def streams (a : Island r s) (i : BoardId r) :
    FetchStream s (Reservation r s) × FetchStream s (Packet r s) :=
  let arm := Time.fixed 0 - a.origin
  let out := (a.reservations i).foldl appendStream {arm,direct := arm}
  (⟨out.linked,⟨out.arm,a.finish⟩⟩,⟨out.inlineSteps,⟨out.direct,a.finish⟩⟩)

/-- A linked CALL occupies transfer through completion. Inline delivery
absorbs entry and return into its surrounding waits. Both retain the
same internal edges, source order, reentry check and final drain. -/
def Island.stream (a : Island r s) (i : BoardId r) :
    FetchStream s (Reservation r s) × FetchStream s (Packet r s) := streams a i

def FetchStream.delays (stream : FetchStream s (Reservation r s)) := Id.run do
  let mut ds := #[]
  for (before,row) in stream.steps do
    ds := ds.push before.delay
    if let .invoke _ high low _ := row then ds := ds.push (callInterior high low).delay
  return ds.push stream.drain.delay

theorem vector_ok {n : Nat} {f : Fin n → Except String α} {xs : Vector α n}
    (ok : Vector.ofFnM f = .ok xs) (i : Fin n) : f i = .ok xs[i] := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Vector.ofFnM_succ] at ok
    obtain ⟨ys,hy,h⟩ := Block.bind_ok ok
    obtain ⟨y,hf,h⟩ := Block.bind_ok h
    change Except.ok (ε := String) (ys.push y) = _ at h
    cases h
    induction i using Fin.lastCases with
    | last => simpa using hf
    | cast j => simpa using ih hy j

/-- Source contributions, physical state, instruction costs, schedule
and release reservations all refer to the very same member of the plan. -/
def Island.Placed (a : Island r s) (entry : BoardId r → BoardCarry r s) (i : BoardId r) : Prop :=
  ∃ (groups : List (ProjectedWrite r s r.boards[i].kind)) (draft : Draft r s),
    BoardProjection i a.trace (entry i) groups (a.exit i) ∧
    encodeWrites i groups (a.exit i) = .ok draft ∧
    draft.pack i (entry i) a.shift a.origin = .ok (a.boards i) ∧
    CatSeq.Source.reservations (ticks 0 - a.origin) a.finish (a.boards i) = .ok (a.reservations i) ∧
    ∃ plans : Vector (List (Packet r s)) r.boards.size, plans[i] = draft.rows.map (·.2.1) ∧
      preRoll a.trace = .ok a.shift ∧
      envelope a.trace.cursor a.shift plans = .ok (a.origin,a.finish)

/-- Every legal binding pays for all proposed materializations, including
the last one and all CALL windows. Physical order after packing is checked
separately by Island.board_sound. -/
theorem Island.Placed.prefixes {a : Island r s} {entry : BoardId r → BoardCarry r s} {i}
    (placed : a.Placed entry i) (b : Binding s) :
    ∃ (groups : List (ProjectedWrite r s r.boards[i].kind)) (draft : Draft r s) (ps : List (Packet r s)), BoardProjection i a.trace (entry i) groups (a.exit i) ∧
      encodeWrites i groups (a.exit i) = .ok draft ∧
      draft.pack i (entry i) a.shift a.origin = .ok (a.boards i) ∧
      ps.Perm (draft.rows.map (·.2.1)) ∧
      PrefixFits b (a.origin.eval b).cycles (a.finish.eval b).cycles 0 ps := by
  obtain ⟨groups,draft,projection,encoded,packed,_,plans,rows,_,ok⟩ := placed
  unfold envelope at ok
  rw [← Vector.foldlM_toList] at ok
  obtain ⟨es,fold,ok⟩ := Block.bind_ok ok
  obtain ⟨_,hl,ok⟩ := Block.bind_ok ok
  obtain ⟨_,hu,ok⟩ := Block.bind_ok ok
  cases ok
  have h := (all_prefixes fold ⟨bound_of_max hl b,bound_of_max hu b⟩).2
  have mem : plans[i] ∈ plans.toList := by simp
  specialize h _ mem
  rw [rows] at h
  exact ⟨groups,draft,_,projection,encoded,packed,
    (Scheduling.Placement.byDeadline_order _ _).1,h⟩

theorem Island.Placed.ordinary {a : Island r s} {entry : BoardId r → BoardCarry r s} {i}
    (placed : a.Placed entry i) (direct : (a.boards i).any (·.call.isSome) = false) :
    a.reservations i = (a.boards i).map Reservation.ordinary := by
  obtain ⟨_,_,_,_,_,res,_⟩ := placed
  unfold CatSeq.Source.reservations at res
  rw [direct] at res
  exact (Except.ok.inj res).symm

theorem Island.Placed.unused {a : Island r s} {entry : BoardId r → BoardCarry r s} {i}
    (placed : a.Placed entry i) (skip : ∀ e ∈ a.trace.events, CatSeq.Source.owner e.1 ≠ some i) :
    a.boards i = [] := by
  obtain ⟨groups,draft,h,enc,packed,_⟩ := placed
  obtain rfl := h.unused skip
  have eq : draft = ⟨a.exit i,r.boards[i].kind,[]⟩ := by
    exact (Except.ok.inj enc).symm
  rw [eq] at packed
  unfold Draft.pack at packed
  cases h : (entry i).physical.servo <;> rw [h] at packed
  · contradiction
  · exact (Except.ok.inj (show (.ok [] : Except String _) = .ok (a.boards i) from packed)).symm

private theorem generated {i : BoardId r} {entry : BoardCarry r s}
    {t : UserTrace r {schema := s} (Time s)} {d : Draft r s}
    (ok : (packets i t entry).mapError (fun e => s!"board {i.val}: {e}") = .ok d) :
    ∃ groups, BoardProjection i t entry groups d.exit ∧ encodeWrites i groups d.exit = .ok d := by
  have h : packets i t entry = .ok d := by
    cases h : packets i t entry <;> rw [h] at ok <;> cases ok
    rfl
  unfold packets at h
  obtain ⟨⟨groups,exit⟩,hp,he⟩ := Block.bind_ok h
  change encodeWrites i groups exit = .ok d at he
  have eq : d.exit = exit := by
    unfold encodeWrites at he
    obtain ⟨_,_,he⟩ := Block.bind_ok he
    cases he
    rfl
  rw [eq]
  exact ⟨groups,projectBoard_sound hp,he⟩

private def lastEffect (t : UserTrace r {schema := s} (Time s)) : Except String (Option (Time s)) :=
  let times := t.events.filterMap fun (e, time) => match e with
    | .device _ => some time
    | .widthCall _ _ width _ => some (time + width)
    | _ => none
  match times with
    | [] => pure none
    | head :: rest => some <$> Time.maximum "latest effect" head rest

def place {p : UserBlock r {schema := s}} (entry : BoardId r → BoardCarry r s)
    (segment : ControlIR.Timed p) : Except String { a : Island r s // a.trace = segment.trace } := do
  let t := segment.trace
  let shift ← preRoll t
  let projected ← Vector.ofFnM (n := r.boards.size) fun i =>
    (packets i t (entry i)).mapError (fun e => s!"board {i.val}: {e}")
  let (origin, finish) ← envelope t.cursor shift (projected.map fun d => d.rows.map (·.2.1))
  let plans ← Vector.ofFnM (n := r.boards.size) fun i => projected[i].pack i (entry i) shift origin
  match h : (List.finRange r.boards.size).find? (fun i =>
      !fits (ticks 0 - origin) finish plans[i]) with
  | some i =>
    if plans[i].any (·.plan.strobePorts != 0) then
      throw s!"board {i.val}: crossing deadlines, RF setup or PAR_UPD spacing"
    throw s!"board {i.val}: crossing deadlines or insufficient TTL preparation time"
  | none =>
    have safe (i : BoardId r) : fits (ticks 0 - origin) finish plans[i] = true := by
      simpa using List.find?_eq_none.mp h i (List.mem_finRange i)
    let latest ← lastEffect t
    let placed ← Vector.ofFnM (n := r.boards.size) fun i =>
      reservations (ticks 0 - origin) finish plans[i]
    return ⟨⟨t, latest, shift, origin, finish, fun i => plans[i], fun i => placed[i],
      fun i => ttlTrace _ (projected[i].rows.map Prod.fst), fun i => projected[i].exit, safe⟩, rfl⟩

def Block.compile (p : UserBlock r {schema := s}) (entry : BoardId r → BoardCarry r s := fun _ => {}) : Except String (Island r s) := do
  let t ← ControlIR.timed p
  return (← place entry t).val

structure BoundIsland (r : Rig) (s : Schema) where
  trace : UserTrace r {schema := s} Duration
  latestEffect : Option Duration
  shift : Duration
  lead : Duration
  tail : Duration
  duration : Duration
  boards : BoardId r → List (Duration × PeripheralPlan)

/-- Binding only evaluates previously scheduled expressions. -/
def Island.bind (a : Island r s) (b : Binding s) : BoundIsland r s :=
  let origin := a.origin.eval b
  let shift := a.shift.eval b
  let finish := a.finish.eval b
  let trace := a.trace.eval b
  ⟨trace, a.latestEffect.map (·.eval b), shift, origin - shift, finish - trace.cursor, origin + finish,
    fun i => (a.boards i).map fun p => (origin + p.issue.eval b, p.bind b)⟩

theorem Block.compile_trace {p : UserBlock r {schema := s}} {a : Island r s}
    {entry : BoardId r → BoardCarry r s} (ok : p.compile entry = .ok a) (b : Binding s) :
    (a.bind b).trace = p.reference b 0 0 := by
  unfold compile at ok
  cases hs : ControlIR.timed p with
  | error => rw [hs] at ok; contradiction
  | ok t =>
    rw [hs] at ok
    change (place entry t >>= _) = _ at ok
    cases hp : place entry t with
    | error => rw [hp] at ok; contradiction
    | ok result =>
      rw [hp] at ok
      cases ok
      change result.val.trace.eval b = _
      rw [result.property]
      exact t.observations b

theorem Island.board_sound (a : Island r s) (i : BoardId r) (b : Binding s) :
    FitsAt b (-(a.origin.eval b).cycles) (a.finish.eval b).cycles (a.boards i) := by
  have h := fits_sound b _ _ _ (a.checked i)
  rw [Time.eval_sub, ticks, Time.eval_fixed] at h
  change FitsAt b (0 - (a.origin.eval b).cycles) _ _ at h
  simpa using h

private theorem place_sound {entry : BoardId r → BoardCarry r s}
    {p : UserBlock r {schema := s}} {t : ControlIR.Timed p} {result}
    (ok : place entry t = .ok result) (i : BoardId r) : result.val.Placed entry i := by
  unfold place at ok
  obtain ⟨shift,hs,ok⟩ := Block.bind_ok ok
  obtain ⟨ds,hd,ok⟩ := Block.bind_ok ok
  obtain ⟨⟨origin,finish⟩,henv,ok⟩ := Block.bind_ok ok
  obtain ⟨plans,hp,ok⟩ := Block.bind_ok ok
  split at ok
  · split at ok <;> contradiction
  dsimp only at ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨placed,hr,ok⟩ := Block.bind_ok ok
  cases ok
  obtain ⟨groups,hg,he⟩ := generated (vector_ok hd i)
  exact ⟨groups,ds[i],hg,he,vector_ok hp i,vector_ok hr i,_,Vector.getElem_map ..,hs,henv⟩

theorem Block.compile_placed {p : UserBlock r {schema := s}} {a : Island r s}
    {entry : BoardId r → BoardCarry r s} (ok : p.compile entry = .ok a)
    (i : BoardId r) (b : Binding s) :
    (a.bind b).trace = p.reference b 0 0 ∧ a.Placed entry i ∧
    FitsAt b (-(a.origin.eval b).cycles) (a.finish.eval b).cycles (a.boards i) := by
  refine ⟨compile_trace ok b,?_,a.board_sound i b⟩
  unfold compile at ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨_,hp,ok⟩ := Block.bind_ok ok
  cases ok
  exact place_sound hp i

private theorem max_nil {x y : Time s} {label} (h : Time.maximum label x [] = .ok y) : y = x := by
    by_cases test : x.before x = true
    · simp [Time.maximum,test] at h
      exact h.symm
    · simp [Time.maximum,test] at h

private theorem empty_envelope {n : Nat} {cursor start stop : Time s}
    {plans : Vector (List (Packet r s)) n} (none : ∀ i : Fin n, plans[i] = [])
    (ok : envelope cursor (ticks 0) plans = .ok (start,stop)) :
    start = ticks 0 ∧ stop = cursor := by
  have eq : plans = Vector.replicate n [] := Vector.ext (fun i h => by
    rw [Vector.getElem_replicate]; exact none ⟨i,h⟩)
  have fold : ∀ m, (List.replicate m ([] : List (Packet r s))).foldlM boardEdges {} = .ok {} := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ,List.foldlM_cons]
      exact ih
  unfold envelope at ok
  rw [eq,← Vector.foldlM_toList,Vector.toList_replicate,fold] at ok
  obtain ⟨_,h,ok⟩ := Block.bind_ok ok
  cases h
  obtain ⟨_,hs,ok⟩ := Block.bind_ok ok
  obtain ⟨_,ht,ok⟩ := Block.bind_ok ok
  cases ok
  exact ⟨max_nil hs,max_nil ht⟩

private theorem empty_draft (i : BoardId r) (t : UserTrace r {schema := s} (Time s))
    (silent : t.events = []) :
    packets i t {} = .ok ⟨{},r.boards[i].kind,[]⟩ := by
  obtain ⟨cursor,events⟩ := t
  cases silent
  rfl

theorem Block.compile_quiet {p : UserBlock r {schema := s}} {a : Island r s}
    (ok : p.compile (fun _ => {}) = .ok a) (b : Binding s)
    (silent : (p.reference b 0 0).events = []) :
    a.trace.events = [] ∧ a.exit = (fun _ => {}) ∧
      (a.bind b).duration = (p.reference b 0 0).cursor := by
  have eq := compile_trace ok b
  rw [← eq] at silent ⊢
  have unused : a.trace.events = [] := List.map_eq_nil_iff.mp silent
  unfold compile at ok
  obtain ⟨timed,_,ok⟩ := Block.bind_ok ok
  obtain ⟨_,hp,ok⟩ := Block.bind_ok ok
  cases ok
  unfold place at hp
  obtain ⟨shift,hs,hp⟩ := Block.bind_ok hp
  obtain ⟨ds,hd,hp⟩ := Block.bind_ok hp
  obtain ⟨⟨start,stop⟩,henv,hp⟩ := Block.bind_ok hp
  obtain ⟨plans,_,hp⟩ := Block.bind_ok hp
  split at hp
  · split at hp <;> contradiction
  dsimp only at hp
  obtain ⟨_,_,hp⟩ := Block.bind_ok hp
  obtain ⟨_,_,hp⟩ := Block.bind_ok hp
  cases hp
  change timed.trace.events = [] at unused
  have row (i : BoardId r) : ds[i] = ⟨{},r.boards[i].kind,[]⟩ := by
    have h := vector_ok hd i
    dsimp only at h
    rw [empty_draft i timed.trace unused] at h
    exact (Except.ok.inj h).symm
  have zero : shift = ticks 0 := by
    have h : ∀ t : UserTrace r {schema := s} (Time s), t.events = [] →
        preRoll t = .ok shift → shift = ticks 0 := by
      rintro ⟨_,_⟩ rfl h
      exact max_nil (x := ticks 0) (label := "pre-roll") h
    exact h _ unused hs
  subst shift
  obtain ⟨rfl,rfl⟩ := empty_envelope (fun i => by
    refine Eq.trans (Vector.getElem_map ..) ?_
    change (ds[i].rows.map (·.2.1)) = []
    rw [row]; rfl) henv
  refine ⟨unused,?_,?_⟩
  · funext i
    change ds[i].exit = _
    rw [row]
  · change (ticks 0).eval b + timed.trace.cursor.eval b = timed.trace.cursor.eval b
    rw [ticks,Time.eval_fixed]
    exact congrArg Duration.mk (Int.zero_add _)

theorem Packet.bound_width (p : Packet r s) (b : Binding s) :
    (p.setup.map (Setup.eval b)).length = p.prep+1 := by
  have ne : p.setup ≠ [] := p.present
  have len : 0 < p.setup.length := by cases h : p.setup <;> simp_all
  rw [List.length_map]
  simp only [Packet.setup,Materialization.accounted,Packet.prep] at len ⊢
  omega

theorem Packet.start_cycle (p : Packet r s) (b : Binding s) :
    (p.start.eval b).cycles = (p.issue.eval b).cycles - p.prep := by
  rw [Packet.start,Time.eval_sub,ticks,Time.eval_fixed]
  rfl

/-- Both deliveries preserve the entire allocation, including the issue
slot. The resource release can be later than the end of the packet. -/
theorem Packet.span (p : Packet r s) (b : Binding s) :
    (p.start.eval b).cycles + (p.work.map Materialization.cost).sum =
      (p.issue.eval b).cycles + 1 := by
  have width := p.bound_width b
  rw [List.length_map,Packet.setup,Materialization.accounted] at width
  rw [p.start_cycle,width]; omega

theorem Packet.charge (p : Packet r s) (b : Binding s) :
    TimedOp.Budget.peripheral .commit (p.bind b) = p.budget := by
  simp only [budget,TimedOp.Budget.peripheral,p.prep_bind]
  simp [bind]

def AtDeadline (commits : Std.TreeMap Nat (Packet r s)) (row : CalendarEntry Work)
    (offset : Time s) :=
  row.start.b = row.context.calibratedIssueCycle.b →
    row.length = 1 ∧ ∀ p, commits[row.start.b]? = some p → offset = p.issue - ticks row.start.b

/-- The group's first instruction is issued at the original calendar key
plus the symbolic residual. Merging only extends the group to the left. -/
theorem PacketGroup.start {commits : Std.TreeMap Nat (Packet r s)}
    {xs : List (CalendarEntry Work)} {q : Packet r s}
    (g : PacketGroup commits cs offset due key xs q) (b : Binding s)
    (anchored : ∀ row ∈ xs, AtDeadline commits row offset) :
    (q.start.eval b).cycles = (offset.eval b).cycles + key := by
  induction g with
  | @last row p q source _ width _ anchor =>
    have prep := q.bound_width b
    rw [List.length_map,Packet.setup,Materialization.accounted,width] at prep
    rw [Packet.start_cycle]
    split at anchor
    · rename_i he
      obtain ⟨len,atKey⟩ := anchored row (by simp) he
      rw [← he] at source
      rw [atKey p source,Time.eval_sub,ticks,Time.eval_fixed,anchor.2.1]
      change (p.issue.eval b).cycles - q.prep =
        (p.issue.eval b).cycles - (row.start.b : Int) + row.start.b
      omega
    · rw [anchor.2.2,Time.eval_add,ticks,Time.eval_fixed]
      change (offset.eval b).cycles + ((row.start.b+row.length-1 : Nat) : Int) - q.prep = _
      omega
  | @prepend row q next xs work _ _ _ width joined _ effect ih =>
    have more := ih (fun x hx => anchored x (List.mem_cons_of_mem _ hx))
    have wp := q.bound_width b
    have wn := next.bound_width b
    simp only [List.length_map,Packet.setup,Materialization.accounted,joined,List.map_append,
      List.sum_append,width] at wp wn
    rw [Packet.start_cycle,effect.1]
    rw [Packet.start_cycle] at more
    omega

private def residual (b : Binding s) (x : Time s) (k : Nat) : Int :=
  (x.eval b).cycles - k

/-- Evaluating a legal binding can only lengthen a minimum inter-commit gap. -/
private structure Batch.Monotone (origin : Time s) (batch : Batch r s k) (b : Binding s) : Prop where
  floor : ∀ i p, batch.commits[i]? = some p →
    -(origin.eval b).cycles ≤ residual b p.issue i
  order : ∀ i p j q, batch.commits[i]? = some p → batch.commits[j]? = some q →
    i < j → residual b p.issue i ≤ residual b q.issue j
  upper : ∀ i p, batch.commits[i]? = some p →
    i ≤ batch.cycle ∧ residual b p.issue i ≤ residual b batch.previous batch.cycle
  base : -(origin.eval b).cycles ≤ residual b batch.previous batch.cycle

private theorem Batch.Monotone.add {x y : Batch r s k} {b : Binding s}
    {w : ProjectedWrite r s k} {p : Packet r s} {ops} (h : Batch.Monotone origin x b)
    (issue : p.issue = w.issue) (ok : addSite i shift x (w,p,ops) = .ok y) :
    Batch.Monotone origin y b := by
  simp only [addSite] at ok
  split at ok <;> try contradiction
  rename_i good
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  cases ok
  let key := x.cycle + (w.issue - x.previous).lower.cycles.toNat
  have up : residual b x.previous x.cycle ≤ residual b w.issue key := by
    have bound := ((w.issue - x.previous).eval_bounds b).1
    rw [Time.eval_sub] at bound
    change (w.issue - x.previous).lower.cycles ≤
      (w.issue.eval b).cycles - (x.previous.eval b).cycles at bound
    simp only [Bool.and_eq_true,decide_eq_true_eq] at good
    unfold residual key
    omega
  have decomp {j q} (look : (x.commits.insert key p)[j]? = some q) :
      j = key ∧ q = p ∨ x.commits[j]? = some q := by
    rw [Std.TreeMap.getElem?_insert] at look
    split at look
    · rename_i he
      exact .inl ⟨(Nat.compare_eq_eq.mp he).symm,(Option.some.inj look).symm⟩
    exact .inr look
  have past {j : Nat} {q : Packet r s} (look : x.commits[j]? = some q) :
      j ≤ key ∧ residual b q.issue j ≤ residual b w.issue key :=
    ⟨Nat.le_trans (h.upper j q look).1 (Nat.le_add_right _ _),
      Int.le_trans (h.upper j q look).2 up⟩
  constructor
  · intro j q hit
    rcases decomp hit with ⟨ej,rfl⟩|old
    · rw [ej,issue]; exact Int.le_trans h.base up
    · exact h.floor _ _ old
  · intro j q l z hj hl lt
    rcases decomp hj with ⟨ej,rfl⟩|left
    · rcases decomp hl with ⟨el,_⟩|right
      · omega
      · exact False.elim (Nat.not_lt_of_le (past right).1 (ej ▸ lt))
    rcases decomp hl with ⟨el,rfl⟩|right
    · rw [el,issue]; exact (past left).2
    exact h.order _ _ _ _ left right lt
  · intro j q hit
    rcases decomp hit with ⟨ej,rfl⟩|old
    · rw [ej,issue]; exact ⟨Nat.le_refl _,Int.le_refl _⟩
    exact past old
  · exact Int.le_trans h.base up

private theorem batch_monotone {i : BoardId r} {shift origin : Time s} {rows : List (Row r s k)}
    {last : Batch r s k} (b : Binding s)
    (issues : ∀ row ∈ rows, row.2.1.issue = row.1.issue)
    (ok : rows.foldlM (addSite i shift) {previous := ticks 0 - origin} = .ok last) :
    Batch.Monotone origin last b := by
  suffices ∀ first : Batch r s k, Batch.Monotone origin first b →
      rows.foldlM (addSite i shift) first = .ok last → Batch.Monotone origin last b by
    apply this _ _ ok
    constructor
    · simp
    · simp
    · simp
    · simp only [residual,ticks,Time.eval_sub,Time.eval_fixed]
      change -(origin.eval b).cycles ≤ (0 : Int) - (origin.eval b).cycles - (↑(0 : Nat) : Int)
      omega
  clear ok
  induction rows with
  | nil => intro first h empty; cases empty; exact h
  | cons row rows ih =>
    intro first h step
    rw [List.foldlM_cons] at step
    obtain ⟨mid,one,rest⟩ := Block.bind_ok step
    exact ih (fun y hy => issues y (List.mem_cons_of_mem _ hy)) _
      (h.add (issues row (by simp)) one) rest

private abbrev TimedRow (s : Schema) := CalendarEntry Work × Time s

private def Offsets (b : Binding s) (x y : TimedRow s) :=
  (y.2.eval b).cycles ≤ (x.2.eval b).cycles

private def AtKey (commits : Std.TreeMap Nat (Packet r s)) (x : TimedRow s) :=
  ∀ p, commits[x.1.start.b]? = some p → x.2 = p.issue - ticks x.1.start.b

/-- A split cannot insert a timer between an adjacent preload and issue. -/
def Unbroken (commits : Std.TreeMap Nat (Packet r s)) (x y : CalendarEntry Work × Time s) :=
  commits[x.1.start.b]? = none → x.1.start.b + x.1.length = y.1.start.b → x.2 = y.2

private structure GapState.Safe (origin : Time s) (commits : Std.TreeMap Nat (Packet r s))
    (b : Binding s) (st : GapState s) : Prop where
  cut : st.splitAt ≤ st.prev
  base : -(origin.eval b).cycles ≤ (st.left.eval b).cycles
  future : ∀ j p, commits[j]? = some p → st.prev ≤ j →
    (st.left.eval b).cycles ≤ residual b p.issue j
  pending : ∀ x ∈ st.pending.toList, x.start.b < st.prev ∧ commits[x.start.b]? = none
  sorted : st.pending.toList.Pairwise fun x y => x.start.b < y.start.b
  prior : ∀ x ∈ st.out, -(origin.eval b).cycles ≤ (x.2.eval b).cycles ∧
    (x.2.eval b).cycles ≤ (st.left.eval b).cycles ∧ AtKey commits x
  ordered : st.out.Pairwise (Offsets b)
  united : st.out.Pairwise (fun y x => Unbroken commits x y)
  complete : ∀ x ∈ st.out, commits[x.1.start.b]? = none → x.1.start.b + x.1.length < st.prev
  ahead : ∀ x ∈ st.pending.toList, ∀ y ∈ st.out, commits[y.1.start.b]? = none →
    y.1.start.b + y.1.length < x.start.b
  gap : ∀ x ∈ st.pending.toList, x.start.b + x.length ≤ st.prev ∧
    (x.start.b < st.splitAt → x.start.b + x.length < st.splitAt)

private theorem GapState.Safe.push {origin : Time s} {commits : Std.TreeMap Nat (Packet r s)}
    {b : Binding s} {st : GapState s} {key : Nat} {row : CalendarEntry Work}
    (h : st.Safe origin commits b) (next : st.prev ≤ key) (atKey : row.start.b = key)
    (len : 0 < row.length) (missing : commits[key]? = none) :
    (addInterval commits st key row).Safe origin commits b := by
  simp only [addInterval,missing,Id.run_pure]
  refine ⟨?_,h.base,?_,?_,?_,h.prior,h.ordered,h.united,?_,?_,?_⟩
  · dsimp; have := h.cut; split <;> omega
  · intro j p hit after
    exact h.future _ _ hit (Nat.le_trans next (Nat.le_trans (Nat.le_add_right _ _) after))
  · simp only [Array.toList_push,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨fun x hx => ⟨Nat.lt_of_lt_of_le (h.pending x hx).1 (by omega),(h.pending x hx).2⟩,
      by rw [atKey]; exact ⟨by omega,missing⟩⟩
  · rw [Array.toList_push,List.pairwise_append]
    exact ⟨h.sorted,by simp,by
      intro x hx y hy; obtain rfl := List.mem_singleton.mp hy
      exact Nat.lt_of_lt_of_le (h.pending x hx).1 (by omega)⟩

  · intro x hx miss
    exact Nat.lt_of_lt_of_le (h.complete x hx miss) (Nat.le_trans next (Nat.le_add_right _ _))
  · rw [Array.toList_push]
    intro x hx
    rcases List.mem_append.mp hx with old|new
    · exact h.ahead x old
    obtain rfl := List.mem_singleton.mp new
    intro y hy miss
    exact Nat.lt_of_lt_of_le (h.complete y hy miss) (by omega)
  · rw [Array.toList_push]
    intro x hx
    dsimp
    rcases List.mem_append.mp hx with old|new
    · obtain ⟨e,l⟩ := h.gap x old
      split <;> omega
    obtain rfl := List.mem_singleton.mp new
    have := h.cut
    split <;> omega

private def withOffset (st : GapState s) (cut : Nat) (right : Time s) (row : CalendarEntry Work) :
    TimedRow s := (row, if row.start.b < cut then st.left else right)

private theorem GapState.Safe.flush {origin : Time s} {batch : Batch r s k}
    {b : Binding s} {st : GapState s} {key : Nat} {row : CalendarEntry Work}
    (mono : batch.Monotone origin b) (h : st.Safe origin batch.commits b)
    (next : st.prev ≤ key) (atKey : row.start.b = key)
    (len : 0 < row.length) (found : batch.commits[key]? = some p) :
    (addInterval batch.commits st key row).Safe origin batch.commits b := by
  let cut := if key - st.prev > st.width then key else st.splitAt
  let right := p.issue - ticks key
  let f := withOffset st cut right
  let pending := st.pending.toList ++ [row]
  have cutLe : cut ≤ key := by unfold cut; have := h.cut; split <;> omega
  have eval : (right.eval b).cycles = residual b p.issue key := by
    simp only [right,Time.eval_sub,ticks,Time.eval_fixed]; rfl
  have le : (st.left.eval b).cycles ≤ (right.eval b).cycles :=
    eval.symm ▸ h.future _ _ found next
  have bound (x) : (st.left.eval b).cycles ≤ ((f x).2.eval b).cycles ∧
      ((f x).2.eval b).cycles ≤ (right.eval b).cycles := by
    simp only [f,withOffset]; split <;> omega
  have sorted : pending.Pairwise (fun x y => x.start.b < y.start.b) := by
    rw [show pending = _ ++ _ from rfl,List.pairwise_append]
    exact ⟨h.sorted,by simp,by
      intro x hx y hy; obtain rfl := List.mem_singleton.mp hy
      exact Nat.lt_of_lt_of_le (h.pending x hx).1 (by omega)⟩
  have clocked (x) (hx : x ∈ pending) : AtKey batch.commits (f x) := by
    intro q hit
    change batch.commits[x.start.b]? = some q at hit
    rcases List.mem_append.mp hx with old | new
    · rw [(h.pending x old).2] at hit; contradiction
    obtain rfl := List.mem_singleton.mp new
    rw [atKey,found] at hit
    cases hit
    simp [f,withOffset,atKey,Nat.not_lt_of_ge cutLe,right]
  have expand (xs : List (CalendarEntry Work)) (out : List (TimedRow s)) :
      xs.foldl (fun acc x => f x :: acc) out = (xs.map f).reverse ++ out := by
    induction xs generalizing out with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih]; simp
  simp only [addInterval,found,Array.forIn_pure_yield_eq_foldl,
    pure_bind,Id.run_pure,← Array.foldl_toList, Array.toList_push]
  change GapState.Safe origin batch.commits b
    {left := right, prev := key + row.length, splitAt := key + row.length,
     out := pending.foldl (fun acc x => f x :: acc) st.out}
  rw [expand]
  refine ⟨Nat.le_refl _,Int.le_trans h.base le,?_,by simp,by simp,?_,?_,?_,?_,by simp,by simp⟩
  · intro j q hit hj
    rw [eval]
    change key + row.length ≤ j at hj
    exact mono.order _ _ _ _ found hit (by omega)
  · intro x hx
    rcases List.mem_append.mp hx with new|old
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp new)
      exact ⟨Int.le_trans h.base (bound y).1,(bound y).2,clocked y hy⟩
    obtain ⟨l,u,a⟩ := h.prior x old
    exact ⟨l,Int.le_trans u le,a⟩
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_reverse.mpr (List.pairwise_map.mpr ?_),h.ordered,?_⟩
    · apply sorted.imp
      intro x y lt
      simp only [Offsets,f,withOffset]
      split <;> split <;> omega
    · intro x hx y hy
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
      exact Int.le_trans (h.prior _ hy).2.1 (bound z).1

  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_reverse.mpr (List.pairwise_map.mpr ?_),h.united,?_⟩
    · have marked : pending.Pairwise (fun x y => x ∈ pending ∧ x.start.b < y.start.b) := by
        exact sorted.imp_of_mem (fun hx _ lt => ⟨hx,lt⟩)
      apply marked.imp
      intro x y data
      obtain ⟨hx,lt⟩ := data
      intro empty aligned
      change batch.commits[x.start.b]? = none at empty
      change x.start.b + x.length = y.start.b at aligned
      rcases List.mem_append.mp hx with old|new
      · obtain ⟨e,l⟩ := h.gap x old
        simp only [f,withOffset]
        have separated : x.start.b < cut → y.start.b < cut := by
          unfold cut; split <;> omega
        split <;> split <;> first | rfl | omega
      obtain rfl := List.mem_singleton.mp new
      rw [atKey,found] at empty; contradiction
    · intro x hx y hy miss aligned
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
      change y.1.start.b + y.1.length = z.start.b at aligned
      rcases List.mem_append.mp hz with old|new
      · have := h.ahead z old y hy miss
        omega
      obtain rfl := List.mem_singleton.mp new
      have := h.complete y hy miss
      omega
  · intro x hx miss
    change x.1.start.b + x.1.length < key + row.length
    rcases List.mem_append.mp hx with new|old
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp new)
      change batch.commits[z.start.b]? = none at miss
      change z.start.b + z.length < _
      rcases List.mem_append.mp hz with past|now
      · have := (h.gap z past).1
        omega
      obtain rfl := List.mem_singleton.mp now
      rw [atKey,found] at miss; contradiction
    have := h.complete x old miss
    omega

private theorem expanded_clocks {origin : Time s} {batch : Batch r s k}
    {calendar : Calendar Work} {b : Binding s} {items : List (TimedRow s)}
    (mono : batch.Monotone origin b) (valid : (calendar.timeline 0).Valid)
    (ok : expandGaps origin batch.commits calendar = .ok items) :
    items.reverse.Pairwise (Unbroken batch.commits) ∧
    items.reverse.Pairwise (fun x y => (x.2.eval b).cycles ≤ (y.2.eval b).cycles) ∧
      ∀ x ∈ items.reverse, -(origin.eval b).cycles ≤ (x.2.eval b).cycles ∧ AtKey batch.commits x := by
  have aux (ys : List (Nat × CalendarEntry Work)) (st : GapState s)
      (safe : st.Safe origin batch.commits b)
      (subset : ∀ x ∈ ys, calendar[x.1]? = some x.2)
      (sorted : ys.Pairwise (fun x y => x.1 < y.1))
      (prev : ∀ x ∈ ys, st.prev ≤ x.1) :
      (ys.foldl (fun q z => addInterval batch.commits q z.1 z.2) st).Safe origin batch.commits b := by
    induction ys generalizing st with
    | nil => exact safe
    | cons z ys ih =>
      have hit := subset z (by simp)
      have key : z.2.start.b = z.1 := valid.key hit
      have pos := valid.positive hit 0 (Nat.le_refl _)
      simp [Calendar.timeline,CalendarEntry.stop,later,Scheduling.CycleExpr.eval] at pos
      obtain ⟨order,tail⟩ := List.pairwise_cons.mp sorted
      have first := prev z (by simp)
      apply ih _ _ (fun x hx => subset x (List.mem_cons_of_mem _ hx)) tail
      · intro x hx
        have found := subset x (List.mem_cons_of_mem _ hx)
        have stop := valid.ordered hit found (order x hx) 0 (Nat.le_refl _)
        have kx : x.2.start.b = x.1 := valid.key found
        simp [Calendar.timeline,CalendarEntry.stop,later,Scheduling.CycleExpr.eval,key,kx] at stop
        cases h : batch.commits[z.1]? <;> simpa [addInterval,h] using stop
      · cases h : batch.commits[z.1]? with
        | none => exact safe.push first key pos h
        | some p => exact safe.flush mono first key pos h
  have init : GapState.Safe origin batch.commits b {left := ticks 0 - origin} := by
    refine ⟨Nat.le_refl _,?_,?_,by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
    · simp only [Time.eval_sub,ticks,Time.eval_fixed]
      change -(origin.eval b).cycles ≤ (0 : Int) - (origin.eval b).cycles
      omega
    intro j p hit _
    simp only [Time.eval_sub,ticks,Time.eval_fixed]
    change (0 : Int) - (origin.eval b).cycles ≤ _
    rw [Int.zero_sub]
    exact mono.floor _ _ hit
  have done := aux calendar.toList _ init (fun x hx => Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hx)
    (by simpa only [Nat.compare_eq_lt] using (Std.TreeMap.ordered_keys_toList (t := calendar)))
    (fun _ _ => Nat.zero_le _)
  unfold expandGaps at ok
  simp only [Std.TreeMap.foldl_eq_foldl_toList] at ok
  split at ok <;> try contradiction
  cases ok
  refine ⟨List.pairwise_reverse.mpr done.united,List.pairwise_reverse.mpr done.ordered,?_⟩
  intro x hx
  have prior := done.prior x (List.mem_reverse.mp hx)
  exact ⟨prior.1,prior.2.2⟩

private theorem encoded_issue {ws : List (ProjectedWrite r s k)} {rows : List (Row r s k)}
    (ok : ws.mapM encodeRow = .ok rows) : ∀ row ∈ rows, row.2.1.issue = row.1.issue := by
  induction ws generalizing rows with
  | nil => cases ok; simp
  | cons w ws ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨x,hx,ok⟩ := Block.bind_ok ok
    obtain ⟨xs,hxs,ok⟩ := Block.bind_ok ok
    cases ok
    refine List.forall_mem_cons.mpr ⟨?_,ih hxs⟩
    simp only [encodeRow] at hx
    split at hx <;> try contradiction
    obtain ⟨_,_,hx⟩ := Block.bind_ok hx
    obtain ⟨p,hp,hx⟩ := Block.bind_ok hx
    cases hx
    unfold packet at hp
    split at hp <;> try contradiction
    cases hp
    rfl

private theorem PacketGroups.noCalls {commits : Std.TreeMap Nat (Packet r s)} {cs items packets tag}
    (groups : PacketGroups commits cs items packets tag)
    (direct : ∀ (j : Nat) p, commits[j]? = some p → p.call = none) :
    packets.any (·.call.isSome) = false := by
  have single {o d k xs p} (g : PacketGroup commits cs o d k xs p) : p.call = none := by
    induction g with
    | last source _ _ _ anchor =>
      split at anchor
      · exact anchor.2.2.2.trans (direct _ _ source)
      exact anchor.2.1
    | prepend _ _ _ _ _ _ effect ih => exact effect.2.2.trans ih
  induction groups with
  | nil => rfl
  | cons part _ _ ih => simp [single part,ih]

inductive Stages (cs : Captures s) (key : Nat) :
    (k : BoardKind) → List (Capture s) → List (CycleExpr × Site k) → Prop where
  | nil : Stages cs key k [] []
  | more (cold : lowerCapture x = .ok work)
      (hit : cs[(key,x.lane.val)]? = some (x,varyingRows work))
      (tail : Stages cs key (.rwg caps) xs rest) :
      Stages cs key (.rwg caps) (x::xs)
        ((.fixed key,⟨t,x.lane.val/32,.peripheral (.rwgStage x.lane (x.concrete s.lowerBinding))⟩)::rest)

private inductive Encodes : List (Capture s) → List (Capture s × List CsrAddr) → Prop where
  | nil : Encodes [] []
  | cons (ok : lowerCapture x = .ok work) (tail : Encodes xs ys) :
    Encodes (x::xs) ((x,varyingRows work)::ys)

private theorem Encodes.ofSetup {xs : List (Capture s)} {ys}
    (ok : xs.mapM (fun x => do return (x, ← lowerCapture x)) = .ok ys) :
    Encodes xs (ys.map fun (x,words) => (x,varyingRows words)) := by
  induction xs generalizing ys with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_,one,ok⟩ := Block.bind_ok ok
    obtain ⟨_,packed,one⟩ := Block.bind_ok one
    obtain ⟨_,tail,ok⟩ := Block.bind_ok ok
    cases one;cases ok
    exact .cons packed (ih tail)

private theorem addCaptures_spec {i : BoardId r} {t : Time s} {key : Nat}
    {init out : Captures s × Array (CycleExpr × Site k)} {xs ops}
    (enc : Encodes xs ops) (distinct : (xs.map (·.lane)).Nodup)
    (ok : addCaptures i t key init ops = .ok out) :
    (∃ more, out.2.toList = init.2.toList ++ more ∧ Stages out.1 key k xs more) ∧
      ∀ j lane, (j ≠ key ∨ lane ∉ xs.map (·.lane)) →
        out.1[(j,lane.val)]? = init.1[(j,lane.val)]? := by
  unfold addCaptures at ok
  induction enc generalizing init with
  | nil =>
    cases ok
    exact ⟨⟨[],by simp,.nil⟩,fun _ _ _ => rfl⟩
  | @cons x work xs ys cold _ ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,first,tail⟩ := Block.bind_ok ok
    obtain ⟨ne,distinct⟩ := List.nodup_cons.mp distinct
    obtain ⟨⟨more,rows,stages⟩,keep⟩ := ih distinct tail
    rcases init with ⟨a,b⟩
    dsimp only at first
    split at first <;> try contradiction
    obtain ⟨op,stage,first⟩ := Block.bind_ok first
    cases first
    constructor
    · simp only [Array.toList_push,List.append_assoc,List.singleton_append] at rows
      have hit := keep key x.lane (.inr ne)
      rw [Std.HashMap.getElem?_insert_self] at hit
      cases k <;> try contradiction
      cases stage
      exact ⟨_,rows,.more cold hit stages⟩
    · intro j lane no
      rw [keep j lane (no.imp_right (fun h mem => h (List.mem_cons_of_mem _ mem)))]
      have diff : (key,x.lane.val) ≠ (j,lane.val) := by
        rintro eq
        obtain ⟨rfl,e⟩ := Prod.mk.inj eq
        have := Fin.ext e
        simp [this] at no
      rw [Std.HashMap.getElem?_insert]
      simp [diff]


theorem Stages.transport {before after : Captures s} {key xs stages}
    (h : Stages before key k xs stages)
    (keep : ∀ lane : Fin 128, after[(key,lane.val)]? = before[(key,lane.val)]?) :
    Stages after key k xs stages := by
  induction h with
  | nil => exact .nil
  | more ok hit _ ih => exact .more ok ((keep _).trans hit) ih

/-- Ordered calibrated source groups and the exact lookup keys used by
the calendar. This records both the strobe and all of its staging jobs. -/
inductive SiteWrites (cs : Captures s) (commits : Std.TreeMap Nat (Packet r s)) :
    Nat → List (ProjectedWrite r s k) → List (CycleExpr × Site k) → Prop where
  | nil : SiteWrites cs commits lo [] []
  | step {w : ProjectedWrite r s k} (ordered : lo ≤ key)
      (encoded : lowerBoardOp k w.timed.payload 19 = some p.plan)
      (stored : commits[key]? = some p)
      (issue : p.issue = w.issue) (call : p.call = w.call)
      (upload : Stages cs key k w.captures pre)
      (tail : SiteWrites cs commits (key+1) ws rest) :
      SiteWrites cs commits lo (w::ws)
        (pre ++ (.fixed key,⟨desired,w.timed.channel,.peripheral w.timed.payload⟩)::rest)

private theorem stamped {i : BoardId r} {shift : Time s} {ws : List (ProjectedWrite r s k)}
    {rows : List (Row r s k)} {x y : Batch r s k}
    (enc : ws.mapM encodeRow = .ok rows) (ok : rows.foldlM (addSite i shift) x = .ok y)
    (distinct : ∀ w ∈ ws, (w.captures.map (·.lane)).Nodup) :
    let lo := if x.commits.isEmpty then 0 else x.cycle+1
    (∃ more, y.sites.toList = x.sites.toList ++ more ∧ SiteWrites y.cs y.commits lo ws more) ∧
    (∀ j < lo, y.commits[j]? = x.commits[j]? ∧
       ∀ lane : Fin 128, y.cs[(j,lane.val)]? = x.cs[(j,lane.val)]?) ∧
    (∀ (j : Nat) (p : Packet r s), y.commits[j]? = some p → x.commits[j]? = some p ∨
      ∃ w ∈ ws, p.call = w.call ∧
        ∃ d, (.fixed j,⟨d,w.timed.channel,.peripheral w.timed.payload⟩) ∈ y.sites.toList) := by
  induction ws generalizing rows x with
  | nil =>
    cases enc; cases ok
    exact ⟨⟨[],by simp,.nil⟩,fun _ _ => ⟨rfl,fun _ => rfl⟩,fun _ _ h => .inl h⟩
  | cons w ws ih =>
    intro lo
    rw [List.mapM_cons] at enc
    obtain ⟨_,hw,enc⟩ := Block.bind_ok enc
    obtain ⟨rest,tail,enc⟩ := Block.bind_ok enc
    cases enc
    simp only [encodeRow] at hw
    split at hw <;> try contradiction
    rename_i plan lowered
    obtain ⟨_,inputs,hw⟩ := Block.bind_ok hw
    obtain ⟨p,hp,hw⟩ := Block.bind_ok hw
    cases hw
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,one,ok⟩ := Block.bind_ok ok
    simp only [addSite] at one
    split at one <;> try contradiction
    rename_i gap
    split at one <;> try contradiction
    obtain ⟨⟨cs,sites⟩,jobs,one⟩ := Block.bind_ok one
    cases one
    let key := x.cycle + (w.issue - x.previous).lower.cycles.toNat
    have ge : lo ≤ key := by
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at gap
      unfold lo key
      split
      · exact Nat.zero_le _
      · have := gap.2.resolve_left (by assumption)
        omega
    obtain ⟨⟨pre,hpre,st⟩,prior⟩ := addCaptures_spec (Encodes.ofSetup inputs) (distinct w (by simp)) jobs
    obtain ⟨⟨more,added,assigned⟩,keep,all⟩ := ih tail ok (fun a h => distinct a (.tail _ h))
    simp only [Std.TreeMap.isEmpty_insert,Bool.false_eq_true,↓reduceIte,Array.toList_push] at assigned keep added
    have hp' : p.plan = plan ∧ p.issue = w.issue ∧ p.call = w.call := by
      unfold packet at hp;split at hp <;> try contradiction
      cases hp; exact ⟨rfl,rfl,rfl⟩
    have kept := keep key (Nat.lt_succ_self key)
    refine ⟨⟨_,?_,.step (desired := .fixed (shift + w.desired).lower.cycles.toNat) ge (hp'.1.symm ▸ lowered) (kept.1.trans (Std.TreeMap.getElem?_insert_self ..))
      hp'.2.1 hp'.2.2 (st.transport kept.2) assigned⟩,?_,?_⟩
    · rw [added,hpre]; simp [key]
    · intro j lt
      have smaller : j < key := Nat.lt_of_lt_of_le lt ge
      have old := keep j (Nat.lt_succ_of_lt smaller)
      constructor
      · exact old.1.trans (by rw [Std.TreeMap.getElem?_insert]; exact ite_eq_right (by simpa using Nat.ne_of_gt smaller))
      · exact fun lane => (old.2 lane).trans (prior j lane (.inl (Nat.ne_of_lt smaller)))
    · intro j q hit
      rcases all j q hit with existing|⟨a,ha,eq,site⟩
      · rw [Std.TreeMap.getElem?_insert] at existing
        split at existing
        · cases existing
          refine .inr ⟨w,by simp,hp'.2.2,?_⟩
          rename_i same
          simp at same
          rw [added]
          subst j
          exact ⟨_,List.mem_append_left _ (List.mem_append_right _ (.head _))⟩
        exact .inl existing
      exact .inr ⟨a,.tail _ ha,eq,site⟩

/-- Recover the exact issue calendar and timing witnesses, without
executing a second scheduler or inspecting any sample bindings. -/
theorem Island.Placed.clocked {a : Island r s} {entry : BoardId r → BoardCarry r s} {i}
    (placed : a.Placed entry i) (b : Binding s) :
    ∃ (ws : List (ProjectedWrite r s r.boards[i].kind))
      (cs : Captures s) (commits : Std.TreeMap Nat (Packet r s)) (sites : List (CycleExpr × Site r.boards[i].kind))
      (cal : Calendar Work) (boundary : IslandBoundary)
      (items : List (CalendarEntry Work × Time s)) (tag : Option (Nat × Nat × Time s)),
      BoardProjection i a.trace (entry i) ws (a.exit i) ∧
      SiteWrites cs commits 0 ws sites ∧
      (∀ (j : Nat) (p : Packet r s), commits[j]? = some p → ∃ w ∈ ws,
        ∃ d, (.fixed j,⟨d,w.timed.channel,.peripheral w.timed.payload⟩) ∈ sites) ∧
      ((∀ w ∈ ws, w.call = none) → (a.boards i).any (·.call.isSome) = false) ∧
      (∃ lanes, (entry i).physical.servo = some lanes ∧
        packBoard (fun _ => none) 0 i.val sites lanes
          (fun due lane => cs[(due.b,lane.val)]?.elim [] Prod.snd) #[] = .ok (cal,boundary)) ∧
      (cal.timeline 0).Valid ∧ items.map Prod.fst = cal.toList.map Prod.snd ∧
      PacketGroups commits cs items (a.boards i) tag ∧
      items.Pairwise (Unbroken commits) ∧
      items.Pairwise (fun x y => (x.2.eval b).cycles ≤ (y.2.eval b).cycles) ∧
      ∀ x ∈ items, -(a.origin.eval b).cycles ≤ (x.2.eval b).cycles ∧
        AtDeadline commits x.1 x.2 := by
  obtain ⟨ws,d,projection,enc,run,_⟩ := placed
  unfold encodeWrites at enc
  obtain ⟨rows,encoded,enc⟩ := Block.bind_ok enc
  cases enc
  unfold Draft.pack at run
  obtain ⟨batch,added,run⟩ := Block.bind_ok run
  split at run <;> try contradiction
  rename_i lanes known
  obtain ⟨⟨cal,boundary⟩,packed,st⟩ := Block.bind_ok run
  obtain ⟨items,tag,expansion,shape,partition⟩ := placed_groups st
  unfold Except.mapError at packed
  split at packed <;> try contradiction
  cases packed
  rename_i success
  obtain ⟨⟨more,shapeSites,writes⟩,_,lookup⟩ := stamped encoded added projection.distinct
  simp only [List.nil_append] at shapeSites
  rw [← shapeSites] at writes
  refine ⟨ws,_,_,_,cal,boundary,items.reverse,tag,projection,writes,?_,?_,⟨lanes,known,success⟩,?_⟩
  · intro j p h
    rcases lookup j p h with bad|⟨w,mem,_,site⟩
    · simp at bad
    exact ⟨w,mem,site⟩
  · intro plain
    apply partition.noCalls
    intro j p h
    rcases lookup j p h with bad|⟨w,mem,eq,_⟩
    · simp at bad
    exact eq.trans (plain w mem)
  · have valid : (cal.timeline 0).Valid := by
      obtain ⟨_,_,_,_,last,_,_,_,eq,_⟩ := packBoard_steps success
      exact eq ▸ last.calendar.valid
    have order := expanded_clocks (batch_monotone b (encoded_issue encoded) added) valid expansion
    refine ⟨valid,shape,partition,order.1,order.2.1,?_⟩
    intro x hx
    have mem := List.mem_map_of_mem (f := Prod.fst) hx
    rw [shape] at mem
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp mem
    have hit : cal[z.1]? = some x.1 :=
      eq ▸ Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hz
    obtain ⟨base,atKey⟩ := order.2.2 x hx
    exact ⟨base,fun due => ⟨packBoard_deadline success hit due, atKey⟩⟩

/-- The protected interval ends at the beginning of the next setup,
even when a preload was split off or folded into a later commit. -/
inductive Deadlines (b : Binding s) (finish : Int) (drain : FetchGap s) :
    Int → List (FetchGap s × Packet r s) → List (Packet r s) → Prop
  | done {arm} (gap : (drain.delay.eval b).cycles = finish - arm) (ok : arm ≤ finish) :
      Deadlines b finish drain arm [] []
  | step {arm : Int} {g : FetchGap s} {p : Packet r s} {steps} {ps : List (Packet r s)}
      (gap : (FetchGap.delay g |>.eval b).cycles = (p.start.eval b).cycles - arm)
      (ok : arm ≤ (p.start.eval b).cycles)
      (protection : ∀ q ∈ ps, p.plan.updatePorts &&& q.ports ≠ 0 →
        (p.issue.eval b).cycles + (parUpdCycles : Int) ≤ (q.start.eval b).cycles)
      (tail : Deadlines b finish drain ((p.issue.eval b).cycles+1) steps ps) :
      Deadlines b finish drain arm ((g,p)::steps) (p::ps)

private theorem direct_deadlines (ps : List (Packet r s)) (finish : Time s)
    (acc : Streams r s) {b : Binding s}
    (fits : FitsAt b (acc.direct.eval b).cycles (finish.eval b).cycles ps) :
    let out := (ps.map Reservation.ordinary).foldl appendStream acc
    ∃ steps, out.inlineSteps.toList = acc.inlineSteps.toList ++ steps ∧
      Deadlines b (finish.eval b).cycles ⟨out.direct,finish⟩ (acc.direct.eval b).cycles steps ps := by
  induction ps generalizing acc with
  | nil =>
    exact ⟨[],by simp,.done (by simp only [FetchGap.delay,Time.eval_sub]; rfl) fits⟩
  | cons p ps ih =>
    obtain ⟨first,safe,rest⟩ := fits
    let next := appendStream acc (.ordinary p)
    have arm : (next.direct.eval b).cycles = (p.issue.eval b).cycles + 1 := by
      change (p.stop.eval b).cycles = _
      rw [Packet.stop,Time.eval_add,ticks,Time.eval_fixed]
      rfl
    obtain ⟨steps,eq,tail⟩ := ih next (by rw [arm]; exact rest)
    rw [arm] at tail
    refine ⟨(⟨acc.direct,p.start⟩,p)::steps,?_,.step ?_ ?_ safe tail⟩
    · simp only [List.map_cons,List.foldl_cons]
      rw [eq]
      simp [next,appendStream]
    · simp only [FetchGap.delay,Time.eval_sub]; rfl
    · rw [Packet.start_cycle]; omega

theorem Island.deadlines (a : Island r s) (i : BoardId r) (b : Binding s)
    (res : a.reservations i = (a.boards i).map Reservation.ordinary) :
    Deadlines b (a.finish.eval b).cycles (a.stream i).2.drain (-(a.origin.eval b).cycles)
      (a.stream i).2.steps.toList (a.boards i) := by
  have fits := a.board_sound i b
  let arm := Time.fixed 0 - a.origin
  have neg : (arm.eval b).cycles = -(a.origin.eval b).cycles := by
    rw [show arm = _ from rfl,Time.eval_sub,Time.eval_fixed]
    exact Int.zero_sub _
  rw [← neg] at fits ⊢
  obtain ⟨steps,eq,seq⟩ := direct_deadlines _ a.finish {arm,direct := arm} fits
  unfold Island.stream streams
  rw [res]
  simp only [List.nil_append] at eq
  rw [eq]
  exact seq


def ordinaryStep (x : FetchGap s × Packet r s) := (x.1,Reservation.ordinary x.2)

/-- Without calls, a prepared gap always feeds the same packet as the
inline gap, including split preloads and the final drain. -/
theorem Island.same_steps (a : Island r s) (i : BoardId r)
    (res : a.reservations i = (a.boards i).map Reservation.ordinary) :
    (a.stream i).1.steps.toList = (a.stream i).2.steps.toList.map ordinaryStep ∧
      (a.stream i).1.drain = (a.stream i).2.drain := by
  have keep (ps : List (Packet r s)) (acc : Streams r s)
      (same : acc.arm = acc.direct)
      (eq : acc.linked.toList = acc.inlineSteps.toList.map ordinaryStep) :
      let out := (ps.map Reservation.ordinary).foldl appendStream acc
      out.linked.toList = out.inlineSteps.toList.map ordinaryStep ∧ out.arm = out.direct := by
    induction ps generalizing acc with
    | nil => exact ⟨eq,same⟩
    | cons p ps ih =>
      simp only [List.map_cons,List.foldl_cons]
      exact ih _ rfl (by simp [appendStream,eq,same,ordinaryStep,Reservation.start])
  let t := Time.fixed 0 - a.origin
  have eq := keep (a.boards i) {arm := t,direct := t} rfl rfl
  unfold Island.stream streams
  rw [res]
  exact ⟨eq.1,congrArg (fun d => FetchGap.mk d a.finish) eq.2⟩

def Fires (commits : Std.TreeMap Nat (Packet r s)) (x : CalendarEntry Work) (i : Fin 4) :=
  x.start.b = x.context.calibratedIssueCycle.b ∧
  ∃ q, commits[x.start.b]? = some q ∧ q.plan.updatePorts.getLsbD i.val

def Touches (commits : Std.TreeMap Nat (Packet r s)) (x : CalendarEntry Work) (i : Fin 4) :=
  Fires commits x i ∨ ∃ t, x.payload = .tone [t] ∧ t.lane.val / 32 = i.val

private theorem tone_access {x : CalendarEntry Work} {i : Fin 4}
    (h : ∃ t, x.payload = .tone [t] ∧ t.lane.val / 32 = i.val) :
    (stagedPorts x.payload).getLsbD i.val := by
  obtain ⟨t,pay,eq⟩ := h
  simp only [pay,stagedPorts,List.foldl_cons,List.foldl_nil,eq]
  exact (by decide : ∀ j : Fin 4, ((0 : BitVec 4) ||| (1 <<< j.val)).getLsbD j.val = true) i

private theorem PacketGroup.access {q : Packet r s}
    (g : PacketGroup commits cs offset due key xs q) (b : Binding s)
    (anchored : ∀ row ∈ xs, AtDeadline commits row offset) :
    ∀ x ∈ xs, key ≤ x.start.b ∧ ∀ i : Fin 4,
      (Fires commits x i → q.plan.updatePorts.getLsbD i.val ∧
        (q.issue.eval b).cycles = (offset.eval b).cycles + x.start.b) ∧
      (Touches commits x i → q.ports.getLsbD i.val) := by
  induction g with
  | @last row p q source _ _ ports anchor =>
    intro x hx
    obtain rfl : x = row := List.mem_singleton.mp hx
    refine ⟨Nat.le_refl _,fun i => ?_⟩
    have fire (h : Fires commits x i) : q.plan.updatePorts.getLsbD i.val ∧
        (q.issue.eval b).cycles = (offset.eval b).cycles + x.start.b := by
      obtain ⟨hit,w,stored,mask⟩ := h
      rw [ite_eq_left hit] at anchor
      rw [← hit,stored] at source
      cases source
      rw [anchor.2.2.1,anchor.2.1,(anchored x (.head _) hit).2 p stored,Time.eval_sub,ticks,Time.eval_fixed]
      refine ⟨mask,?_⟩
      change (p.issue.eval b).cycles = (p.issue.eval b).cycles - (x.start.b : Int) + x.start.b
      omega
    refine ⟨fire,?_⟩
    rintro (h|h)
    · simp [Packet.ports,(fire h).1]
    · simp only [Packet.ports,ports,BitVec.getLsbD_or,tone_access h,Bool.true_or]
  | @prepend row q next xs work _ setup _ _ _ ports effect ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · refine ⟨Nat.le_refl _,fun i => ⟨fun h => False.elim (setup h.1),?_⟩⟩
      rintro (h|h)
      · exact False.elim (setup h.1)
      · simp only [Packet.ports,ports,BitVec.getLsbD_or,tone_access h,Bool.or_true,Bool.true_or]
    obtain ⟨bound,valid⟩ := ih (fun y hy => anchored y (.tail _ hy)) x mem
    refine ⟨by omega,fun i => ?_⟩
    rw [effect.1,effect.2.1]
    refine ⟨(valid i).1,fun h => ?_⟩
    have old := (valid i).2 h
    simp only [Packet.ports,BitVec.getLsbD_or,Bool.or_eq_true] at old ⊢
    rw [ports,effect.2.1,BitVec.getLsbD_or,Bool.or_eq_true]
    grind

private theorem PacketGroups.touch {items tag ps} {b : Binding s}
    (groups : PacketGroups commits cs items ps tag)
    (anchors : ∀ z ∈ items, AtDeadline commits z.1 z.2)
    (z : CalendarEntry Work × Time s) (mem : z ∈ items) (i : Fin 4) (touch : Touches commits z.1 i) :
    ∃ q ∈ ps, q.ports.getLsbD i.val ∧
      (q.start.eval b).cycles ≤ (z.2.eval b).cycles + z.1.start.b := by
  induction groups with
  | nil => contradiction
  | @cons off _ _ xs ys p ps _ part _ _ ih =>
    have partA : ∀ x ∈ xs, AtDeadline commits x off :=
      fun x hx => anchors _ (List.mem_append_left _ (List.mem_map_of_mem hx))
    rcases List.mem_append.mp mem with here|later
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp here
      have info := part.access b partA x hx
      refine ⟨p,.head _,(info.2 i).2 touch,?_⟩
      rw [part.start b partA]
      exact Int.add_le_add_left (Int.ofNat_le.mpr info.1) _
    obtain ⟨q,hq,yes,lo⟩ := ih (fun a ha => anchors a (List.mem_append_right _ ha)) later
    exact ⟨q,.tail _ hq,yes,lo⟩

/-- An ordinary Host strobe protects the first cycle of every subsequent
upload or update on that port, even across packet boundaries. -/
theorem PacketGroups.spacing {items tag ps} {b : Binding s}
    (groups : PacketGroups commits cs items ps tag)
    (anchors : ∀ z ∈ items, AtDeadline commits z.1 z.2)
    (times : Deadlines b finish drain arm steps ps) :
    items.Pairwise fun x y => ∀ i : Fin 4, Fires commits x.1 i → Touches commits y.1 i →
      (x.2.eval b).cycles + x.1.start.b + (parUpdCycles : Int) ≤
        (y.2.eval b).cycles + y.1.start.b := by
  induction groups generalizing arm steps with
  | nil => exact .nil
  | @cons off _ _ xs ys p ps _ part seam rest ih =>
    clear seam
    cases times with
    | step gap ok protection tail =>
      have tailA := fun a ha => anchors a (List.mem_append_right _ ha)
      have partA : ∀ x ∈ xs, AtDeadline commits x off :=
        fun x hx => anchors _ (List.mem_append_left _ (List.mem_map_of_mem hx))
      refine List.pairwise_append.mpr ⟨?_,ih tailA tail,?_⟩
      · clear ih anchors tailA partA gap ok protection tail
        induction part with
        | last => simp
        | prepend _ setup _ _ _ _ _ prev =>
          rw [List.map_cons,List.pairwise_cons]
          exact ⟨fun _ _ _ h => False.elim (setup h.1),prev⟩
      intro z hz w hw i fire touch
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      obtain ⟨onPort,eq⟩ := ((part.access b partA x hx).2 i).1 fire
      obtain ⟨q,hq,next,lo⟩ := rest.touch (b := b) tailA w hw i touch
      have both : p.plan.updatePorts &&& q.ports ≠ 0 := by
        intro none
        have bad := congrArg (fun a : BitVec 4 => a.getLsbD i.val) none
        simp only [BitVec.getLsbD_and,onPort,next] at bad
        simp at bad
      have bound := protection q hq both
      rw [eq] at bound
      exact Int.le_trans bound lo

def Earlier (b : Binding s) (x y : ProjectedWrite r s k) :=
  (x.issue.eval b).cycles < (y.issue.eval b).cycles

private theorem batch_order {i : BoardId r} {rows : List (Row r s k)} {shift : Time s}
    {first last : Batch r s k} (b : Binding s)
    (ok : rows.foldlM (addSite i shift) first = .ok last) :
    (∀ w ∈ rows.map Prod.fst, (first.previous.eval b).cycles ≤ (w.issue.eval b).cycles ∧
      (first.commits.isEmpty = false → (first.previous.eval b).cycles < (w.issue.eval b).cycles)) ∧
    (rows.map Prod.fst).Pairwise (Earlier b) := by
  induction rows generalizing first with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨w,p,ops⟩ := row
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,head,tail⟩ := Block.bind_ok ok
    unfold addSite at head
    dsimp only at head
    split at head <;> try contradiction
    rename_i gap
    split at head <;> try contradiction
    obtain ⟨_,_,head⟩ := Block.bind_ok head
    cases head
    obtain ⟨later,pairs⟩ := ih tail
    dsimp only at later
    have bounds := ((w.issue - first.previous).eval_bounds b).1
    rw [Time.eval_sub] at bounds
    change _ ≤ (w.issue.eval b).cycles - (first.previous.eval b).cycles at bounds
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at gap
    have rise : (first.previous.eval b).cycles ≤ (w.issue.eval b).cycles := by omega
    have higher (q) (hq : q ∈ rows.map Prod.fst) :=
      (later q hq).2 (by simp)
    refine ⟨List.forall_mem_cons.mpr ⟨⟨rise,?_⟩,?_⟩,List.pairwise_cons.mpr ⟨higher,pairs⟩⟩
    · intro nonempty
      change (first.previous.eval b).cycles < (w.issue.eval b).cycles
      have := gap.2.resolve_left (by simp [nonempty])
      omega
    · intro q hq
      have := Int.lt_of_le_of_lt rise (higher q hq)
      exact ⟨Int.le_of_lt this,fun _ => this⟩

private theorem encoded_fst {rows : List (Row r s k)}
    {ws : List (ProjectedWrite r s k)} (ok : ws.mapM encodeRow = .ok rows) :
    rows.map Prod.fst = ws := by
  induction ws generalizing rows with
  | nil => cases ok; rfl
  | cons w ws ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨x,hx,ok⟩ := Block.bind_ok ok
    obtain ⟨xs,hxs,ok⟩ := Block.bind_ok ok
    cases ok
    rw [List.map_cons,ih hxs]
    unfold encodeRow at hx
    split at hx <;> try contradiction
    obtain ⟨_,_,hx⟩ := Block.bind_ok hx
    obtain ⟨_,_,hx⟩ := Block.bind_ok hx
    cases hx
    rfl


theorem Island.Placed.window {a : Island r s} {entry : BoardId r → BoardCarry r s} {i}
    {ws : List (ProjectedWrite r s r.boards[i].kind)}
    (placed : a.Placed entry i)
    (picked : BoardProjection i a.trace (entry i) ws (a.exit i)) (b : Binding s) :
    (∀ w ∈ ws, -(a.origin.eval b).cycles ≤ (w.issue.eval b).cycles) ∧
    ws.Pairwise (Earlier b) := by
  obtain ⟨ys,d,hp,he,pack,_⟩ := placed
  have eq : ys = ws := by
    obtain ⟨_,_,_,_,raw,resolve,_,g,_⟩ := hp
    obtain ⟨_,_,_,_,raw',resolve',_,g',_⟩ := picked
    cases Except.ok.inj (raw.symm.trans raw')
    cases Except.ok.inj (resolve.symm.trans resolve')
    exact Except.ok.inj (g.symm.trans g')
  subst ys
  unfold encodeWrites at he
  obtain ⟨rows,h,he⟩ := Block.bind_ok he
  cases he
  unfold Draft.pack at pack
  obtain ⟨_,fold,_⟩ := Block.bind_ok pack
  obtain ⟨lo,order⟩ := batch_order b fold
  rw [← encoded_fst h]
  refine ⟨fun w hw => ?_,order⟩
  have bound : ((ticks 0 - a.origin).eval b).cycles ≤ (w.issue.eval b).cycles := (lo w hw).1
  rw [Time.eval_sub, ticks, Time.eval_fixed] at bound
  change 0 - (a.origin.eval b).cycles ≤ _ at bound
  simpa using bound

namespace Mono

abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩

structure Edit where
  offset : Int
  mask : Word
  value : Word

def Edit.small (e : Edit) :=
  e.mask ≠ 0 ∧ e.mask ≠ -1 ∧ e.value ≠ -1 ∧
    (MasterOp.lower (.ttlWrite e.mask e.value) 19).prepare = []

def TaggedWrite (tag : Option (CallEdge rack s)) (b : Binding s) (w : ProjectedWrite rack s .master) (e : Edit) :=
  (w.issue.eval b).cycles = e.offset ∧ (w.desired.eval b).cycles = e.offset ∧
  w.timed.payload = MasterOp.ttlWrite e.mask e.value ∧ w.captures = [] ∧ w.call = tag ∧ e.small

def Tagged (tag : Option (CallEdge rack s)) (b : Binding s) (p : Packet rack s) (e : Edit) :=
  (p.issue.eval b).cycles = e.offset ∧ (p.desired.eval b).cycles = e.offset ∧
  p.prep = 0 ∧ p.budget = ⟨0,1,1⟩ ∧ p.call = tag ∧ e.small ∧
  p.work = [.fixed (MasterOp.lower (.ttlWrite e.mask e.value) 19).issue]

abbrev Raw (b : Binding s) := TaggedWrite none b
abbrev Encoded (b : Binding s) := Tagged none b

private theorem encode_direct {tag} {b : Binding s} {w : ProjectedWrite rack s .master}
    {row : Row rack s .master} {e : Edit} (raw : TaggedWrite tag b w e)
    (ok : encodeRow w = .ok row) : Direct row ∧ Tagged tag b row.2.1 e ∧
      row.2.1.issue = w.issue ∧ row.2.1.plan = MasterOp.lower (.ttlWrite e.mask e.value) 19 := by
  obtain ⟨due,want,pay,cap,call,small⟩ := raw
  obtain ⟨x,pos,rhs,amk,_⟩ := MasterOp.immediate small.2.1 small.2.2.1 small.2.2.2
  have plain := small.2.2.2
  have zero := MasterOp.ttl_ports e.mask e.value
  unfold encodeRow at ok
  simp only [cap,pay,lowerBoardOp,List.mapM_nil,pure_bind,call,PeripheralPlan.words,
    plain,List.flatMap_nil,List.nil_append,List.map_cons,List.map_nil] at ok
  obtain ⟨p,hp,ok⟩ := Block.bind_ok ok
  cases ok
  unfold packet at hp
  split at hp <;> try contradiction
  cases hp
  refine ⟨⟨_,_,_,_,pay,rfl,plain,amk,zero.2,?_,rfl⟩,⟨due,want,rfl,?_,rfl,small,rfl⟩,rfl,rfl⟩
  · exact congrArg (fun i => [Materialization.fixed i]) amk
  · change TimedOp.Budget.peripheral .commit {MasterOp.lower (.ttlWrite e.mask e.value) 19 with prepare := []} 0 = _
    simp only [TimedOp.Budget.peripheral,zero.1]
    rfl

inductive Rows (R : α → β → Prop) : List α → List β → Prop
  | nil : Rows R [] []
  | cons {x y xs ys} (head : R x y) (tail : Rows R xs ys) : Rows R (x::xs) (y::ys)

private theorem encode_all {b : Binding s} {ws : List (ProjectedWrite rack s .master)}
    {rows : List (Row rack s .master)} {es : List Edit} (raw : Rows (Raw b) ws es)
    (ok : ws.mapM encodeRow = .ok rows) :
    (∀ row ∈ rows, Direct row) ∧ Rows (Encoded b) (rows.map (·.2.1)) es := by
  induction raw generalizing rows with
  | nil => cases ok; exact ⟨by simp,.nil⟩
  | cons head _ ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨x,hx,ok⟩ := Block.bind_ok ok
    obtain ⟨xs,hxs,ok⟩ := Block.bind_ok ok
    cases ok
    obtain ⟨d,h,_⟩ := encode_direct head hx
    obtain ⟨ds,t⟩ := ih hxs
    exact ⟨List.forall_mem_cons.mpr ⟨d,ds⟩,.cons h t⟩

theorem Tagged.setup {tag} {b : Binding s} {p : Packet rack s} {e} (h : Tagged tag b p e) :
    p.setup = [.fixed (MasterOp.lower (.ttlWrite e.mask e.value) 19).issue] := by
  unfold Packet.setup
  rw [h.2.2.2.2.2.2]
  rfl

private theorem noCalls {b : Binding s} {ps : List (Packet rack s)} {es}
    (h : Rows (Encoded b) ps es) : ps.any (·.call.isSome) = false := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp [head.2.2.2.2.1,ih]

/-- Delivery preserves the two tagged writes as a pair, including their
literal machine plans, before the two invocation formats diverge. -/
theorem delivered_pair {b : Binding s} {a : Island rack s} {entry : BoardId rack → BoardCarry rack s}
    (placed : a.Placed entry 0) {w x : ProjectedWrite rack s .master} {e f c}
    (proj : BoardProjection (r := rack) 0 a.trace (entry 0) [w,x] (a.exit 0))
    (rise : TaggedWrite (some (.enter 0 c)) b w e)
    (fall : TaggedWrite (some (.leave 0)) b x f) :
    ∃ high low, a.boards 0 = [high,low] ∧
      Tagged (some (.enter 0 c)) b high e ∧ Tagged (some (.leave 0)) b low f ∧
      high.issue = w.issue ∧ low.issue = x.issue ∧
      high.plan = MasterOp.lower (.ttlWrite e.mask e.value) 19 ∧
      low.plan = MasterOp.lower (.ttlWrite f.mask f.value) 19 ∧
      ∃ plans : Vector (List (Packet rack s)) 1, plans[0] = [high,low] ∧
        preRoll a.trace = .ok a.shift ∧ envelope a.trace.cursor a.shift plans = .ok (a.origin,a.finish) := by
  obtain ⟨ws,d,hp,he,pack,_,plans,matchPlans,rest⟩ := placed
  have eq : ws = [w,x] := by
    obtain ⟨_,_,_,_,raw,resolve,_,g,_⟩ := hp
    obtain ⟨_,_,_,_,raw',resolve',_,g',_⟩ := proj
    cases Except.ok.inj (raw.symm.trans raw')
    cases Except.ok.inj (resolve.symm.trans resolve')
    exact Except.ok.inj (g.symm.trans g')
  subst ws
  unfold encodeWrites at he
  obtain ⟨rows,h,he⟩ := Block.bind_ok he
  cases he
  rw [List.mapM_cons] at h
  obtain ⟨hi,h1,h⟩ := Block.bind_ok h
  obtain ⟨rest,h2,h⟩ := Block.bind_ok h
  cases h
  rw [List.mapM_cons] at h2
  obtain ⟨lo,h3,h2⟩ := Block.bind_ok h2
  simp only [List.mapM_nil,pure_bind] at h2
  cases h2
  obtain ⟨d1,up,i1,p1⟩ := encode_direct rise h1
  obtain ⟨d2,down,i2,p2⟩ := encode_direct fall h3
  have direct : ∀ row ∈ [hi,lo], Direct row := by
    intro row mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> assumption
  exact ⟨_,_,pack_direct direct pack,up,down,i1,i2,p1,p2,plans,matchPlans,rest⟩

def callLead (a : Island rack s) (c : Syscall.WidthCall rack s) : FetchGap s :=
  ⟨Time.fixed 0-a.origin,c.issue⟩
def callDrain (a : Island rack s) (c : Syscall.WidthCall rack s) : FetchGap s :=
  ⟨c.completion,a.finish⟩

theorem pair_streams {a : Island rack s} {high low : Packet rack s} {c}
    {proof : PulsePlacement c high low} (res : a.reservations 0 = [.invoke c high low proof]) : a.stream 0 =
      (⟨#[(callLead a c,.invoke c high low proof)],callDrain a c⟩,
       ⟨#[(⟨Time.fixed 0-a.origin,high.start⟩,high),(callInterior high low,low)],
         ⟨low.stop,a.finish⟩⟩) := by
  unfold Island.stream
  simp only [CatSeq.Source.streams,res]
  rfl

theorem reserved_pair {a : Island rack s} {entry : BoardId rack → BoardCarry rack s}
    (placed : a.Placed entry 0) {high low : Packet rack s} {c}
    (pair : a.boards 0 = [high,low])
    (up : high.call = some (.enter 0 c)) (down : low.call = some (.leave 0)) :
    ∃ proof, a.reservations 0 = [.invoke c high low proof] ∧ high.issue = c.risingIssue ∧
      low.issue = c.fallingIssue ∧ ∀ b, c.release.eval b ≤ a.finish.eval b := by
  obtain ⟨_,_,_,_,_,res,_⟩ := placed
  rw [pair] at res
  simp [reservations,up,down] at res
  cases cert : certifyPulse c high low with
  | error => rw [cert] at res; contradiction
  | ok proof =>
    rw [cert] at res
    simp [bind,Except.bind] at res
    cases ready : c.requireReady a.finish with
    | error => rw [ready] at res;contradiction
    | ok safe =>
      refine ⟨proof.down,?_,proof.down.rise,proof.down.fall,safe.down⟩
      obtain ⟨_,_,last⟩ := Block.bind_ok res
      repeat' first | contradiction | exact (Except.ok.inj last).symm | split at last

theorem delivered {b : Binding s} {a : Island rack s} {entry : BoardId rack → BoardCarry rack s}
    (placed : a.Placed entry 0) {es : List Edit}
    (projection : ∀ ws, BoardProjection (r := rack) 0 a.trace (entry 0) ws (a.exit 0) →
      ws.Pairwise (Earlier b) → Rows (Raw b) ws es) :
    Rows (Encoded b) (a.boards 0) es ∧ a.reservations 0 = (a.boards 0).map Reservation.ordinary ∧
    ∃ plans : Vector (List (Packet rack s)) 1, plans[0] = a.boards 0 ∧
      preRoll a.trace = .ok a.shift ∧
      envelope a.trace.cursor a.shift plans = .ok (a.origin,a.finish) := by
  obtain ⟨ws,d,hp,he,pack,hr,plans,eq,shift,env⟩ := placed
  unfold encodeWrites at he
  obtain ⟨rows,h,he⟩ := Block.bind_ok he
  cases he
  have sorted : ws.Pairwise (Earlier b) := by
    unfold Draft.pack at pack
    obtain ⟨_,fold,_⟩ := Block.bind_ok pack
    rw [← encoded_fst h]
    exact (batch_order b fold).2
  obtain ⟨direct,order⟩ := encode_all (projection ws hp sorted) h
  have packed := pack_direct direct pack
  rw [← packed] at order
  unfold reservations at hr
  rw [noCalls order] at hr
  refine ⟨order,?_,plans,eq.trans packed.symm,shift,env⟩
  exact (Except.ok.inj hr).symm

private abbrev due (b : Binding s) (p : Packet rack s) := (p.desired.eval b).cycles

private theorem ordered {b : Binding s} {ps : List (Packet rack s)} {es start stop}
    (enc : Rows (Encoded b) ps es) (fits : FitsAt b start stop ps) :
    (∀ p ∈ ps, start ≤ due b p) ∧ ps.Pairwise (fun p q => due b p < due b q) := by
  induction enc generalizing start with
  | nil => simp
  | @cons p e ps es h _ ih =>
    obtain ⟨first,_,tail⟩ := fits
    obtain ⟨low,rest⟩ := ih tail
    have atTick : due b p = (p.issue.eval b).cycles := h.2.1.trans h.1.symm
    simp only [List.forall_mem_cons,List.pairwise_cons]
    exact ⟨⟨by omega,fun q hq => by have := low q hq; omega⟩,
      fun q hq => by have := low q hq; omega,rest⟩

private theorem deadlines {orig ps : List (Packet rack s)} {acc result : Edges s} (b : Binding s)
    (ok : ps.foldlM (extendEdges orig) acc = .ok result) :
    (∀ t, acc.prev = some t → ∀ p ∈ ps, (t.eval b).cycles ≤ due b p) ∧
      ps.Pairwise (fun p q => due b p ≤ due b q) := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,h,tail⟩ := Block.bind_ok ok
    have spec : mid.prev = some p.desired ∧
        ∀ t, acc.prev = some t → (t.eval b).cycles ≤ due b p := by
      unfold extendEdges at h
      obtain ⟨_,checked,h⟩ := Block.bind_ok h
      constructor
      · simp only at h
        split at h <;> cases h <;> rfl
      · intro t ht
        unfold checkPrevious at checked
        rw [ht] at checked
        simp only at checked
        split at checked
        · exact Time.precedes_sound (by assumption) b
        · split at checked <;> contradiction
    obtain ⟨all,pairs⟩ := ih tail
    have low := all _ spec.1
    refine ⟨fun t ht => List.forall_mem_cons.mpr ⟨spec.2 t ht,?_⟩,List.pairwise_cons.mpr ⟨low,pairs⟩⟩
    exact fun q hq => Int.le_trans (spec.2 t ht) (low q hq)

def starts : List Edit → Nat → List Int
  | [], _ => []
  | e :: es, n => (n - e.offset) :: starts es (n+1)

def ends (es : List Edit) := es.map (fun e => e.offset + 1)

private theorem edges {b : Binding s} {orig ps : List (Packet rack s)} {es acc result}
    (enc : Rows (Encoded b) ps es)
    (ok : ps.foldlM (extendEdges orig) acc = .ok result) :
    result.starts.map (fun t => (t.eval b).cycles) =
      (starts es acc.work).reverse ++ acc.starts.map (fun t => (t.eval b).cycles) ∧
    result.ends.map (fun t => (t.eval b).cycles) =
      (ends es).reverse ++ acc.ends.map (fun t => (t.eval b).cycles) := by
  induction enc generalizing acc with
  | nil => cases ok; simp [starts,ends]
  | @cons p e ps es h _ ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,hp,tail⟩ := Block.bind_ok ok
    unfold extendEdges at hp
    obtain ⟨_,_,hp⟩ := Block.bind_ok hp
    rw [h.2.2.2.2.1,h.2.2.2.1] at hp
    cases hp
    obtain ⟨early,late⟩ := ih tail
    have sub (x y : Duration) : (x-y).cycles = x.cycles - y.cycles := rfl
    have add (x y : Duration) : (x+y).cycles = x.cycles + y.cycles := rfl
    simp only [early,late,sub,add,starts,ends,
      List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,
      Nat.add_zero,ticks,Time.eval_sub,Time.eval_add,Time.eval_fixed,h.1,h.2.1]
    exact ⟨trivial,rfl⟩

theorem pair_window {a : Island rack s} {b : Binding s} {e f c}
    {high low : Packet rack s} {plans : Vector (List (Packet rack s)) 1}
    (eq : plans[0] = [high,low]) (env : envelope a.trace.cursor a.shift plans = .ok (a.origin,a.finish))
    (up : Tagged (some (.enter 0 c)) b high e)
    (down : Tagged (some (.leave 0)) b low f) (seq : e.offset < f.offset) :
    [(a.shift.eval b).cycles,1-f.offset,0-(c.issue.eval b).cycles,0-e.offset].max? =
      some (a.origin.eval b).cycles ∧
    [(a.trace.cursor.eval b).cycles,f.offset+1,(c.release.eval b).cycles,e.offset+1].max? =
      some (a.finish.eval b).cycles := by
  have one : plans.toList = [[high,low]] := by
    have one : plans.toList = [plans[0]] := by
      apply List.ext_getElem
      · simp
      intro i hi _
      simp at hi
      obtain rfl : i = 0 := by omega
      exact Vector.getElem_toList _
    rw [one,eq]
  unfold envelope at env
  rw [← Vector.foldlM_toList,one,List.foldlM_cons] at env
  obtain ⟨out,h,env⟩ := Block.bind_ok env
  simp only [List.foldlM_nil,bind_pure] at h
  obtain ⟨_,lead,env⟩ := Block.bind_ok env
  obtain ⟨_,stop,env⟩ := Block.bind_ok env
  cases env
  unfold boardEdges at h
  have perm := (Scheduling.Placement.byDeadline_order
    (fun p : Packet rack s => p.desired.lower.cycles) [high,low]).1
  have order : [high,low].Pairwise (fun p q => due b p < due b q) := by
    simp [due,up.2.1,down.2.1,seq]
  rw [Device.restore (due b) order (deadlines b h).2 perm,List.foldlM_cons] at h
  obtain ⟨mid,h1,h⟩ := Block.bind_ok h
  rw [List.foldlM_cons] at h
  obtain ⟨last,h2,h⟩ := Block.bind_ok h
  cases h
  unfold extendEdges at h1 h2
  obtain ⟨_,_,h1⟩ := Block.bind_ok h1
  rw [up.2.2.2.2.1,up.2.2.2.1] at h1
  cases h1
  obtain ⟨_,_,h2⟩ := Block.bind_ok h2
  rw [down.2.2.2.2.1,down.2.2.2.1] at h2
  cases h2
  have l := Time.maximum_sound lead b
  have u := Time.maximum_sound stop b
  have sub (x y : Duration) : (x-y).cycles = x.cycles - y.cycles := rfl
  have add (x y : Duration) : (x+y).cycles = x.cycles + y.cycles := rfl
  simp only [sub,add,List.map_cons,List.map_nil,
    ticks,Time.eval_sub,Time.eval_add,Time.eval_fixed,up.1,up.2.1,down.1,down.2.1] at l u
  exact ⟨l,u⟩

private theorem window {a : Island rack s} {entry : BoardId rack → BoardCarry rack s}
    {b : Binding s} (placed : a.Placed entry 0) {es : List Edit}
    (projection : ∀ ws, BoardProjection (r := rack) 0 a.trace (entry 0) ws (a.exit 0) →
      ws.Pairwise (Earlier b) → Rows (Raw b) ws es) :
    (∃ ps, Rows (Encoded b) ps es ∧ a.reservations 0 = ps.map Reservation.ordinary ∧
      FitsAt b (-(a.origin.eval b).cycles) (a.finish.eval b).cycles ps) ∧
    preRoll a.trace = .ok a.shift ∧
    ((a.shift.eval b).cycles :: (starts es 0).reverse).max? = some (a.origin.eval b).cycles ∧
    ((a.trace.cursor.eval b).cycles :: (ends es).reverse).max? = some (a.finish.eval b).cycles := by
  obtain ⟨enc,res,plans,eq,roll,ok⟩ := delivered placed projection
  have fits := a.board_sound 0 b
  refine ⟨⟨_,enc,res,fits⟩,roll,?_⟩
  have one : plans.toList = [a.boards 0] := by
    apply List.ext_getElem
    · simp
    intro i hi _
    simp at hi
    obtain rfl : i = 0 := by omega
    exact (Vector.getElem_toList _).trans eq
  unfold envelope at ok
  rw [← Vector.foldlM_toList,one,List.foldlM_cons] at ok
  obtain ⟨out,h,ok⟩ := Block.bind_ok ok
  simp only [List.foldlM_nil,bind_pure] at h
  obtain ⟨_,lead,ok⟩ := Block.bind_ok ok
  obtain ⟨_,stop,ok⟩ := Block.bind_ok ok
  cases ok
  unfold boardEdges at h
  have perm := (Scheduling.Placement.byDeadline_order
    (fun p : Packet rack s => p.desired.lower.cycles) (a.boards 0)).1
  rw [Device.restore (due b) (ordered enc fits).2 (deadlines b h).2 perm] at h
  obtain ⟨early,late⟩ := edges enc h
  have l := Time.maximum_sound lead b
  have u := Time.maximum_sound stop b
  simp only [List.map_cons,early,late,List.map_nil,List.append_nil] at l u
  exact ⟨l,u⟩

/-- The ordinary reservation emits precisely one step. Its gap ends at the
issue and the next gap starts one cycle later, including the last drain. -/
inductive Inline (b : Binding s) (finish : Int) (drain : FetchGap s) :
    Int → List (FetchGap s × Packet rack s) → List Edit → Prop
  | done {arm} (gap : (drain.delay.eval b).cycles = finish - arm) (ok : arm ≤ finish) :
      Inline b finish drain arm [] []
  | step {arm e es g p steps} (encoded : Tagged p.call b p e)
      (gap : (FetchGap.delay g |>.eval b).cycles = e.offset - arm) (ok : arm ≤ e.offset)
      (tail : Inline b finish drain (e.offset+1) steps es) :
      Inline b finish drain arm ((g,p)::steps) (e::es)

private theorem inline_rows {b : Binding s} {ps : List (Packet rack s)} {es}
    {finish arm drain steps} (enc : Rows (Encoded b) ps es)
    (due : Deadlines b finish drain arm steps ps) :
    Inline b finish drain arm steps es := by
  induction enc generalizing arm steps with
  | nil => cases due with | done h ok => exact .done h ok
  | @cons p e ps es h _ ih =>
    cases due with
    | step gap ok _ tail =>
      have eq : (p.start.eval b).cycles = e.offset := by
        rw [Packet.start_cycle,h.1,h.2.2.1]; simp
      rw [eq] at gap ok
      have rest := ih tail
      rw [h.1] at rest
      exact .step (by rw [h.2.2.2.2.1];exact h) gap ok rest

theorem timeline {a : Island rack s} {entry : BoardId rack → BoardCarry rack s}
    {b : Binding s} (placed : a.Placed entry 0) {es : List Edit}
    (projection : ∀ ws, BoardProjection (r := rack) 0 a.trace (entry 0) ws (a.exit 0) →
      ws.Pairwise (Earlier b) → Rows (Raw b) ws es) :
    Inline b (a.finish.eval b).cycles (streams a 0).2.drain (-(a.origin.eval b).cycles)
      (streams a 0).2.steps.toList es ∧
    preRoll a.trace = .ok a.shift ∧
    ((a.shift.eval b).cycles :: (starts es 0).reverse).max? = some (a.origin.eval b).cycles ∧
    ((a.trace.cursor.eval b).cycles :: (ends es).reverse).max? = some (a.finish.eval b).cycles := by
  obtain ⟨⟨ps,h,res,fits⟩,times⟩ := window placed projection
  refine ⟨?_,times⟩
  let arm := Time.fixed 0 - a.origin
  have neg : (arm.eval b).cycles = -(a.origin.eval b).cycles := by
    rw [show arm = _ from rfl,Time.eval_sub,Time.eval_fixed]
    exact Int.zero_sub _
  rw [← neg] at fits ⊢
  obtain ⟨steps,eq,seq⟩ := direct_deadlines _ a.finish {arm,direct := arm} fits
  unfold streams
  rw [res]
  simp only [List.nil_append] at eq
  rw [eq]
  exact inline_rows h seq

end Mono
end CatSeq.Source
