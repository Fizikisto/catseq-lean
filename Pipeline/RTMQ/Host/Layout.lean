import RTMQ.Conversion.ScheduleToMachine.Master
import Conversion.CatSeqToRTMQ.Device.Inbox
import Pipeline.RTMQ.Host.Link
import Conversion.CatSeqToRTMQ.Host.Schedule
import RTMQ.Conversion.ProgramToMachine.RTProgramCompiler

/-! Partition each island at the edges of timer waits and packets. Fallthrough
has no machine words. Synchronization uses the RTProgram compiler's control code. -/
open CatSeq
namespace Pipeline.RTMQ.Host
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source Conversion.CatSeqToRTMQ.Host

variable {s : Schema} {r : Rig}

def fixed (body : ProgramCFG.Body ⟨0,0⟩) (term : RelocTerm) : Part s :=
  ⟨(body.words 0).map Setup.fixed, term, by
    intro b
    simpa [Function.comp_def, Setup.eval] using body.allowed 0, by
    intro b
    simpa [Function.comp_def, Setup.eval] using body.independent 0⟩

private def linear : Setup s → Bool
  | .fixed i => i.isLinearBody
  | .chi addr _ => addr != ptrAddr
  | .clo addr _ flow => addr != ptrAddr && flow != .hold

private theorem linear_ok (b : Binding s) (xs : List (Setup s)) (h : xs.all linear) :
    bodyAllowed (xs.map (Setup.eval b)) ∧ (xs.map (Setup.eval b)).all Instr.pcIndependent := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [List.all_cons] at h
    obtain ⟨hx, rest⟩ := Bool.and_eq_true_iff.mp h
    have head : (x.eval b).isLinearBody := by
      cases x <;> first | exact hx | exact Bool.and_eq_true_iff.mpr ⟨hx, rfl⟩
    obtain ⟨ok, independent⟩ := ih rest
    rw [List.map_cons, bodyAllowed.eq_2]
    · have pc := (Bool.and_eq_true_iff.mp head).1
      simp [ok, head, independent, pc]
    · intro _ _ addr lo tail _ eq
      rw [eq] at ok
      change (_ && (false && bodyAllowed tail)) = true at ok
      simp at ok

private def packet (p : Packet r s) (next : Nat) : Except String (Part s) := do
  let xs := p.setup
  if h : xs.all linear then
    return ⟨xs, .fallthrough next, fun b => (linear_ok b xs h).1, fun b => (linear_ok b xs h).2⟩
  else throw "nonlinear Host packet"

private def timer (d : Time s) : List (Setup s) :=
  let load := (Operand.affine (s := s) d.ticks).map fun n => BitVec.ofNat 32 (n.toNat - 1)
  [.chi timAddr (load.map (·.extractLsb' 20 12)),
    .clo timAddr (load.map (·.extractLsb' 0 20)) .next, .fixed timerHold]

private theorem timer_eval (d : Time s) (b : Binding s) :
    (timer d).map (Setup.eval b) = timWait (d.eval b).cycles.toNat := rfl

/-- Constant-gap emission already selects linear NOPs or a legal
paired TIM load. The domain bound is established at the admission site. -/
theorem fixedGap_allowed (n : Nat) (hi : n ≤ 2^32) : bodyAllowed (Gap.emit .fixed n) := by
  unfold Gap.emit
  split
  · exact ProgramCFG.timerAllowed n (Gap.legal ‹_›) hi
  · exact linearWait_allowed n

private def gap (d : Time s) (next : Nat) : Except String (Part s) := do
  if bounds : 0 ≤ d.lower.cycles ∧ d.upper.cycles ≤ (Gap.Load.immediate.maxDelay : Int) then
    if d.lower == d.upper then
      let n := d.lower.cycles.toNat
      let words := Gap.emit .fixed n
      have valid : bodyAllowed words := fixedGap_allowed n (by
        have h : d.lower.cycles ≤ d.upper.cycles :=
          let ⟨lo,hi⟩ := d.eval_bounds s.lowerBinding
          Int.le_trans lo hi
        change 0 ≤ d.lower.cycles ∧ d.upper.cycles ≤ 2^32 at bounds
        unfold n
        omega)
      return fixed (ProgramCFG.fixedOfAllowed words valid) (.fallthrough next)
    if lo : (Gap.Load.immediate.minDelay : Int) ≤ d.lower.cycles then
      return ⟨timer d, .fallthrough next, by
        intro b
        rw [timer_eval]
        have h : d.lower.cycles ≤ (d.eval b).cycles ∧ (d.eval b).cycles ≤ d.upper.cycles :=
          d.eval_bounds b
        change 11 ≤ d.lower.cycles at lo
        change 0 ≤ d.lower.cycles ∧ d.upper.cycles ≤ 2^32 at bounds
        exact ProgramCFG.timerAllowed _ (by omega) (by omega), fun _ => rfl⟩
    else throw "variable gap lacks a fixed three-word TIM layout"
  else throw "gap outside TIM range"

private def addStep (ps : Array (Part s)) (step : FetchGap s × Packet r s) :
    Except String (Array (Part s)) := do
  let ps := ps.push (← gap step.1.delay (ps.size + 1))
  return ps.push (← packet step.2 (ps.size + 1))

private def island (ps : Array (Part s)) (a : Island r s) (i : BoardId r) :
    Except String (Array (Part s)) := do
  let stream := (a.stream i).2
  let ps ← stream.steps.foldlM addStep ps
  return ps.push (← gap stream.drain.delay (ps.size + 1))

def control (fab : BroadcastPlan r) (i : BoardId r) (ps : Array (Part s))
    (step : RTProgramCompiler.ControlStep) : Except String (Array (Part s)) := do
  let fragment ← RTProgramCompiler.controlFragment fab i step ps.size
  return fragment.foldl (fun out b => out.push (fixed b.body b.term)) ps

private def epochs (fab : BroadcastPlan r) (i : BoardId r) (ps : Array (Part s)) :
    Epochs r (Island r s) → Except String (Array (Part s))
  | .last a => do control fab i (← island ps a i) .shutdown
  | .sync a cut rest => do
    let (step,pad) ← cut.controlStep fab.master (Barrier.denseClock fab) rest.nextOrigin
    let ps ← island ps a i
    let ps ← control fab i ps step
    match pad with
    | none => epochs fab i ps rest
    | some d => epochs fab i (ps.push (← gap d (ps.size+1))) rest

def layout (schedule : Schedule r s) (i : BoardId r) (fabric : Option (BroadcastPlan r)) :
    Except String (List (Part s)) := do
  if let some fab := fabric then
    let initial ← control fab i #[] .startup
    return (← epochs fab i initial schedule.epochs).toList
  let .last a := schedule.epochs | throw "Host synchronization requires a fabric"
  let ps ← island #[] a i
  return (ps.push ⟨[], .haltHold, fun _ => rfl, fun _ => rfl⟩).toList

open RTMQ.Lowering.Master
open RTMQ.Lowering.Straight (maskValue sourceValue)

private theorem gap_sound {d : Time s} {next : Nat} {p : Part s}
    (ok : gap d next = .ok p) (b : Binding s) :
    Straight b [p] (Gap.emit .fixed (d.eval b).cycles.toNat) ∧
      0 ≤ (d.eval b).cycles ∧ (d.eval b).cycles.toNat ≤ 2^32 := by
  have h : d.lower.cycles ≤ (d.eval b).cycles ∧ (d.eval b).cycles ≤ d.upper.cycles := d.eval_bounds b
  unfold gap at ok
  split at ok <;> try contradiction
  rename_i bounds
  change 0 ≤ d.lower.cycles ∧ d.upper.cycles ≤ 2^32 at bounds
  split at ok
  · rename_i eq
    have same : d.lower.cycles = d.upper.cycles := congrArg Duration.cycles (eq_of_beq eq)
    have val : (d.eval b).cycles = d.lower.cycles := by omega
    rw [val]
    cases ok
    refine ⟨?_,by omega,by omega⟩
    have clean (n : Nat) (v : bodyAllowed (Gap.emit .fixed n)) :
        Straight b [fixed (ProgramCFG.fixedOfAllowed _ v) (.fallthrough next)] (Gap.emit .fixed n) := by
      simpa [fixed,ProgramCFG.fixedOfAllowed,Function.comp_def,Setup.eval] using
        Straight.fall b (fixed (ProgramCFG.fixedOfAllowed _ v) (.fallthrough next)) (n := next) rfl
    exact clean _ _
  · split at ok <;> try contradiction
    rename_i lo
    change 11 ≤ d.lower.cycles at lo
    cases ok
    refine ⟨?_,by omega,by omega⟩
    have use : Gap.useTimer .fixed (d.eval b).cycles.toNat := by
      simp only [Gap.useTimer,Bool.and_true,decide_eq_true_eq]
      change 10 < _
      omega
    rw [Gap.emit,ite_eq_left use,← timer_eval]
    exact Straight.fall b _ (n := next) rfl

def Immediate (b : Binding s) (p : Packet r s) (m v : Word) : Prop :=
  ∃ a src, p.setup.map (Setup.eval b) = [Instr.amk ttlAddr a src .next] ∧ m ≠ 0 ∧
    (∀ st : State, maskValue st a = some m) ∧ ∀ st : State, sourceValue st src = some v

theorem Immediate.lowered {p : Packet r s} {m v : Word} (b : Binding s)
    (ne : m ≠ 0) (mask : m ≠ -1) (src : v ≠ -1)
    (plain : (MasterOp.lower (.ttlWrite m v) 19).prepare = [])
    (setup : p.setup = [.fixed (MasterOp.lower (.ttlWrite m v) 19).issue]) :
    Immediate b p m v := by
  obtain ⟨x,pos,rhs,issue,mv,sv⟩ := MasterOp.immediate mask src plain
  refine ⟨.xp x pos,rhs,by rw [setup,issue]; rfl,ne,fun _ => ?_,fun _ => ?_⟩
  · exact congrArg some mv
  · rcases sv with ⟨_,_,rfl,val⟩|⟨_,rfl,val⟩ <;> exact congrArg some val

private theorem packet_sound {p : Packet r s} {next : Nat} {part : Part s}
    (ok : packet p next = .ok part) (b : Binding s) :
    Straight b [part] (p.setup.map (Setup.eval b)) ∧ (p.setup.map (Setup.eval b)).all Instr.pcIndependent := by
  unfold packet at ok
  simp only at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨Straight.fall b _ (n := next) rfl,(linear_ok b _ ‹_›).2⟩

/-- A relation on the production fetch stream. Each row accounts for the
gap before one immediate commit. The empty suffix includes the drain. -/
inductive Commits (b : Binding s) (drain : FetchGap s) :
    List (FetchGap s × Packet r s) → View → View → Prop where
  | done (x) : Commits b drain [] x (x.delay (drain.delay.eval b).cycles.toNat)
  | step {g : FetchGap s} {p : Packet r s} {m v rest x y} (imm : Immediate b p m v)
      (tail : Commits b drain rest ((x.delay (g.delay.eval b).cycles.toNat).edit m v) y) :
      Commits b drain ((g,p)::rest) x y

/-- Exact linked instructions for the production fetch stream. Every gap
has a bound for this arbitrary binding, including the final drain. -/
inductive Stream (b : Binding s) (drain : FetchGap s) :
    List (FetchGap s × Packet r s) → List Instr → Prop where
  | done (lo : 0 ≤ (drain.delay.eval b).cycles) (hi : (drain.delay.eval b).cycles.toNat ≤ 2^32) :
      Stream b drain [] (Gap.emit .fixed (drain.delay.eval b).cycles.toNat)
  | step {g : FetchGap s} {p : Packet r s} {rest xs}
      (lo : 0 ≤ (g.delay.eval b).cycles) (hi : (g.delay.eval b).cycles.toNat ≤ 2^32)
      (indep : (p.setup.map (Setup.eval b)).all Instr.pcIndependent)
      (tail : Stream b drain rest xs) :
      Stream b drain ((g,p)::rest)
        ((Gap.emit .fixed (g.delay.eval b).cycles.toNat ++ p.setup.map (Setup.eval b)) ++ xs)

theorem Stream.independent {b : Binding s} {drain : FetchGap s} {xs}
    {rows : List (FetchGap s × Packet r s)} (code : Stream b drain rows xs) :
    xs.all Instr.pcIndependent := by
  induction code with
  | done _ hi => exact body_independent (fixedGap_allowed _ hi)
  | step _ hi indep _ ih =>
    simp only [List.all_append,body_independent (fixedGap_allowed _ hi),indep,ih,Bool.and_true]

private theorem Stream.master {b : Binding s} {drain : FetchGap s} {x y xs}
    {rows : List (FetchGap s × Packet r s)} (code : Stream b drain rows xs)
    (commits : Commits b drain rows x y) : Executes xs x y := by
  induction code generalizing x with
  | done lo hi => cases commits; exact Executes.delay _ _ hi
  | step lo hi _ _ ih =>
    cases commits with
    | step imm tail =>
      obtain ⟨a,src,eq,ne,mask,value⟩ := imm
      rw [eq]
      exact ((Executes.delay x _ hi).thenDo
        (Executes.immediate _ a src _ _ ne mask value)).thenDo (ih tail)

private theorem steps_sound {drain : FetchGap s} {rows : List (FetchGap s × Packet r s)}
    {ps qs : Array (Part s)} {last : Part s} (b : Binding s)
    (laid : rows.foldlM addStep ps = .ok qs)
    (endGap : gap drain.delay (qs.size + 1) = .ok last) :
    ∃ parts xs, (qs.push last).toList = ps.toList ++ parts ∧ Straight b parts xs ∧
      Stream b drain rows xs := by
  induction rows generalizing ps with
  | nil =>
    cases laid
    obtain ⟨code,lo,hi⟩ := gap_sound endGap b
    exact ⟨_,_,Array.toList_push,code,.done lo hi⟩
  | cons row rest ih =>
    obtain ⟨g,p⟩ := row
    rw [List.foldlM_cons] at laid
    obtain ⟨next,h,ht⟩ := Block.bind_ok laid
    unfold addStep at h
    obtain ⟨before,hg,h⟩ := Block.bind_ok h
    obtain ⟨part,hp,h⟩ := Block.bind_ok h
    cases h
    obtain ⟨parts,xs,eq,body,run⟩ := ih ht
    obtain ⟨hg',lo,hi⟩ := gap_sound hg b
    obtain ⟨hp',indep⟩ := packet_sound hp b
    refine ⟨_,_,?_,(hg'.append hp').append body,.step lo hi indep run⟩
    rw [eq]
    simp

def IslandStream (a : Island r s) (i : BoardId r) (b : Binding s) (xs : List Instr) :=
  Stream b (a.stream i).2.drain (a.stream i).2.steps.toList xs

private theorem island_sound {a : Island r s} {i : BoardId r} (b : Binding s)
    {ps qs : Array (Part s)} (laid : island ps a i = .ok qs) :
    ∃ parts xs, qs.toList = ps.toList ++ parts ∧ Straight b parts xs ∧ IslandStream a i b xs := by
  unfold island at laid
  obtain ⟨mid,hm,laid⟩ := Block.bind_ok laid
  obtain ⟨last,hl,laid⟩ := Block.bind_ok laid
  cases laid
  exact steps_sound b (by rw [Array.foldlM_toList]; exact hm) hl

private theorem startup_code {fab : BroadcastPlan r} {i : BoardId r} {ps}
    (ok : control fab i #[] .startup = .ok ps) (b : Binding s) :
    Straight b ps.toList startup := by
  unfold control RTProgramCompiler.controlFragment at ok
  by_cases hi : fab.destination.toNat < 65536
  · simp only [hi,↓reduceIte] at ok
    let p := fixed (s := s) (ProgramCFG.fixedOfAllowed startup (by decide +kernel)) (.fallthrough 1)
    with_unfolding_all change Except.ok #[p] = .ok ps at ok
    cases ok
    change Straight b [p] startup
    exact Straight.fall b p (n := 1) rfl
  · simp only [hi,↓reduceIte] at ok
    contradiction

private theorem shutdown_code {fab : BroadcastPlan r} {ps qs}
    (solo : Barrier.receivers fab = []) (ok : control fab fab.master ps .shutdown = .ok qs)
    (b : Binding s) :
    ∃ parts, qs.toList = ps.toList ++ parts ∧ Straight b parts shutdown := by
  unfold control at ok
  by_cases hi : fab.destination.toNat < 65536
  · rw [RTProgramCompiler.terminalSolo _ _ hi solo] at ok
    let a := fixed (s := s) (ProgramCFG.linear 0) (.fallthrough (ps.size+1))
    let c := fixed (s := s) (ProgramCFG.linear 0) (.fallthrough (ps.size+2))
    let d := fixed (s := s) (ProgramCFG.fixedOfAllowed [lowRsm 0] (by decide)) .haltHold
    with_unfolding_all change Except.ok (((ps.push a).push c).push d) = .ok qs at ok
    cases ok
    refine ⟨[a,c,d],by simp,?_⟩
    exact ((Straight.fall b a (n := ps.size+1) rfl).append
      (Straight.fall b c (n := ps.size+2) rfl)).append (Straight.halt b d rfl)
  · simp only [RTProgramCompiler.controlFragment,hi,↓reduceIte] at ok
    contradiction

def IslandCommits (a : Island r s) (i : BoardId r) (b : Binding s) (x y : View) :=
  Commits b (a.stream i).2.drain (a.stream i).2.steps.toList x y

theorem layout_master {fab : BroadcastPlan r} {ps : List (Part s)}
    {schedule : Schedule r s} {a : Island r s} {b : Binding s} {x y}
    (solo : Barrier.receivers fab = []) (single : schedule.epochs = .last a)
    (h : IslandCommits a fab.master b x y)
    (ok : layout schedule fab.master (some fab) = .ok ps) :
    ∃ xs, Straight b ps (startup ++ xs ++ shutdown) ∧ Executes xs x y := by
  unfold layout at ok
  simp only [single,epochs] at ok
  obtain ⟨first,hf,ok⟩ := Block.bind_ok ok
  obtain ⟨last,hl,ok⟩ := Block.bind_ok ok
  obtain ⟨mid,hm,hl⟩ := Block.bind_ok hl
  cases ok
  obtain ⟨body,xs,eq,code,run⟩ := island_sound b hm
  obtain ⟨parts,tail,stop⟩ := shutdown_code solo hl b
  rw [tail,eq]
  exact ⟨_,((startup_code hf b).append code).append stop,Stream.master run h⟩

/-- Cut the linked instruction stream at a coordinator mailbox barrier.
The two control fragments are the ones from the production compiler. -/
theorem layout_message {fab : BroadcastPlan r} {ps : List (Part s)}
    {schedule : Schedule r s} {head body : Island r s} {i : BoardId r} (b : Binding s)
    {tag : RTMQ.Storage.FrameTag} {cut : EventSource r}
    (mail : cut.coherent fab.master = .ok (.message tag))
    (shape : schedule.epochs = .sync head cut (.last body))
    (ok : layout schedule i (some fab) = .ok ps) :
    ∃ before armed after done initial first second xs ys,
      control fab i before (.waitScpData (BitVec.ofNat 20 tag.val)) = .ok armed ∧
      control fab i after .shutdown = .ok done ∧ ps = done.toList ∧
      before.toList = initial ++ first ∧ Straight b initial startup ∧
      Straight b first xs ∧ IslandStream head i b xs ∧
      after.toList = armed.toList ++ second ∧ Straight b second ys ∧ IslandStream body i b ys := by
  unfold layout at ok
  simp only [shape,epochs,EventSource.controlStep,mail] at ok
  obtain ⟨pre,hp,ok⟩ := Block.bind_ok ok
  obtain ⟨last,hl,ok⟩ := Block.bind_ok ok
  cases ok
  obtain ⟨_,hm,hl⟩ := Block.bind_ok hl
  cases hm
  obtain ⟨_,hi,hl⟩ := Block.bind_ok hl
  obtain ⟨_,hc,hl⟩ := Block.bind_ok hl
  obtain ⟨_,hb,hl⟩ := Block.bind_ok hl
  obtain ⟨_,_,eq,first,xs⟩ := island_sound b hi
  obtain ⟨_,_,eq',second,ys⟩ := island_sound b hb
  exact ⟨_,_,_,_,_,_,_,_,_,hc,hl,rfl,eq,startup_code hp b,first,xs,eq',second,ys⟩

open Mono

/-- A straight-line edit uses an absolute origin and changes the masked
pins only. The drain ends at the final reserved fetch clock. -/
def draw (origin : Nat) (finish : Int) (x : View) : List Mono.Edit → View
  | [] => {x with clock := (origin + finish).toNat}
  | e :: es => draw origin finish
      ({x with clock := (origin + e.offset).toNat}.edit e.mask e.value) es

theorem inline_commits {b : Binding s} {finish : Int} {drain : FetchGap s}
    {arm : Int} {steps es} (inlineRows : Inline b finish drain arm steps es)
    (origin : Nat) (x : View) (start : (x.clock : Int) = origin + arm) :
    Commits b drain steps x (draw origin finish x es) := by
  induction inlineRows generalizing x with
  | done gap ok =>
    have eq : draw origin finish x [] = x.delay (drain.delay.eval b).cycles.toNat := by
      simp only [draw,View.delay,gap]
      congr 1
      omega
    rw [eq]
    exact .done x
  | @step arm e es g p steps enc gap ok _ ih =>
    obtain ⟨ne,mask,src,plain⟩ := enc.2.2.2.2.2.1
    refine .step (Immediate.lowered b ne mask src plain enc.setup) ?_
    have eq : x.delay (g.delay.eval b).cycles.toNat =
        {x with clock := (origin + e.offset).toNat} := by
      simp only [View.delay,gap]
      congr 1
      omega
    rw [eq,draw]
    apply ih
    simp only [View.edit]
    omega

theorem master_commits {b : Binding s} {a : Island rack s}
    {entry : BoardId rack → BoardCarry rack s}
    (placed : a.Placed entry 0) {es : List Mono.Edit}
    (projection : ∀ ws, BoardProjection (r := rack) 0 a.trace (entry 0) ws (a.exit 0) →
      ws.Pairwise (Earlier b) → Rows (Raw b) ws es) (x : View) (origin : Nat)
    (start : (origin : Int) = x.clock + (a.origin.eval b).cycles) :
    IslandCommits a 0 b x (draw origin (a.finish.eval b).cycles x es) :=
  inline_commits (timeline placed projection).1 origin x (by omega)

end Pipeline.RTMQ.Host

namespace Pipeline.RTMQ.Host.Coherent
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source IslandScheduler

variable {s : Schema} {r : Rig}

abbrev Row := CalendarEntry Work
abbrev Item (s : Schema) := Row × Time s

def begins (b : Binding s) (x : Item s) : Int :=
  (x.2.eval b).cycles + x.1.start.b

/-- Each physical row, including separated setup, appears in the inline
body with the gap chosen by the Host. Internal joins have a zero gap. -/
inductive RowStream (b : Binding s) (emit : Row → List Instr) (finish : Int) :
    Int → List (Item s) → List Instr → Prop where
  | done {arm : Int} {d : Nat} (delay : arm + d = finish) (hi : d ≤ 2^32) :
      RowStream b emit finish arm [] (Gap.emit .fixed d)
  | cons {arm : Int} {d : Nat} {x : Item s} {rest xs}
      (delay : arm + d = begins b x) (hi : d ≤ 2^32)
      (width : (emit x.1).length = x.1.length)
      (tail : RowStream b emit finish (begins b x + x.1.length) rest xs) :
      RowStream b emit finish arm (x :: rest) (Gap.emit .fixed d ++ emit x.1 ++ xs)

theorem group_rows {cs} {commits : Std.TreeMap Nat (Packet r s)}
    {b : Binding s} {emit : Row → List Instr} {finish : Int}
    {rows : List Row} {q : Packet r s} {offset : Time s} {due key}
    (g : PacketGroup commits cs offset due key rows q)
    (width : ∀ x ∈ rows, (emit x).length = x.length)
    {arm : Int} {d : Nat} {rest xs}
    (delay : arm + d = (offset.eval b).cycles + key) (hi : d ≤ 2^32)
    (tail : RowStream b emit finish
      ((offset.eval b).cycles + key + (rows.flatMap emit).length) rest xs) :
    RowStream b emit finish arm (rows.map (·,offset) ++ rest)
      (Gap.emit .fixed d ++ rows.flatMap emit ++ xs) := by
  induction g generalizing arm d with
  | @last row p q =>
    have len := width row (by simp)
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,len] at tail ⊢
    exact .cons delay hi len tail
  | @prepend row q next rows work _ _ _ _ _ _ _ ih =>
    have len := width row (by simp)
    simp only [List.flatMap_cons,List.length_append,len] at tail
    have inner := ih (fun x hx => width x (List.mem_cons_of_mem _ hx))
      (arm := (offset.eval b).cycles + row.start.b + row.length) (d := 0)
      (by omega) (by decide) (by simpa only [Int.natCast_add,Int.add_assoc] using tail)
    rw [List.flatMap_cons,List.map_cons,List.cons_append,← List.append_assoc _ (emit row),List.append_assoc]
    exact RowStream.cons (x := (row,offset)) (xs := rows.flatMap emit ++ xs) delay hi len inner

theorem ordered_rows {cs} {commits : Std.TreeMap Nat (Packet r s)}
    {b : Binding s} {emit : Row → List Instr} {arm finish : Int}
    {drain : FetchGap s} {steps ps xs items tag}
    (code : Stream b drain steps xs)
    (times : Deadlines b finish drain arm steps ps)
    (groups : PacketGroups commits cs items ps tag)
    (anchors : ∀ x ∈ items, AtDeadline commits x.1 x.2)
    (images : ∀ x ∈ items, RowImage cs b x.1 (emit x.1)) :
    RowStream b emit finish arm items xs := by
  induction code generalizing arm ps items tag with
  | done lo hi =>
    cases times with
    | done gap ok =>
      cases groups
      exact .done (by omega) hi
  | @step g p rest xs lo hi _ tail ih =>
    cases times with
    | step gap ok _ later =>
      cases groups with
      | @cons off due key rows ys _ _ _ part _ after =>
        have mem (x) (hx : x ∈ rows) :
            (x,off) ∈ rows.map (·,off) ++ ys :=
          List.mem_append_left _ (List.mem_map_of_mem hx)
        have start := part.start b (fun x hx => anchors _ (mem x hx))
        obtain ⟨bound,width⟩ := part.bound b emit (fun x hx => images _ (mem x hx))
        rw [Packet.bound_words] at bound
        rw [bound]
        apply group_rows part width (by omega) hi
        have size := p.bound_width b
        rw [bound] at size
        have clock := p.start_cycle b
        rw [show (off.eval b).cycles + key + ((rows.flatMap emit).length : Int) =
          (p.issue.eval b).cycles + 1 by omega]
        exact ih later after (fun x hx => anchors x (List.mem_append_right _ hx))
          (fun x hx => images x (List.mem_append_right _ hx))

end Pipeline.RTMQ.Host.Coherent
