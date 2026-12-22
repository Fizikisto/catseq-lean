import CatSeq.Analysis.Plan
import CatSeq.Analysis.StateTransfer
import Conversion.CatSeqToRTMQ.Device.Timed
import Conversion.CatSeqToRTMQ.Device.Operand
import Scheduling.Timeline
import RTMQ.Analysis.Projection
import CatSeq.DSL.Callable
import Conversion.CatSeqToRTMQ.Func.Emit

/-! Project the fixed-duration fragment of a typed callable. Keep the
machine's ordered slot layout distinct from source types. -/
namespace CatSeq.RTDefinition
open RTMQ.IR RTMQ.Lowering

def timedAction (tick : Nat) (a : RtAction r) : TimedOp Int (RtAction r) :=
  TimedOp.project r.boards[a.board] a.channel (tick : Int) .commit a
    a.gpioRead a.pathDelay.cycles.toNat

theorem actionIssue_calibrated (tick : Nat) (a : RtAction r) (h : 0 ≤ a.pathDelay.cycles) :
    (timedAction tick a).issue + a.pathDelay.cycles + r.boards[a.board].trigSkew +
      (if a.gpioRead then 0 else (r.boards[a.board].outputDelay a.channel : Int)) = tick := by
  have eq := TimedOp.calibrated r.boards[a.board] a.channel tick .commit a a.gpioRead a.pathDelay.cycles.toNat
  rw [Int.toNat_of_nonneg h] at eq
  exact eq

def boardEvents (t : RegionRows r) (i : BoardId r) :=
  Scheduling.Placement.byDeadline TimedOp.issue
    ((t.selected.filter (fun e => e.2.board == i)).map fun e => timedAction e.1 e.2)

/-- Surface calls produce commit rows. A positive hardware delay may
make the issue negative, but the target itself is a natural tick. -/
theorem boardEvents_commit {t : RegionRows r} {i : BoardId r} (h : e ∈ boardEvents t i) :
    e.kind = .commit ∧ 0 ≤ e.desired := by
  unfold boardEvents at h
  have perm := (Scheduling.Placement.byDeadline_order TimedOp.issue
    ((t.selected.filter (fun x => x.2.board == i)).map fun x => timedAction x.1 x.2)).1
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp h)
  exact ⟨rfl,Int.natCast_nonneg _⟩

def sourceIssues (i : BoardId r) (t : RegionRows r) :=
  ((boardEvents t i).filterMap fun e =>
    if e.payload.gpioRead then none else some e.issue).eraseDups

def allRegions (p : CallRegions r) :=
  (p.branch.toList.flatMap fun b => [b.head,b.yes,b.no]) ++ [p.toRegionRows]

end CatSeq.RTDefinition

namespace CatSeq.Source
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template

variable {r : Rig} {Γ : Scope}

open WordMaterializer (encodeValue)

private def slot (index : Nat) : Except String (Fin 8) :=
  if h : index < 8 then .ok ⟨index,h⟩ else .error "slot outside argument ABI"

private def transport : WordMaterializer.Plan → Except String RtExpr
  | .argument i => .arg <$> slot i
  | .result _ => throw "unsupported result operand in CALL"
  | .literal w => pure (.word w)
  | .binary op a b => do return .binary op (← transport a) (← transport b)
  | .select f x y => do return .select (← transport f) (← transport x) (← transport y)

private def lowerExpr (b : Binding Γ.schema) {t : Ty} (x : Expr Γ t)
    (sink : WordMaterializer.Sink := .full) : Except String RtExpr := do
  transport (← WordMaterializer.project b .encoded sink x)

private theorem transport_value (args : Nat → Word) (reads : ReadKey → Word)
    {p : WordMaterializer.Plan} {e} (ok : transport p = .ok e) :
    e.eval (some ∘ args) = some (p.value args reads) := by
  induction p generalizing e with
  | result => contradiction
  | literal => cases ok; rfl
  | argument i =>
    by_cases h : i < 8
    · simp [transport,slot,h] at ok
      cases ok; rfl
    · simp [transport,slot,h] at ok; contradiction
  | binary op x y ih ig =>
    rw [transport] at ok
    obtain ⟨_,a,r⟩ := Block.bind_ok ok
    obtain ⟨_,c,r⟩ := Block.bind_ok r
    cases r
    rw [RtExpr.eval,ih a,ig c]
    rfl
  | select f x y ih ig ik =>
    rw [transport] at ok
    obtain ⟨_,a,r⟩ := Block.bind_ok ok
    obtain ⟨_,c,r⟩ := Block.bind_ok r
    obtain ⟨_,d,r⟩ := Block.bind_ok r
    cases r
    exact RtExpr.select_value (ih a) (ig c) (ik d)

theorem lowerExpr_value {b : Binding Γ.schema} {env : Expr.Locals Γ} (args : Nat → Word)
    (abi : ∀ {u} (i : Ref Γ u) w, (Expr.ref i).eval b env = .ok w →
      encodeValue 1 u w = .ok (args i.index.val))
    {x : Expr Γ t} {e v} (ok : lowerExpr b x = .ok e) (ev : x.eval b env = .ok v) :
    ∃ w, encodeValue 1 t v = .ok w ∧ e.eval (some ∘ args) = some w := by
  obtain ⟨p,h,r⟩ := Block.bind_ok ok
  exact ⟨_,WordMaterializer.project_value args (fun _ => 0)
    (fun i w a => by simpa [WordMaterializer.read,WordMaterializer.Plan.value] using abi i w a)
    x h ev,transport_value args _ r⟩


/-- A DAC device observes the low twenty bits of the transported word.
The CALL return path uses the full-word theorem above. -/
theorem lowerExpr_value_dac {b : Binding Γ.schema} {env : Expr.Locals Γ} (args : Nat → Word)
    (abi : ∀ {u} (i : Ref Γ u) w, (Expr.ref i).eval b env = .ok w →
      encodeValue 1 u w = .ok (args i.index.val))
    {x : Expr Γ .index} {e v}
    (ok : lowerExpr b (.encode .dacLow x) .dac = .ok e)
    (ev : (Expr.encode .dacLow x).eval b env = .ok v) :
    ∃ w, e.eval (some ∘ args) = some w ∧ w.truncate 20 = v := by
  obtain ⟨_,h,r⟩ := Block.bind_ok ok
  rw [WordMaterializer.project] at h
  obtain ⟨p,hp,h⟩ := Block.bind_ok h
  cases h
  rw [Expr.eval] at ev
  obtain ⟨_,hv,ev⟩ := Block.bind_ok ev
  obtain ⟨w,hw,eq⟩ := lowerExpr_value args abi (x := x) (e := e)
    (by unfold lowerExpr; rw [hp]; exact r) hv
  cases hw
  exact ⟨_,eq,(Except.ok.inj ev)⟩

abbrev Passes := List (Fin 8 × Nat)

private def lowerOperand (b : Binding Γ.schema) (pass : Nat) {t : Ty}
    (x : Expr Γ t) : StateT Passes (Except String) (RtOperand t) :=
  match t, x with
  | .duration, x => do return ← liftM (x.host b)
  | .word, x => do return ← liftM (x.host b)
  | .bit, x => do
    if x matches .ref _ then return .expr (← liftM (lowerExpr b x))
    return .literal (if ← liftM (x.host b) then 1 else 0)
  | .frequency, x => do
    if let .ref i := x then
      let j ← liftM (slot i.index.val)
      match (← get).lookup j with
      | some prior =>
        if prior != pass then throw "frequency slot used with different pass factors"
      | none => modify ((j,pass) :: ·)
      return .expr (← liftM (lowerExpr b (.ref i)))
    return .literal (← liftM (x.host b))
  -- The DAC write truncates its register to 20 bits. Keep this coercion
  -- local to that sink. A returned DAC value needs its own encoding.
  | .dac, .encode .dacLow _ => do return .expr (← liftM (lowerExpr b x .dac))
  | .amplitude, x | .phase, x | .dac, x => do
    if x matches .ref _ then return .expr (← liftM (lowerExpr b x))
    return .literal (← liftM (x.host b))
  | .ap0, x | .ftw, x | .pof, x | .index, x => do return .expr (← liftM (lowerExpr b x))

private def action (op : RtCommand r) (label : String) (keep := true) : RtAction r :=
  {op.access with command := op, deps := op.dependencies, label, keep}

abbrev CallRows (r : Rig) := Array (Nat × RtAction r)

/-- Only an actual GPIO read on this board at this tick may reuse a row. -/
inductive AtTick (before : CallRows r) (tick : Nat) (i : BoardId r) :
    Bool → Bool → CallRows r → Prop where
  | write {read : Bool} (a : RtAction r) (target : a.board = i) (kind : a.gpioRead = read) :
      AtTick before tick i read a.keep (before.push (tick,a))
  | sample (found : before.any
      (fun (t,a) => tick == t && a.board == i && a.gpioRead && a.keep) = true) :
      AtTick before tick i true true before

theorem AtTick.reuse {xs : CallRows r} {i : BoardId r} {isRead keep : Bool}
    (same : AtTick xs t i isRead keep xs) :
    isRead = true ∧ ∃ j, ∃ _ : j < xs.size, xs[j].1 = t ∧ xs[j].2.board = i ∧ xs[j].2.gpioRead ∧ xs[j].2.keep := by
  -- Keep the input fixed when eliminating the output.
  have aux {a z : CallRows r} (step : AtTick a t i isRead keep z) (h : a = z) :
      isRead = true ∧ ∃ j, ∃ _ : j < a.size, a[j].1 = t ∧ a[j].2.board = i ∧ a[j].2.gpioRead ∧ a[j].2.keep := by
    cases step with
    | write =>
      have bad := congrArg Array.size h
      simp at bad
    | sample found =>
      obtain ⟨j,hj,ok⟩ := Array.any_eq_true.mp found
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      exact ⟨rfl,j,hj,ok.1.1.1.symm,ok.1.1.2,ok.1.2,ok.2⟩
  exact aux same rfl

/-- The condition fixes both the test operand and the board of any read. -/
inductive DecisionRows (b : Binding Γ.schema) (before : CallRows r) (tick : Nat) :
    Condition r Γ → RtExpr → CallRows r → Prop where
  | flag (value : lowerExpr b x = .ok pred) :
      DecisionRows b before tick (.flag x) pred before
  | gpio : AtTick before tick i true true after →
      DecisionRows b before tick (.gpio i) (.gpio i.val tick) after

/-- Check the final rows, regardless of whether an offset, sequence or
fork produced them. A late effect beyond the final cursor is allowed.
The branch and join are the two boundaries a row cannot cross. -/
def decisionBounds (out : CallRegions r) : Bool :=
  match out.branch with
  | none => true
  | some br =>
    let start := br.head.endTick
    let stop := br.yes.endTick
    let inside := fun (row : Nat × RtAction r) => start ≤ row.1 && row.1 ≤ stop
    start ≤ stop && br.no.endTick == stop &&
      br.head.events.all (·.1 ≤ start) &&
      br.yes.events.all inside && br.no.events.all inside &&
      out.events.all (stop ≤ ·.1)

theorem decisionBounds_rows {out : CallRegions r} {br : BranchRegions r}
    (valid : decisionBounds out) (choice : out.branch = some br) :
    let enter := br.head.endTick
    let stop := br.yes.endTick
    enter ≤ stop ∧ br.no.endTick = stop ∧
      (∀ j (h : j < br.head.events.size), br.head.events[j].1 ≤ enter) ∧
      (∀ j (h : j < br.yes.events.size), enter ≤ br.yes.events[j].1 ∧ br.yes.events[j].1 ≤ stop) ∧
      (∀ j (h : j < br.no.events.size), enter ≤ br.no.events[j].1 ∧ br.no.events[j].1 ≤ stop) ∧
      (∀ j (h : j < out.events.size), stop ≤ out.events[j].1) := by
  simpa only [decisionBounds,choice,Bool.and_eq_true,Array.all_eq_true,decide_eq_true_eq,
    beq_iff_eq,and_assoc] using valid

/-- Relate actual emitted rows to the ordered symbolic plan. Region
transitions occur only at a source choice. The continuation starts empty. -/
inductive CallDeadlines (b : Binding Γ.schema) :
    {rows : List (Block.ClockRow r Γ Empty)} → Block.Occurrences rows →
    CallRows r → Option (BranchRegions r) → CallRows r → Option (BranchRegions r) →
    Facts r Γ → Facts r Γ → Prop where
  | empty : CallDeadlines b .empty a p a p f f
  | device {op : Op r (Expr Γ)} {t : Time Γ.schema} (exactTick : (t.eval b).cycles = (tick : Nat))
      (prior : Facts r Γ)
      (step : AtTick a tick op.board op.access.gpioRead (op.transfer prior).2 z) :
      CallDeadlines b (.one (.device op,t)) a p z p prior (op.transfer prior).1
  | stamp : CallDeadlines b (.one (.stamp n,t)) a p a p f f
  | stage : CallDeadlines b x a p z q f g → CallDeadlines b (.stage n x) a p z q f g
  | located : CallDeadlines b x a p z q f g → CallDeadlines b (.located pos x) a p z q f g
  | seq : CallDeadlines b x a p m u f g → CallDeadlines b y m u z q g j →
      CallDeadlines b (.seq x y) a p z q f j
  | fork :
      CallDeadlines b x a p m u f g → CallDeadlines b y m u z q g j → CallDeadlines b (.fork x y) a p z q f j
  | choice {t endTime : Time Γ.schema} {finish : Nat} (entry : (t.eval b).cycles = (start : Nat))
      (exit : (endTime.eval b).cycles = (finish : Nat))
      (tested : DecisionRows b a start test pred head)
      (left : CallDeadlines b x #[] none l none f g)
      (right : CallDeadlines b y #[] none h none f j) :
      CallDeadlines b (.choice test t endTime x y) a none #[]
        (some ⟨⟨head,start⟩,pred,⟨l,finish⟩,⟨h,finish⟩⟩) f (g.common j)

private def withSample (rows : RegionRows r) (i : BoardId r)
    (h : r.boards[i].kind = .master) (tick : Nat) (label : String) :
    {out : CallRows r // AtTick rows.events tick i true true out} :=
  if found : rows.events.any (fun (t,a) => tick == t && a.board == i && a.gpioRead && a.keep) then
    ⟨rows.events,.sample found⟩
  else ⟨rows.events.push (tick, action (.sample i h tick) label),.write (action (.sample i h tick) label) rfl rfl⟩

/-- A fixed service can contain one conditional. The clock has already
paired the arms and chosen the join. Keep the rows before, inside and
after that decision distinct for the target ABI. -/
private structure CallProjection (r : Rig) (Γ : Scope) where
  localFrame : Bool := false
  facts : Facts r Γ := {}
  current : RegionRows r := {}
  branch : Option (BranchRegions r) := none
  claims : RfClaims r := {}
  latest : EndpointMap r Anchor := {}

private def callTick (b : Binding s) (time : Time s) :
    Except String {n : Nat // (time.eval b).cycles = n} := do
  let t := (time.eval b).cycles
  if h : t < 0 then throw "negative CALL offset requires an entry contract"
  else return ⟨t.toNat,(Int.toNat_of_nonneg (Int.le_of_not_gt h)).symm⟩

private theorem rf_no_read (c : RfChan r) (tone : ToneOp V) :
    (Op.rf c tone).access.gpioRead = false := by cases tone <;> rfl

private theorem mapped_target {op : Op r (Expr Γ)} {cmd : RtCommand r} {s u : Passes}
    {b : Binding Γ.schema} {pass : Nat}
    (ok : (op.mapM (W := RtOperand) (lowerOperand b pass)).run s = .ok (cmd,u)) :
    cmd.board = op.board ∧ cmd.access.gpioRead = op.access.gpioRead := by
  cases op <;> simp only [Op.mapM,StateT.run,Functor.map,StateT.map,pure,StateT.pure,
    bind,Except.bind,Except.pure] at ok
  all_goals
    repeat first | contradiction | split at ok
    cases ok
    exact ⟨rfl,by first | rfl | simp only [rf_no_read]⟩

private def lowerCommand (b : Binding Γ.schema) (op : Op r (Expr Γ)) :
    StateT Passes (Except String) {cmd : RtCommand r //
      cmd.board = op.board ∧ cmd.access.gpioRead = op.access.gpioRead} := fun s =>
  let pass := op.access.rf.elim 1 (·.passFactor)
  match h : (op.mapM (W := RtOperand) (lowerOperand b pass)).run s with
  | .error e => .error e
  | .ok (cmd,u) => .ok (⟨cmd,mapped_target h⟩,u)

private def projectRow (b : Binding Γ.schema) (label : String) (s : CallProjection r Γ)
    (event : Event r Γ) (time : Time Γ.schema) : StateT Passes (Except String)
      {out : CallProjection r Γ // out.branch = s.branch ∧
        CallDeadlines b (.one (event,time)) s.current.events s.branch out.current.events out.branch s.facts out.facts} := do
  let ⟨tick,ht⟩ ← liftM (callTick b time)
  match he : event with
  | .device op =>
    let (claims,latest) ← liftM (s.claims.visit s.latest .fixed ⟨tick⟩ op)
    let transferred := op.transfer s.facts
    let ⟨resolved,board,kind⟩ ← liftM (op.resolveEntry s.facts (after := transferred.1) rfl)
    let ⟨cmd,atBoard,reading⟩ ← lowerCommand b resolved
    have target := atBoard.trans board
    have read := reading.trans kind
    match hcmd : cmd with
    | .rf _ (.ramp _ dt) | .rf _ (.rampFtw _ dt) =>
      if dt.cycles < parUpdCycles then throw "ramp shorter than PAR_UPD spacing"
    | .sample i h _ =>
      let sample := withSample s.current i h tick label
      return ⟨{s with facts := transferred.1, claims, latest, current.events := sample.val},rfl,by
        rw [he]
        apply CallDeadlines.device ht s.facts
        have chosen : (op.transfer s.facts).2 = true := by
          cases suppressed : (op.transfer s.facts).2
          case true => rfl
          obtain ⟨c,p,_,eq,_⟩ := Op.omitted suppressed
          rw [eq,rf_no_read] at read
          rw [hcmd] at read
          contradiction
        rw [← target,← read,hcmd,chosen]
        exact sample.property⟩
    | _ => pure ()
    return ⟨{s with facts := transferred.1, claims, latest, current.events := s.current.events.push (tick, action cmd label transferred.2)},
      rfl,by rw [he]; exact .device ht s.facts (.write (action cmd label transferred.2) target read)⟩
  | .widthCall profile domain width gap => do
    nomatch ← Transport.selectWidth .indexed profile domain width gap
  | .memory .. => throw "buffer needs local memory placement"
  | .receive .. | .publish .. => throw "mail requires local entry lowering"
  | .loadDA8 .. | .commitDA8 .. => throw "DA8 requires a Flex entry"
  | .external e _ _ => nomatch e
  | .arm _ | .sync _ => throw "synchronization inside a fixed CALL"
  | .stamp _ => do
    unless s.localFrame do throw "callable metadata requires a caller position"
    return ⟨s,rfl,by rw [he]; exact .stamp⟩
  | .branch .. | .alternate | .join | .selectStart _ | .dynamicBranch _ | .loopStart _
  | .loopEnd | .halt => throw "unexpected control row in fixed CALL"

private def decisionRows (b : Binding Γ.schema) (label : String) (s : CallProjection r Γ) (tick : Nat)
    (test : Condition r Γ) : Except String {out : RtExpr × CallRows r //
      DecisionRows b s.current.events tick test out.1 out.2} :=
  match test with
  | .flag x =>
    match h : lowerExpr b x with
    | .error e => .error e
    | .ok pred => .ok ⟨(pred,_),.flag h⟩
  | .nonzero _ => .error "entry local outside its scope"
  | .gpio i =>
    if h : r.boards[i].kind = .master then
      let sample := withSample s.current i h tick label
      .ok ⟨(.gpio i.val tick,_),.gpio sample.property⟩
    else .error "GPIO input requires Master"

private def projectOrder (b : Binding Γ.schema) (label : String)
    {rows : List (Event r Γ × Time Γ.schema)} (order : Block.Occurrences rows)
    (inside : Bool) (s : CallProjection r Γ) : StateT Passes (Except String)
      {out : CallProjection r Γ // (inside → out.branch = s.branch) ∧
        CallDeadlines b order s.current.events s.branch out.current.events out.branch s.facts out.facts} :=
  match order with
  | .empty => pure ⟨s,fun _ => rfl,.empty⟩
  | .one (e,t) => do
    let ⟨out,same,done⟩ ← projectRow b label s e t
    return ⟨out,fun _ => same,done⟩
  | .stage _ x => do
    let ⟨out,same,done⟩ ← projectOrder b label x inside s
    return ⟨out,same,.stage done⟩
  | .located _ x => do
    let ⟨out,same,done⟩ ← projectOrder b label x inside s
    return ⟨out,same,.located done⟩
  | .seq x y => do
    let ⟨mid,left,hx⟩ ← projectOrder b label x inside s
    let ⟨out,right,hy⟩ ← projectOrder b label y inside mid
    return ⟨out,fun h => (right h).trans (left h),.seq hx hy⟩
  | .fork x y => do
    let ⟨mid,left,hx⟩ ← projectOrder b label x inside s
    let ⟨out,right,hy⟩ ← projectOrder b label y inside {mid with claims := s.claims}
    let claims ← liftM (mid.claims.join out.claims)
    return ⟨{out with claims},fun h => (right h).trans (left h),.fork hx hy⟩
  | .choice test t endTime yes no => do
    if nested : inside then throw "multiple conditional regions in one call"
    else if free : s.branch = none then
      let ⟨tick,ht⟩ ← liftM (callTick b t)
      let ⟨stop,hf⟩ ← liftM (callTick b endTime)
      let ⟨(pred,first),sampled⟩ ← liftM (decisionRows b label s tick test)
      -- Both arms inherit entry chronology. Calibration and protection cover both.
      let ⟨left,hl,dl⟩ ← projectOrder b label yes true {localFrame := s.localFrame,facts := s.facts,claims := s.claims,latest := s.latest}
      let ⟨right,hr,dr⟩ ← projectOrder b label no true {localFrame := s.localFrame,facts := s.facts,claims := s.claims,latest := s.latest}
      unless left.facts.segmentsCovered right.facts && right.facts.segmentsCovered left.facts do
        throw "inconsistent RWG segment at CALL decision"
      let claims ← liftM (left.claims.join right.claims)
      let mut latest := right.latest
      for (key,prior) in left.latest.toList do
        let bound : Anchor := ⟨max prior.b ((latest.lookup key).getD prior).b⟩
        latest := latest.insert key bound
      for (_,a) in left.current.events ++ right.current.events do
        unless pred.available a.board.val do throw "nonuniform private input controls another board"
      return ⟨{localFrame := s.localFrame,facts := left.facts.common right.facts, claims, latest, branch := some ⟨⟨first,tick⟩,pred,{left.current with endTick := stop},
        {right.current with endTick := stop}⟩},fun h => (nested h).elim,by
          rw [free]
          rw [hl rfl] at dl
          rw [hr rfl] at dr
          exact .choice ht hf sampled dl dr⟩
    else throw "multiple conditional regions in one call"

def projectFixed (b : Binding Γ.schema) (label : String) {body : Block r Γ}
    (plan : ControlIR.Timed body) (entry : RfClaims r := {}) (localFrame := false) :
    StateT Passes (Except String) (CallRegions r × RfClaims r) := do
  let ⟨out,_⟩ ← projectOrder b label plan.clock.order false {claims := entry,localFrame}
  unless out.facts.closed do throw "unstopped RWG ramp"
  let regions : CallRegions r :=
    {out.current with branch := out.branch, endTick := (plan.clock.cursor.eval b).cycles.toNat}
  unless decisionBounds regions do throw "deadline crosses CALL decision"
  return (regions,out.claims)

structure Projected (r : Rig) where
  definition : RTDefinition r
  passes : Passes
  claims : RfClaims r

private def checkABI (ps : Parameters) (ts : List Ty) (plan : CallRegions r)
    (outputs : List RtExpr) : Except String (Fin 9) := do
  let participants := (RTDefinition.allRegions plan).flatMap fun t => t.selected.map (·.2.board)
  if !outputs.isEmpty && participants.eraseDups.length > 1 then
    throw "realtime results require one owning board"
  if ts.contains .duration || ps.any (·.2 == .duration) then
    throw "realtime duration requires a timing contract"
  if ts.contains .frequency then throw "return an explicitly encoded FTW"
  if h : ps.length < 9 then return ⟨_,h⟩
  throw "argument list exceeds ABI"

def Callable.project (c : Callable r ps ts) (entry : RfClaims r := {}) : Except String (Projected r) := do
  let body ← c.body
  let b ← Schema.empty.bind []
  let .timed segment ← body.provider c.name none
  let ((plan, claims), passes) ← (projectFixed b c.name segment entry).run []
  -- Distinct source reads at the same edge share the calibrated physical sample.
  let outputs ← (Tuple.fields _ body.outputs).mapM fun ⟨t,x⟩ => do
    match t, x with
    | .word, .result id =>
      let some (_,time) := segment.trace.events.find? (fun (e,_) => match e with
        | .device (.sample i _ key) => i.val == id.owner && key == id.serial
        | _ => false) | throw "missing GPIO definition"
      pure (RtExpr.gpio id.owner (time.eval b).cycles.toNat)
    | _, x => lowerExpr b x
  let arity ← checkABI ps ts plan outputs
  return ⟨⟨c.name,arity,outputs,plan⟩, passes,claims⟩

/-- Covers all rows including coalesced GPIO reads. Matching the fixed
clock recovers the original test and join even when an arm emits no rows. -/
theorem projectFixed_deadlines {b : Binding Γ.schema} {label : String} {body : Block r Γ}
    {plan : ControlIR.Timed body} {out : CallRegions r} {entry wire passes finalPasses}
    {localFrame : Bool} (ok : (projectFixed b label plan entry localFrame).run passes = .ok ((out,wire),finalPasses)) :
    (∃ final, CallDeadlines b plan.clock.order #[] none out.events out.branch {} final) ∧ decisionBounds out := by
  unfold projectFixed at ok
  simp only [StateT.run,Bind.bind,StateT.bind] at ok
  obtain ⟨⟨⟨_,_,steps⟩,_⟩,_,ok⟩ := Block.bind_ok ok
  split at ok <;> try contradiction
  split at ok
  · rename_i valid
    cases ok
    exact ⟨⟨_,steps⟩,valid⟩
  · contradiction

theorem projectFixed_exit {b : Binding Γ.schema} {label : String} {body : Block r Γ}
    {plan : ControlIR.Timed body} {out : CallRegions r} {entry wire passes finalPasses}
    {localFrame : Bool} (ok : (projectFixed b label plan entry localFrame).run passes = .ok ((out,wire),finalPasses)) :
    out.endTick = (body.reference b 0 0).cursor.cycles.toNat := by
  unfold projectFixed at ok
  simp only [StateT.run,Bind.bind,StateT.bind] at ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Block.bind_ok ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  rw [← plan.observations b]
  rfl

/-- The public fixed projector consumes the admitted clock for this body.
The projected exit is the reference cursor expressed as a natural tick. -/
theorem Callable.project_result {c : Callable r ps ts} {out : Projected r} {entry}
    (ok : c.project entry = .ok out) :
    ∃ body b plan, c.body = .ok body ∧ Schema.empty.bind [] = .ok b ∧
      body.fixedPlan c.name = .ok plan ∧
      (projectFixed b c.name plan entry).run [] =
        .ok ((out.definition.regions,out.claims),out.passes) ∧
      plan.trace.eval b = body.region.reference b 0 0 ∧
      (∃ final, CallDeadlines b plan.clock.order #[] none out.definition.regions.events
        out.definition.regions.branch {} final) ∧
      decisionBounds out.definition.regions ∧
      out.definition.regions.endTick = (body.region.reference b 0 0).cursor.cycles.toNat := by
  unfold project at ok
  obtain ⟨body,hBody,ok⟩ := Block.bind_ok ok
  obtain ⟨b,bound,ok⟩ := Block.bind_ok ok
  obtain ⟨⟨plan⟩,admit,ok⟩ := Block.bind_ok ok
  have fixed := Body.provider_clock admit
  obtain ⟨⟨⟨rows,wiring⟩,passes⟩,issued,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  cases ok
  exact ⟨body,b,plan,hBody,bound,fixed,issued,plan.observations b,
    (projectFixed_deadlines issued).1,(projectFixed_deadlines issued).2,projectFixed_exit issued⟩

def encodeArguments (ps : Parameters) (inputs : Tuple Ty.Value (inputTypes ps))
    (passes : Passes) : Except String (List Word) :=
  (Tuple.fields _ inputs).zipIdx.mapM fun (⟨t,x⟩,i) => do
    if h : i < 8 then encodeValue ((passes.lookup ⟨i,h⟩).getD 1) t x
    else throw "argument list exceeds ABI"

def Request.words (c : Request r ps ts) (passes : Passes) : Except String (List Word) := do
  encodeArguments ps (← c.values) passes

/-- With no realtime slots, specializing a shot and then encoding has the
same result as direct evaluation followed by the same ABI conversions. -/
theorem Request.words_specialize (c : Request r ps ts ⟨s,[]⟩) (b : Binding s) (passes : Passes) :
    (c.specialize b).words passes = (do
      let xs ← c.site.values b fun i => Fin.elim0 i
      encodeArguments ps xs passes) := by
  exact congrArg (fun e => e.bind fun xs => encodeArguments ps xs passes)
    (c.site.specialize_values b Schema.empty.lowerBinding fun i => Fin.elim0 i)

/-- A fact retained by the device state join holds on both paths. -/
theorem joinedTone {a b : FunctionOperands} {i : Fin 128} {tone : ToneState SymbolicTone SymbolicTone}
    (h : ((a.join b).frame i).tone = some tone) :
    (a.frame i).tone = some tone ∧ (b.frame i).tone = some tone := by
  simp only [FunctionOperands.frame,FunctionOperands.join,Std.TreeMap.getElem?_filterMap'] at *
  cases ha : a.active[i]? <;> cases hb : b.active[i]? <;> simp [ha,hb] at h ⊢
  exact SbgFrame.join_tone h

theorem joinedInputs (a b : FunctionOperands) (mask : Word) :
    (((a.join b).device.pdmAt mask).isSome → a.device.pdmAt mask = b.device.pdmAt mask) ∧
    ((a.join b).device.servo.isSome → a.device.servo = b.device.servo) := by
  constructor
  · have dist : (a.device.pdm ^^^ b.device.pdm) &&& mask =
        (a.device.pdm &&& mask) ^^^ (b.device.pdm &&& mask) := by
      ext i
      simp
      grind
    simp [Device.State.pdmAt, FunctionOperands.join, Device.State.join,
      BitVec.and_or_distrib_right, dist, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]
    grind
  · simp [FunctionOperands.join, Device.State.join, Servo.common]
    split <;> simp_all

end CatSeq.Source

namespace CatSeq
open Source RTMQ.IR

/-- Neither case accepts an externally constructed replacement map.
A function returns the projection prepared in this exact caller context. -/
inductive RfRequest (r : Rig) : Type → Type where
  | carrier (c : RfChan r) (lanes : List (Fin 128 × StaticTone) := [])
      (declarePort := false) : RfRequest r Unit
  | function (callee : Callable r ps ts) : RfRequest r (Projected r)

def RfRequest.resolve (wiring : Wiring r) (resident : EndpointMap r Unit) :
    RfRequest r α → Except String (RfClaims r × α)
  | .carrier c lanes declared => do
    return (← RfClaims.carrier {wiring,resident} c lanes declared,())
  | .function c => do
    let p ← c.project {wiring,resident}
    return (p.claims,p)

end CatSeq
