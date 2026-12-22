import RTMQ.Conversion.ProgramToMachine.RTProgramCompiler
import Conversion.CatSeqToRTMQ.Host.Island
import CatSeq.DSL.Builder
import Conversion.CatSeqToRTMQ.Device.Inbox

/-! Compile source epochs with explicit entry facts. Keep the source-facing methods
in their existing namespace so callers can use dot notation. -/
namespace CatSeq.Source
open RTMQ.IR Template RTMQ.Lowering

variable {r : Rig} {s : Schema}

def startGap (offset origin : Time s) (cost : Int) :=
  offset - origin - Time.fixed ⟨cost⟩

theorem startGap_exact (offset origin : Time s)
    (cost : { n : Int // n ≤ (offset - origin).lower.cycles }) (b : Binding s) :
    let gap := (startGap offset origin cost.val).eval b
    0 ≤ gap.cycles ∧ cost.val + gap.cycles + (origin.eval b).cycles = (offset.eval b).cycles := by
  have bound : (offset - origin).lower.cycles ≤ ((offset - origin).eval b).cycles :=
    ((offset - origin).eval_bounds b).1
  have := cost.property
  simp only [startGap,Time.eval_sub,Time.eval_fixed] at bound ⊢
  change _ ≤ (offset.eval b).cycles - (origin.eval b).cycles at bound
  change 0 ≤ (offset.eval b).cycles - (origin.eval b).cycles - cost.val ∧
    cost.val + ((offset.eval b).cycles - (origin.eval b).cycles - cost.val) + _ = _
  omega

/-- Budget from the reference edge to fetch, before the next local origin.
Subtract affine expressions before taking bounds, including shared fields. -/
def EventSource.controlStep (cut : EventSource r) (leader : BoardId r)
    (clock : Barrier.WakeClock) (origin : Time s) :
    Except String (RTProgramCompiler.ControlStep × Option (Time s)) := do
  match ← cut.coherent leader with
  | .trigger cfg start release =>
    let some (d,latency) ← start.resolve s release | return (.waitExtTrigger cfg,none)
    let available := d - origin
    let cost ← Barrier.startCost clock cfg ⟨available.lower.cycles,latency⟩
    return (.waitExtTrigger cfg,some (startGap d origin cost.val))
  | .message tag => return (.waitScpData (BitVec.ofNat 20 tag.val),none)

def Epochs.nextOrigin : Epochs r (Island r s) → Time s
  | .last a | .sync a .. => a.origin

/-- Only a whole, checked chain can reach delivery. Splicing two cold
islands would bypass PDM inheritance and active Servo validation. -/
structure Schedule (r : Rig) (s : Schema) where
  private mk ::
  epochs : Epochs r (Island r s)

/-- Preserve context for errors detected after the local schedule, including
cross-branch resource and board placement errors. -/
private def sources : UserBlock r Γ → List String
  | .located p b => p.context "" :: sources b
  | .stage name b => s!"[{name}] " :: sources b
  | .select _ a b c => sources a ++ sources b ++ sources c
  | .loop _ _ a b | .choice _ _ a b | .seq a b | .par a b => sources a ++ sources b
  | .offset _ _ b | .atTime _ b => sources b
  | _ => []

private def checked {p : UserBlock r {schema := s}} (segment : ControlIR.Timed p)
    (entry : BoardId r → BoardCarry r s) : Except String (Island r s) :=
  match place entry segment with
  | .ok a => .ok a.val
  | .error e => .error (String.join (sources p).eraseDups ++ e)

private theorem checked_ok {p : UserBlock r {schema := s}} {segment : ControlIR.Timed p}
    {entry : BoardId r → BoardCarry r s} {i : Island r s}
    (ok : checked segment entry = .ok i) : p.compile entry = .ok i := by
  unfold Block.compile
  rw [segment.admitted]
  unfold checked at ok
  split at ok
  · rename_i a ha
    cases ok
    simp only [bind, Except.bind, ha, pure, Except.pure]
  · contradiction

private def compileEpochs (master : BoardId r) (entry : BoardId r → BoardCarry r s)
    (p : Program r {schema := s}) : Except String (Epochs r (Island r s)) :=
  ControlIR.runEpochs checked (fun a c => do
    let _ ← c.coherent master
    return a.exit) .last .sync p entry (fun block e => String.join (sources block).eraseDups ++ e)

def Program.compile (master : BoardId r) (_ : r.boards[master].kind = .master)
    (p : Program r {schema := s}) : Except String (Schedule r s) := do
  return ⟨← compileEpochs master (fun _ => {}) p⟩

theorem Program.last_compiled {p : UserBlock r {schema := s}} {a : Schedule r s}
    {master : BoardId r} {h : r.boards[master].kind = .master}
    (ok : Program.compile master h (.last p) = .ok a) :
    ∃ island, a.epochs = .last island ∧ p.compile (fun _ => {}) = .ok island := by
  unfold Program.compile at ok
  obtain ⟨_,he,ok⟩ := Block.bind_ok ok
  cases ok
  rw [compileEpochs,ControlIR.runEpochs] at he
  obtain ⟨_,_,he⟩ := Block.bind_ok he
  obtain ⟨island,h,ok⟩ := Block.bind_ok he
  cases ok
  exact ⟨_,rfl,checked_ok h⟩

/-- The second island inherits the first island's actual exit facts. -/
theorem Program.sync_compiled {p q : UserBlock r {schema := s}} {cut : EventSource r} {a : Schedule r s}
    {master : BoardId r} {h : r.boards[master].kind = .master}
    (ok : Program.compile master h (.sync p cut (.last q)) = .ok a) :
    ∃ head body, a.epochs = .sync head cut (.last body) ∧
      p.compile (fun _ => {}) = .ok head ∧ q.compile head.exit = .ok body := by
  unfold Program.compile at ok
  obtain ⟨_,he,ok⟩ := Block.bind_ok ok
  cases ok
  rw [compileEpochs,ControlIR.runEpochs] at he
  obtain ⟨_,_,he⟩ := Block.bind_ok he
  obtain ⟨head,first,he⟩ := Block.bind_ok he
  obtain ⟨_,step,he⟩ := Block.bind_ok he
  obtain ⟨_,_,eq⟩ := Block.bind_ok step
  cases eq
  obtain ⟨_,last,he⟩ := Block.bind_ok he
  cases he
  rw [ControlIR.runEpochs] at last
  obtain ⟨_,_,last⟩ := Block.bind_ok last
  obtain ⟨body,h,eq⟩ := Block.bind_ok last
  cases eq
  exact ⟨_,_,rfl,checked_ok first,checked_ok h⟩

def Schedule.bind (a : Schedule r s) (b : Binding s) := a.epochs.map (·.bind b)

def positions (start : Nat) : Epochs r (BoundIsland r s) → List (String × LogicalPosition)
  | .last x => stamps x
  | .sync x _ xs => stamps x ++ positions (start + 1) xs
where
  stamps (x : BoundIsland r s) := x.trace.events.filterMap fun (e,t) =>
    match e with
    | .stamp name => some (name, ⟨start,t⟩)
    | _ => none

/-- The same cuts, source order, cursor and event times as point evaluation,
including epochs with no physical output. -/
private theorem epochs_trace (p : Program r {schema := s}) {a : Epochs r (Island r s)}
    {master : BoardId r} {entry : BoardId r → BoardCarry r s}
    (ok : compileEpochs master entry p = .ok a) (b : Binding s) :
    (a.map (·.bind b)).map BoundIsland.trace = p.map (·.reference b 0 0) := by
  unfold compileEpochs at ok
  induction p generalizing a entry with
  | last p =>
    rw [ControlIR.runEpochs] at ok
    obtain ⟨_,_,ok⟩ := Block.bind_ok ok
    obtain ⟨_,h,eq⟩ := Block.bind_ok ok
    cases eq
    exact congrArg Epochs.last (Block.compile_trace (checked_ok h) b)
  | sync p cut rest ih =>
    rw [ControlIR.runEpochs] at ok
    obtain ⟨_,_,ok⟩ := Block.bind_ok ok
    obtain ⟨_,h,ok⟩ := Block.bind_ok ok
    obtain ⟨_,step,ok⟩ := Block.bind_ok ok
    obtain ⟨_,_,eq⟩ := Block.bind_ok step
    cases eq
    obtain ⟨_,tail,eq⟩ := Block.bind_ok ok
    cases eq
    exact congr (congrArg (fun y => Epochs.sync y cut) (Block.compile_trace (checked_ok h) b)) (ih tail)

theorem Program.compile_trace (p : Program r {schema := s}) {a : Schedule r s}
    {master : BoardId r} {h : r.boards[master].kind = .master}
    (ok : p.compile master h = .ok a) (b : Binding s) :
    (a.bind b).map BoundIsland.trace = p.map (·.reference b 0 0) := by
  unfold compile at ok
  cases hs : compileEpochs master (fun _ => {}) p with
  | error => rw [hs] at ok; contradiction
  | ok plan => rw [hs] at ok; cases ok; exact epochs_trace _ hs b

/-- Complete epoch traces measured directly on the unsplit program. -/
theorem Program.compile_timeline (p : UserBlock r {schema := s}) {a : Schedule r s}
    {master : BoardId r} {h : r.boards[master].kind = .master}
    (ok : Program.compile master h p.epochs = .ok a) (b : Binding s) :
    (a.bind b).map BoundIsland.trace = p.timeline b 0 0 :=
  (Program.compile_trace _ ok b).trans (p.epochs_timeline b)

/-- Analyze the entire declared input domain before accepting any values. -/
def Builder.prepare (body : Builder r {schema := s} α) (master : BoardId r)
    (isMaster : r.boards[master].kind = .master) : Except String (α × Schedule r s) := do
  let (result,block) ← body.run
  return (result, ← Program.compile master isMaster block.epochs)

end CatSeq.Source
