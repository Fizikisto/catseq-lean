import CatSeq.Analysis.Transport
import Scheduling.Dialect.Call

namespace CatSeq.Source
open RTMQ.IR Template

/-- A selected symbol retains its source operands, including the explicit
destination of a pure computation. No case can contain a provider body.
Ordinary projected results are discarded. Only a register transfer binds
caller-owned result cells. A private spelling alone cannot select code. -/
inductive CallOperands (r : Rig) where
  | wired (site : CallSite r (arguments []) ps ts)
  | compute (owner : BoardId r) (site : CallSite ⟨#[]⟩ (arguments []) ps ts)
  | periods (symbol : Signature r [] []) (count : Nat) (period : Duration)
  | registers (symbol : Signature r ps ts) (inputs : Tuple (EntryOperand r) (inputTypes ps))
      (outputs : Tuple (EntryOperand r) ts)
  | pulse (profile : MasterPulse r)
  | width (profile : MasterPulse r) (domain : Field) (width : Time s)
  | command (service : CommandImport r)

def CallOperands.results : CallOperands r → List Ty
  | .wired (ts := ts) _ | .compute (ts := ts) .. | .registers (ts := ts) .. => ts
  | .periods .. | .pulse .. | .width .. | .command .. => []

def CallOperands.destinations : CallOperands r → List (Cell r)
  | .registers _ _ outputs => EntryOperand.cells outputs
  | _ => []

/-- The entry type retains the actual transport obligations. In particular
a receiver command cannot supply a projected board's PDM requirements.
Source effects include memory and cells. The clobbers list describes
device state lost across the transfer. -/
structure CallPlan (r : Rig) (Entry : Type) where
  private mk ::
  operands : CallOperands r
  use : ExecutionUse r
  entry : Entry
  clobbers : List (WireEndpoint r)
  timing : Scheduling.CallTiming
  reentry : Nat

def MasterPulse.overhead (p : MasterPulse r) := p.completion - p.width

namespace CallPlan
variable {r : Rig} {ε : Type}

/-- The callee result scope is separate from the cells that a caller binds. -/
def resultScope (p : CallPlan r ε) := resultsScope p.operands.results
def ready (p : CallPlan r ε) := p.timing.rearm p.reentry

theorem available (p : CallPlan r ε) (next : Nat) :
    p.ready ≤ next ↔ p.timing.completion + p.reentry ≤ next ∧ p.timing.peripheral ≤ next :=
  p.timing.rearm_iff _ _

/-- The entry is relative to the transfer, excluding any earlier caller
preparation. Rebase the entire reservation for a nonempty preload. -/
def prepared (t : Scheduling.CallTiming) (pre : Nat) : Scheduling.CallTiming :=
  {origin := pre + t.origin, duration := t.duration, completion := pre + t.completion
   peripheral := if t.peripheral = 0 then 0 else pre + t.peripheral}

theorem prepared_rearm (t : Scheduling.CallTiming) (pre reentry : Nat) :
    (prepared t pre).rearm reentry = pre + t.rearm reentry := by
  simp only [prepared,Scheduling.CallTiming.rearm]
  split <;> omega

private def fromSummary (op : CallOperands r) (summary : Summary r) (entry : ε)
    (clobbers : List (WireEndpoint r)) (origin : Int) (cost : Nat) : CallPlan r ε :=
  ⟨op,summary.use,entry,clobbers,
    {origin,duration := summary.duration.cycles.toNat,completion := cost},0⟩

def localFrame {c : Callable r ps ts} {xs : Tuple (EntryOperand r) (inputTypes ps)}
    {ys : Tuple (EntryOperand r) ts}
    (site : (Invocation.register (Γ := arguments []) c xs ys).Checked)
    (entry : ε) (clobbers : List (WireEndpoint r)) (origin : Int) (cost : Nat) : CallPlan r ε :=
  fromSummary (.registers c.toSignature xs ys) site.value entry clobbers origin cost

theorem local_exact {c : Callable r ps ts} {xs : Tuple (EntryOperand r) (inputTypes ps)}
    {ys : Tuple (EntryOperand r) ts}
    (site : (Invocation.register (Γ := arguments []) c xs ys).Checked)
    (entry : ε) (clobbers : List (WireEndpoint r)) (origin : Int) (cost : Nat) :
    let p := localFrame site entry clobbers origin cost
    p.resultScope = resultsScope ts ∧ p.operands.destinations = EntryOperand.cells ys ∧
      p.use = site.value.use ∧ p.clobbers = clobbers ∧
      (p.timing.duration : Int) = site.value.duration.cycles ∧ p.ready = cost := by
  exact ⟨rfl,rfl,rfl,rfl,Int.toNat_of_nonneg site.nonnegative,by
    simp [ready,localFrame,fromSummary,Scheduling.CallTiming.rearm]⟩

theorem local_occupancy {c : Callable r ps ts} {xs : Tuple (EntryOperand r) (inputTypes ps)}
    {ys : Tuple (EntryOperand r) ts}
    (site : (Invocation.register (Γ := arguments []) c xs ys).Checked)
    (entry : ε) (clobbers : List (WireEndpoint r)) (origin : Int) (cost : Nat) :
    (localFrame site entry clobbers origin cost).timing.release = cost := by
  simp [localFrame,fromSummary,Scheduling.CallTiming.release]

/-- Erase the attached provider before issuing any projected family. Each
constructor accepts only the witness for those precise operands. -/
structure Projected (r : Rig) where
  private mk ::
  operands : CallOperands r
  summary : Summary r
  nonnegative : 0 ≤ summary.duration.cycles

def wired {c : Request r ps ts} (h : (Invocation.wired c).Checked) : Projected r :=
  ⟨.wired c.site,h.value,h.nonnegative⟩

def compute {i : BoardId r} {c : Request ⟨#[]⟩ ps ts}
    (h : (Invocation.compute i c).Checked) : Projected r :=
  ⟨.compute i c.site,h.value,h.nonnegative⟩

def periods {c : Callable r [] []} {n : Nat} {dt : Duration}
    (h : (Invocation.periods (Γ := arguments []) c n dt).Checked) : Projected r :=
  ⟨.periods c.toSignature n dt,h.value,h.nonnegative⟩

def imported {p : MasterPulse r}
    (h : (Invocation.imported (Γ := arguments []) p).Checked) : Projected r :=
  ⟨.pulse p,h.value,h.nonnegative⟩

def projected (input : Projected r) (entry : ε)
    (clobbers : List (WireEndpoint r)) (origin : Int) (cost : Nat) : CallPlan r ε :=
  fromSummary input.operands input.summary entry clobbers origin cost

theorem projected_exact (input : Projected r) (entry : ε)
    (clobbers : List (WireEndpoint r)) (origin : Int) (cost : Nat) :
    let p := projected input entry clobbers origin cost
    p.operands = input.operands ∧ p.use = input.summary.use ∧ p.clobbers = clobbers ∧
      (p.timing.duration : Int) = input.summary.duration.cycles ∧ p.ready = cost := by
  exact ⟨rfl,rfl,rfl,Int.toNat_of_nonneg input.nonnegative,by
    simp [ready,projected,fromSummary,Scheduling.CallTiming.rearm]⟩

def pulse (p : MasterPulse r) : CallPlan r (MasterPulse r) :=
  ⟨.pulse p,p.use,p,[.output p.board p.pin.val],
    {origin := p.origin,duration := p.width,completion := p.completion},0⟩

def width (p : MasterPulse r) (domain : Field) (w : Time s) (gap : Nat) (b : Binding s) :
    CallPlan r (MasterPulse r) :=
  let n := (w.eval b).cycles.toNat
  ⟨.width p domain w,p.use,p,(pulse p).clobbers,
    {origin := p.origin,duration := n,completion := n + p.overhead},gap⟩

/-- Phase and wire delay belong to link calibration. `clock` starts at
receiver dispatch. Published commands may also affect non-wire resources
such as DA8 lanes. Keep those effects in the complete source footprint. -/
def remote (service : CommandImport r) (entry : ε) (clock : Scheduling.CallTiming)
    (reentry : Nat) : CallPlan r ε :=
  ⟨.command service,service.use,entry,service.use.wires,clock,reentry⟩

end CallPlan
end CatSeq.Source
