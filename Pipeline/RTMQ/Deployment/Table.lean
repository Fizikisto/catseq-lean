import Pipeline.RTMQ.Deployment.Resolve
import CatSeq.DSL.TaskTable
import Conversion.CatSeqToRTMQ.Indexed.Point

namespace CatSeq.DeploymentPlan
open RTMQ.IR Source

abbrev FunctionBody (r : Rig) := Block r (arguments [])
abbrev TaskBody (r : Rig) := Block r (arguments []) (UserOp r)
structure Remote (r : Rig) where
  row : Nat
  target : Nat
  link : CommandLink r
  callee : CommandImport r

structure Resolved (p : DeploymentPlan r) where
  private mk ::
  body : TaskBody r
  segment : ControlIR.Timed body
  remote : List (Remote r)

abbrev Tasks (p : DeploymentPlan r) := Array (String × Resolved p)

variable {r : Rig}

/-- Only closed implementations reach this table. Slot identity includes
    captured constants, buffer identities, timing and all control arms. -/
structure FunctionTable (r : Rig) where
  private mk ::
  link : CommandLink r
  bodies : List (FunctionBody r)
  unique : bodies.Nodup
  fits : bodies.length ≤ 16

namespace FunctionTable

def function (b : FunctionBody r) : Callable r [] [] := ⟨⟨"receiver"⟩,.ok ⟨b,()⟩⟩

def code (t : FunctionTable r) (b : FunctionBody r) (h : b ∈ t.bodies) : Fin 16 :=
  ⟨t.bodies.idxOf b,Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem h) t.fits⟩

theorem lookup (t : FunctionTable r) (b : FunctionBody r) (h : b ∈ t.bodies) :
    t.bodies[(t.code b h).val]? = some b :=
  List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h) |>.trans
    (congrArg some (List.getElem_idxOf _))

theorem unique_slot (t : FunctionTable r) {i j : Nat}
    (hi : i < t.bodies.length) (hj : j < t.bodies.length)
    (same : t.bodies[i] = t.bodies[j]) : i = j :=
  t.unique.eq_of_getElem_eq hi hj same

def publish (link : CommandLink r) (bodies : List (FunctionBody r)) :
    Except String (FunctionTable r) := do
  if h : bodies.Nodup ∧ bodies.length ≤ 16 ∧ bodies ≠ [] then
    return ⟨link,bodies,h.1,h.2.1⟩
  throw "empty, ambiguous or oversized export table"

end FunctionTable

/-- Classify each lexical invocation once, independent of temporal order.
Index rows in the original trace so that forks preserve their shadow scope. -/
def resolveTimed (p : DeploymentPlan r) {body : TaskBody r} (segment : ControlIR.Timed body) :
    Except String (Resolved p) := do
  body.checkIndices []
  let trace := segment.trace
  let mut remote := []
  for ((ev,t),row) in trace.events.zipIdx do
    if let .widthCall profile domain width gap := ev then
      nomatch ← Transport.selectWidth .deployment profile domain width gap
    if let .external (.invoke q contract) dt use := ev then
      let summary := contract.value
      unless summary.use == use do throw "CALL effect mismatch"
      unless dt == summary.duration do throw "CALL duration mismatch"
      let gate ← Transport.selectFixed .deployment q contract
      if let .receiver link ← p.classify gate then
        let .published c := gate | throw "remote CALL requires a published Controller command"
        unless t.lower.cycles ≥ 0 do throw "negative remote CALL start"
        remote := ⟨row,t.lower.cycles.toNat,link,c⟩ :: remote
    for effect in ev.effects do
      if let .wire w := effect.resource then
        if p.links.any (fun link => link.endpoints.contains w) then throw "occupied command pin"
  return ⟨body,segment,remote.reverse⟩

def resolveEpoch (p : DeploymentPlan r) (body : TaskBody r) : Except String (Resolved p) := do
  p.resolveTimed (← ControlIR.timed body)

/-- Retain the source value alongside the resolution of that very run. -/
def elaborateWithResults {α : Type} (p : DeploymentPlan r) (table : TaskTable r α) :
    Except String (Array (α × String × Resolved p)) := do
  table.prepare fun name body => do
    return (name,← (p.resolveEpoch body).mapError (fun e => s!"[{name}] {e}"))

def elaborate (p : DeploymentPlan r) (table : TaskTable r) : Except String (Tasks p) := do
  return (← p.elaborateWithResults table).map Prod.snd

end CatSeq.DeploymentPlan
