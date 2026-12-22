import RTMQ.Analysis.Fragment.Resources

namespace RTMQ.Fragment
open RTMQ.IR RTMQ.Spec RTMQ.Lowering IslandChecker

/-- Block zero is the local entry. Symbol one names the next section.
    The standalone halt is used only for certification. -/
structure BoardObject where
  block : LinkBlock
  resources : Resources
  requires : Option Outputs
  effect : Effect

structure Payload (r : Rig) where
  time : Timing
  board : BoardId r → BoardObject

def Payload.contract (x : Payload r) : StateContract r :=
  ⟨fun i => (x.board i).requires,fun i => (x.board i).effect⟩

variable {r : Rig}

private def extract (m : RigidIsland r ⟨0,0⟩) (cursor : Int) (inputs : RigInput r)
    (scan : PointRun .loopFixed3Word m inputs) : Except String (Payload r) := do
  let time ← Timing.ofIsland m cursor fun i => (scan.planAt i rfl).code.boundary
  time.check
  let mut boards := #[]
  for i in List.finRange r.boards.size do
    let code := (scan.planAt i rfl).code
    let [block,stop] := (code.blocks 0).toList | throw "fragment needs a single linear block"
    unless block.term == .fallthrough 1 && stop.body.isEmpty && stop.term == .haltHold do
      throw "unsupported fragment continuation"
    let k := r.boards[i].kind
    let initial := (inputs i).entry
    let final := (scan.runAt i rfl).2.exit
    let resources ← Resources.summarize (m.sites i) initial final code.boundary block.body
    let before := if resources.touchesOutputs then some (outputs k initial.ext.board) else none
    let effect := if resources.touchesOutputs then Effect.write (outputs k final.ext.board)
      else .preserve
    boards := boards.push (⟨block,resources,before,effect⟩ : BoardObject)
  return ⟨time,← participants r boards⟩

/-- The witness is erased. No source actions, scan enumeration or compiler
    closures need to be retained or rerun when linking the payload. -/
structure Compiled (r : Rig) where
  private mk ::
  name : String
  payload : Payload r
  checked : ∃ (m : RigidIsland r ⟨0,0⟩) (cursor : Int) (inputs : RigInput r)
      (scan : PointRun .loopFixed3Word m inputs), extract m cursor inputs scan = .ok payload

def compileIsland (name : String) (m : RigidIsland r ⟨0,0⟩) (cursor : Int)
    (inputs : RigInput r) : Except String (Compiled r) := do
  if r.boards.isEmpty then throw "fragment requires a participant"
  if !m.grids.isEmpty then throw "fragment CALL grids require a placement contract"
  let some scan := checkPoint .loopFixed3Word m inputs | throw "fragment machine replay failed"
  match h : extract m cursor inputs scan with
  | .error msg => throw msg
  | .ok data => return ⟨name,data,⟨m,cursor,inputs,scan,h⟩⟩

end RTMQ.Fragment
