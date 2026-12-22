import Conversion.CatSeqToRTMQ.Control.FlexCall
import Conversion.CatSeqToRTMQ.Device.Call

namespace CatSeq.Entry.LocalCall
open Source RTMQ RTMQ.Spec RTMQ.IR RTMQ.Assembly RTMQ.Lowering

def regs (resolve : Cell r → Code Reg) {ts : List Ty} (xs : Tuple (EntryOperand r) ts) :=
  (EntryOperand.cells xs).mapM resolve

private def same (a b : LocalGroup) : Bool :=
  a.name == b.name && a.peak == b.peak && a.blocks.size == b.blocks.size &&
    (a.blocks.zip b.blocks).all fun (x,y) => x.term == y.term && x.body == y.body

def transfer (inputs : Nat) := inputs + termCycles (.call 0 0) true

def completion (inputs cost outputs : Nat) := transfer inputs + cost + outputs + 1

structure RegisterFrame where
  inputs : List Reg
  outputs : List Reg
  counterSetup : Nat
  uniform : Bool

structure Service (r : Rig) where
  private mk ::
  group : LocalGroup
  cost : Nat
  abi : CallPlan r RegisterFrame
  occupancy : abi.timing.release =
    completion abi.entry.inputs.length cost abi.entry.outputs.length

def Service.bind {c : Callable r ps ts} {xs : Tuple (EntryOperand r) (inputTypes ps)}
    {ys : Tuple (EntryOperand r) ts}
    (site : (Invocation.register (Γ := arguments []) c xs ys).Checked)
    (group : LocalGroup) (frame : RegisterFrame) (cost lead : Nat)
    (clobbers : List (WireEndpoint r)) : Service r :=
  let origin := transfer frame.inputs.length + returnEntryCycles frame.inputs.length + lead
  let full := completion frame.inputs.length cost frame.outputs.length
  ⟨group,cost,CallPlan.localFrame site frame clobbers origin full,
    CallPlan.local_occupancy site frame clobbers origin full⟩

/-- The body cost includes nested execution. Caller moves and the
    transfer into the group are paid once per invocation. -/
def issueGroup (g : LocalGroup) (cost : Nat) (xs ys : List Reg) : Code Nat := do
  let groups := (← get).localGroups
  let id := (groups.findIdx? (same g)).getD groups.size
  if id == groups.size then modify fun s => {s with localGroups := groups.push g}
  registerCall (.group id) xs ys
  return completion xs.length cost ys.length

def Service.emit (s : Service r) : Code Unit :=
  discard (issueGroup s.group s.cost s.abi.entry.inputs s.abi.entry.outputs)

/-- The burst library is a wrapper and a launch block with a single
    continuation. Each linked block runs once, including the launch. -/
def issueLoads (kind : BoardKind) (lanes : Array (Fin 16)) (xs : Array Reg) : Code Nat := do
  let g ← liftM (FlexCall.group kind lanes)
  let cost := g.blocks.foldl (fun n b => n + b.elapsed true) 0
  issueGroup g cost xs.toList []

end CatSeq.Entry.LocalCall
