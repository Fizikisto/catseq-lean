import CatSeq.DSL.TaskTable
import Conversion.CatSeqToRTMQ.Indexed.Transition
import RTMQ.Linking.Relocation
import RTMQ.Controller.Dispatch
import RTMQ.Assembly.Arithmetic

namespace CatSeq
open RTMQ RTMQ.Spec RTMQ.IR RTMQ.Lowering

namespace CheckedTransition

/-- Embed the checked island CFG. Save the enclosing CALL link in a reserved
    GPR across nested calls. The island has its own disjoint TCS window. -/
def invoke {fab : SyncFabric r} {inv target : IdleInvariant r} (s : CheckedTransition fab inv target) (i : BoardId r) : Assembly.Code Unit := do
  if h : fab.participates i then
    let plan := s.replay.planAt i h
    let stk := (s.inputs i).entry.stk.toNat
    unless RegisterWindow.taskFloor ≤ stk do throw "slot window overlaps Controller variables"
    let blocks := plan.code.blocks 0
    let site ← Assembly.here
    Assembly.finish (.call (site+2) (site+1))
    let base := site+3
    Assembly.finish (.jumpAbs (base+blocks.size))
    Assembly.emit ([.csr RegisterWindow.savedLink lnkAddr] ++ writeWord stkAddr (BitVec.ofNat 32 stk) ++
      List.replicate stkReadGap (.nop .next))
    Assembly.finish (.fallthrough base)
    for (b, n) in blocks.toList.zipIdx do
      Assembly.emit b.body
      if n == plan.code.segments.length then
        Assembly.emit (writeWord stkAddr 0 ++ List.replicate stkReadGap (.nop .next))
        Assembly.finish (.retReg RegisterWindow.savedLink)
      else Assembly.finish (b.term.relocate base)
  else throw "inactive task board"

end CheckedTransition

namespace Experiment

/-- Registration only validates closed transitions. The selector belongs
to the replaceable Experiment. -/
abbrev Choices {r : Rig} (fab : SyncFabric r) (idle : IdleInvariant r) :=
  Array (CheckedTransition fab idle idle)

def requireMaster (fabric : SyncFabric r) : Except String Unit := do
  unless decide (r.boards[fabric.leader].kind = .master) do throw "Controller requires a Master"

end Experiment

/-- Keep the host result beside its checked transition. Only the region
returned by that same run reaches the compiler. A failed row aborts the table. -/
def TaskTable.registerWithResults (table : TaskTable r α) (inv : IdleInvariant r) (fabric : SyncFabric r)
    (entry : (i : BoardId r) → IslandChecker.State r.boards[i].kind) :
    Except String (Array (α × CheckedTransition fabric inv inv)) := do
  Experiment.requireMaster fabric
  table.prepare fun name region =>
    CheckedTransition.checkMachine inv inv name fabric entry (ProgramM.lowerRegion () region)

def TaskTable.register (table : TaskTable r) (inv : IdleInvariant r) (fabric : SyncFabric r)
    (entry : (i : BoardId r) → IslandChecker.State r.boards[i].kind) :
    Except String (Experiment.Choices fabric inv) := do
  return (← table.registerWithResults inv fabric entry).map Prod.snd

def Experiment.dispatch {fab : SyncFabric rig} (table : Experiment.Choices fab inv) (i : BoardId rig) (opcode : Reg)
    (invalid : Assembly.Code Unit) := RTMQ.Controller.dispatch opcode
  (table.map fun s => s.invoke i) invalid

end CatSeq
