import Conversion.CatSeqToRTMQ.Device.SubM
import RTMQ.Conversion.ScheduleToMachine.LocalPlacement

namespace RTMQ.Placement
open _root_.CatSeq _root_.CatSeq.SubM RTMQ.Spec RTMQ.IR RTMQ.Lowering

def allocate (s : SubState k) (initial : AllocState) (stmts : List (RTStmt k)) : Except String AllocState :=
  allocateFor s.locals initial stmts

/-- Materialize the scheduled slots in SubM and check actual allocation
    after each gap, including long waits split into timer instructions. -/
def emit (boardId origin lead : Nat) (jobs : List (Charged k)) (initial : AllocState) :
    SubM k (AllocState × List (Nat × Nat)) := do
  let s ← get
  let (board,edges) ← liftM (schedule s.locals boardId origin lead jobs initial)
  let mut state := initial
  for (_,slot) in board.toList do
    unless state.cycles ≤ slot.start.b do throw (placementError slot.context "preceding instruction overran the slot" 0 slot.length)
    let gap := slot.start.b-state.cycles
    let before := (← get).body.size
    if gap != 0 then SubM.wait gap
    modify fun u => {u with body := u.body.push slot.payload}
    let u ← get
    state ← liftM (allocate u state (u.body.extract before u.body.size).toList)
    unless state.cycles ≤ slot.stop.b do throw (placementError slot.context "instruction exceeds physical slot" slot.length (state.cycles-slot.start.b))
    if slot.payload matches .writeGpioReg .. | .writeRspDacReg .. then
      unless state.cycles == slot.stop.b do
        throw (placementError slot.context "register output moved before deadline" slot.length
          (state.cycles-slot.start.b))
  return (state,edges)

end RTMQ.Placement
