import RTMQ.Controller.Dispatch
import RTMQ.Assembly.Communication
import RTMQ.Controller.Protocol

namespace RTMQ.Controller
open RTMQ
open RTMQ.Spec RTMQ.Assembly

def readHalf (tag : Storage.FrameTag) (half : Fin 2) (dest : Reg) : Code Unit := do
  let addr ← variableReg (Storage.scratchWord tag half).val
  scratch dest addr

def publish (destination : Reg) (tag : Storage.FrameTag) (hi lo : Reg) : Code Unit := do
  send destination (← variableReg tag.val) hi lo

/-- Only an explicit RSM[0] resumes this hold. Skip cold initialization so
    the epoch, shot serial and persistent peripherals survive a new client. -/
def warmPark (restart : Nat) (running : Reg) : Code Unit := do
  discard (awaitCut [IR.lowRsm 0] [])
  assign running 1
  finish (.jumpAbs restart)

end RTMQ.Controller
