import RTMQ.Spec.Boards.Master

namespace RTMQ.IR
open RTMQ.Spec

inductive MasterOp
  | ttlWrite (mask value : Word) | ttlRead
  | sample (mask : Word) | ctrPreload (channel : Fin 32) (value : BitVec 20) | ctrRead (channel : Fin 32)
  | ttsPreload (value : Word) | flush | ttsRead | tevRead
  | frmStage (dst tag pl0 : Word) | frmSend (pl1 : Word)

end RTMQ.IR
