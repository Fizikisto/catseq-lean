import RTMQ.Profile.Rig
import RTMQ.Contracts.Relocation

namespace RTMQ.IR
open RTMQ.Spec RTMQ.Lowering

def BoardKind.State : BoardKind → Type
  | .master => MasterState
  | .rwg caps => RwgState caps
  | .rsp => RspState
  | .flex _ => Flex.State

instance (k : BoardKind) : BoardIO k.State :=
  match k with
  | .master => inferInstanceAs (BoardIO MasterState)
  | .rwg caps => inferInstanceAs (BoardIO (RwgState caps))
  | .rsp => inferInstanceAs (BoardIO RspState)
  | .flex _ => inferInstanceAs (BoardIO Flex.State)

instance (k : BoardKind) : PcBlindBoard k.State :=
  match k with
  | .master => inferInstanceAs (PcBlindBoard MasterState)
  | .rwg caps => inferInstanceAs (PcBlindBoard (RwgState caps))
  | .rsp => inferInstanceAs (PcBlindBoard RspState)
  | .flex _ => inferInstanceAs (PcBlindBoard Flex.State)

end RTMQ.IR
