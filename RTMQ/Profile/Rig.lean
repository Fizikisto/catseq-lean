import RTMQ.Spec.Boards.Rwg
import RTMQ.Spec.Boards.Flex

namespace RTMQ.IR
open RTMQ.Spec

inductive BoardKind
  | master
  | rwg (caps : RwgCaps)
  | rsp
  | flex (caps : FlexCaps)
  deriving DecidableEq

structure BoardDescriptor where
  kind : BoardKind
  trigSkew : Nat
  outputDelay : Nat → Nat

structure Rig where
  boards : Array BoardDescriptor

abbrev BoardId (rig : Rig) := Fin rig.boards.size

end RTMQ.IR
