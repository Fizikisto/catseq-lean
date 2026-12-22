import RTMQ.Profile.Rig
import RTMQ.Dialect.Board.Flex
import RTMQ.Dialect.Board.Master
import RTMQ.Dialect.Board.Rsp
import RTMQ.Dialect.Board.Rwg

namespace RTMQ.IR
open RTMQ.Spec

def BoardOp : BoardKind → Type
  | .master => MasterOp
  | .rwg _ => RwgOp
  | .rsp => RspOp
  | .flex _ => RTMQ.Flex.Write

end RTMQ.IR
