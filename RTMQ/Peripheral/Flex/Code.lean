import RTMQ.Machine.Flex
import RTMQ.Assembly.Builder

namespace RTMQ.Flex
open RTMQ.Spec

def emit (caps : FlexCaps) (op : IR.BoardOp (.flex caps)) : Assembly.Code Unit := do
  Assembly.emit (← liftM (op.instructions caps))

end RTMQ.Flex
