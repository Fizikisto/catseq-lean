import RTMQ.Spec.Boards.Common
import RTMQ.Spec.Boards.Master
import RTMQ.Spec.Boards.Rwg
import RTMQ.Spec.Boards.Rsp
import RTMQ.Spec.Boards.Flex
namespace RTMQ.Spec
inductive BoardState where | master (node : NodeState MasterExt) | rwg (node : NodeState RwgExt) | rsp (node : NodeState RspExt) | flex (node : NodeState Flex.Ext)
end RTMQ.Spec
