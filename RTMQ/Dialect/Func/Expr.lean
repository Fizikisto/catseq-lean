import RTMQ.Spec.ISA
import RTMQ.Profile.Units

namespace RTMQ.IR
open RTMQ.Spec

/-- Physical frequency literals remain unquantized until the consuming RF lane is known. -/
inductive RtExpr where
  | arg (i : Fin 8)
  | word (w : Word)
  | frequency (f : Freq)
  | gpio (board tick : Nat)
  | binary (op : Option AluOp) (a b : RtExpr)
  deriving DecidableEq

end RTMQ.IR
