import RTMQ.Profile.Rig
import CatSeq.Dialect.Param.Expr

namespace CatSeq.Source
open RTMQ.IR RTMQ.Spec

/-- Lexical machine-word local. Allocation is a target decision. -/
structure Cell (r : Rig) where
  board : BoardId r
  name : String
  deriving DecidableEq

inductive WordInput (r : Rig) where
  | cell (src : Cell r)
  | imm (value : BitVec 8)

inductive LocalOp (r : Rig) where
  | declare (dst : Cell r) (initial : Word)
  | assign (dst : Cell r) (value : Word)
  | binary (dst : Cell r) (op : AluOp) (left : Cell r) (right : WordInput r)
  | clock (dst : Cell r)
  | capture (id : ResultId .word) (src : Cell r)
  | restore (dst : Cell r) (id : ResultId .word)

end CatSeq.Source
