import Conversion.CatSeqToRTMQ.Func.RTProjection

namespace CatSeq
open RTMQ.Spec RTMQ.IR

/-- Opt-in expression sharing across all returned words of a straight-line kernel.
    Device reads, timing and control flow cannot be hoisted through this path. -/
def RTDefinition.compileShared (f : RTDefinition r) (k : BoardKind) : Except String (RTFunc k) :=
  (·.fn) <$> f.compilePure k true

def Source.Callable.compileShared (c : Source.Callable r ps ts) (k : BoardKind) :=
  c.project >>= fun p => p.definition.compileShared k

end CatSeq
