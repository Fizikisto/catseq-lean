import CatSeq.Dialect.Device.Channel
import RTMQ.Dialect.Board.Merge

namespace CatSeq
open RTMQ.IR

def _root_.RTMQ.IR.RwgCommit.strobe (ch : RfChan rig) (ioUpdate := false) : RwgCommit ch.board :=
  let p : BitVec 4 := 1 <<< ch.port.val
  {commitTarget := some ch.sbg, parUpd := p, ioUpdate := if ioUpdate then p else 0}

scoped syntax:max "mark[" term "]" term:max : term

scoped macro_rules | `(mark[$p] $value) => `(RwgCommit.mark $p $value)

end CatSeq
