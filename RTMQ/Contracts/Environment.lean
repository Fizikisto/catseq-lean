import RTMQ.Dialect.Func.RTFunc

namespace RTMQ.Lowering.RTProgramCompiler
open RTMQ.Spec RTMQ.IR

structure BoardEnv (k : BoardKind) where
  functions : Array (RTFunc k) := #[]
  entryStk : Nat := 0
  callerWidth : Nat := 0

abbrev RigEnv (r : Rig) := (i : BoardId r) → BoardEnv r.boards[i].kind

end RTMQ.Lowering.RTProgramCompiler
