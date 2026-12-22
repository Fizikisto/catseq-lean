import CatSeq

open CatSeq RTMQ.IR

example (gate : TtlOut r) : Sequence r := do
  gate.high
  wait 10·us
  gate.low

#check_failure CatSeq.compile
#check_failure CatSeq.Observation.compilePoint_refined
