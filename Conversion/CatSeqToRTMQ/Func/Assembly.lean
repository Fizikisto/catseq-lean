import Conversion.CatSeqToRTMQ.Func.RTArithmetic
import RTMQ.Assembly.Arithmetic

namespace RTMQ.Assembly
open _root_.CatSeq RTMQ.Spec

def call (c : Source.Callable ⟨#[]⟩ ps ts) (inputs outputs : List Reg) : Code Unit := do
  let f := (← liftM c.project).definition
  let values := f.outputs
  let plan := f.regions
  unless plan.events.isEmpty && plan.branch.isNone && plan.endTick == 0 do
    throw s!"{f.name}: driver arithmetic calls require a pure straight-line body"
  unless inputs.length == f.arity.val && outputs.length == values.length do
    throw s!"{f.name}: argument/result count"
  let functions := (← get).functions
  let id := (functions.findIdx? fun g =>
    g.name == f.name && g.arity == f.arity && g.values == values).getD functions.size
  if id == functions.size then
    let fn ← liftM (f.compileShared .master)
    let entry : ArithmeticFunction := ⟨f.name,f.arity,values,fn⟩
    modify fun s => {s with functions := functions.push entry}
  registerCall (.arithmetic id) inputs outputs

end RTMQ.Assembly
