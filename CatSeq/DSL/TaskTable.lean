import CatSeq.DSL.MonadProgram

namespace CatSeq
open RTMQ.IR

/-- The Experiment selector is the array index. Results belong to the host
at elaboration time and do not affect the resident run and park opcodes. -/
structure TaskTable (rig : Rig) (α : Type := Unit) where
  tasks : Array (String × ProgramM rig α)

end CatSeq

namespace CatSeq.TaskTable

/-- Elaborate once in selector order. Consumers check the realized region,
never a second run of the source. A failing row aborts the whole table. -/
def prepare (table : TaskTable r α)
    (consume : String → Source.UserBlock r (Source.arguments []) → Except String β) :
    Except String (Array (α × β)) := do
  if table.tasks.isEmpty then throw "empty task table"
  table.tasks.mapM fun (name,program) => do
    let (value,region) ← program.planned.mapError (fun e => s!"[{name}] {e}")
    return (value,← consume name region)

end CatSeq.TaskTable
