import RTMQ.Assembly.Control
import RTMQ.Conversion.ScheduleToMachine.Wait

namespace RTMQ.Controller
open RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Assembly

/-- Unsigned arm index comparison for the dispatch table. -/
def inRange (dst value bound : Reg) : Code Unit := alu .csb dst value (.reg bound)

structure Dispatch (α : Type) where
  results : Array α
  prefixCycles : Nat
  exitCycles : Nat

/-- Range-check an externally supplied opcode before indexing uniform one-word
    table entries. Sibling arms share a temporary window; the join reserves
    the maximum width used by any arm. -/
def dispatchMap (opcode : Reg) (arms : Array (Code α)) (invalid : Code Unit) : Code (Dispatch α) := do
  unless !arms.isEmpty do throw "indexed dispatch needs a nonempty driver table"
  let count ← variableReg arms.size
  let good ← slot
  inRange good opcode count
  let branch ← here
  let check := RelocTerm.skipIf good branch
  let prefixCycles := codeCycles (← get).pending.toList + termCycles check true
  finish check
  finish (.jumpAbs 0)
  let table := branch+3
  let dispatch := RelocTerm.indexedAbs opcode table arms.size
  let transfer := RelocTerm.jumpAbs 0
  finish dispatch
  for _ in arms do finish (.jumpAbs 0)
  let initial := (← get).width
  let mut peak := initial
  let mut exits := #[]
  let mut results := #[]
  for i in [:arms.size+1] do
    let target ← here
    let cell := if i == arms.size then branch+1 else table+i
    modify fun s => {s with
      width := initial
      blocks := s.blocks.modify cell fun b => {b with term := .jumpAbs target}}
    if h : i < arms.size then results := results.push (← arms[i])
    else invalid
    exits := exits.push (← here)
    finish (.jumpAbs 0)
    peak := max peak (← get).width
  let next ← here
  let blocks := exits.foldl (fun bs i => bs.modify i fun b => {b with term := .jumpAbs next}) (← get).blocks
  modify fun s => {s with width := peak, blocks}
  return ⟨results,prefixCycles + termCycles dispatch true + termCycles transfer true,termCycles transfer true⟩

def dispatch (opcode : Reg) (arms : Array (Code Unit)) (invalid : Code Unit) : Code Unit :=
  discard (dispatchMap opcode arms invalid)

end RTMQ.Controller
