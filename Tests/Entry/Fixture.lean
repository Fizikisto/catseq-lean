import Pipeline.RTMQ.Domain

namespace Tests
open CatSeq RTMQ.IR

/-- Test fixtures inspect installation metadata as well as the linked image. -/
def installed (program : ProgramM r Unit) (i : BoardId r) (routes : Source.Routes r := [])
    (placements : List (Source.Memory.Placement r) := []) : Except String (CatSeq.Entry.Compiled r) := do
  -- Exercise the cold entry ABI directly, including pure waits with no
  -- local effects. Production compilation has no forced layout option.
  let (_,region) ← program.planned
  let control ← Source.ControlIR.prepare CatSeq.Entry.needs region
  let entry ← CatSeq.Entry.prepare control (← control.frame) i routes placements
  let some (sym,im) := RTMQ.Lowering.linkProgram entry.object.blocks | throw "invalid entry"
  let image ← entry.object.finish r.boards[i].kind true sym im
  return entry.describe image

end Tests
