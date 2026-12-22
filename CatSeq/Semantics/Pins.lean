import CatSeq.DSL.MonadProgram
import CatSeq.Analysis.Timing

namespace CatSeq.Observation
open RTMQ.IR Source Template

/-- A source TTL effect before calibration or epoch normalization. -/
structure PinCommand (r : Rig) where
  time : Duration
  channel : TtlOut r
  high : Bool

/-- Retain signed logical times and source order, including simultaneous
    pin edits. Stamps have no effect on the latch. -/
def pinCommands (p : ProgramM r α) : Except String (Duration × Array (PinCommand r)) := do
  let (_,src) ← p.run
  let b ← Schema.empty.bind []
  let ref := src.reference b 0 0
  let mut commands := #[]
  for (event,t) in ref.events do
    match event with
    | .device (.ttl ch (.lit high)) => commands := commands.push ⟨t,ch,high⟩
    | .stamp _ => pure ()
    | _ => throw "expected a rigid TTL point"
  return (ref.cursor,commands)

end CatSeq.Observation
