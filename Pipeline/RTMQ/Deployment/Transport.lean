import Pipeline.RTMQ.Deployment.Plan
import CatSeq.DSL.MonadProgram
import RTMQ.Assembly.ClockData

namespace CatSeq.CommandLink
open RTMQ.Spec RTMQ.IR RTMQ.Assembly ClockData

structure Edge (r : Rig) where
  offset : Fin width
  pin : TtlOut r
  level : Bool

/-- Data setup, rising and falling edges share one frame reservation.
The quarter-period remaining after each fall supplies hold time. -/
def edges (l : CommandLink r) (n : Fin 16) : List (Edge r) :=
  (List.finRange symbols).flatMap fun j =>
    let t := j.val * (4*quarter)
    [⟨⟨t,by unfold t width quarter symbols at *; omega⟩,l.data,
      (encodeFrame n).testBit (symbols-1-j.val)⟩,
     ⟨⟨t+quarter,by unfold t width quarter symbols at *; omega⟩,l.clock,true⟩,
     ⟨⟨t+3*quarter,by unfold t width quarter symbols at *; omega⟩,l.clock,false⟩]

theorem edges_count (l : CommandLink r) (n : Fin 16) :
    (l.edges n).length = 3 * symbols := by rfl

/-- Standalone sender for protocol tests. -/
def send (l : CommandLink r) (n : Fin 16) : ProgramM r Unit := do
  for e in l.edges n do
    withLag ⟨e.offset.val⟩ (e.pin.set e.level)
  wait ⟨width⟩

def receive (l : CommandLink r) : Code Reg := do
  let .flex caps := r.boards[l.target].kind | throw "expected Flex"
  let .gpio clock _ := l.clockIn.source | throw "expected clock GPIO"
  let .gpio data _ := l.dataIn.source | throw "expected data GPIO"
  unless l.target == l.dataIn.board do throw "split receiver"
  ClockData.receive caps clock data

end CatSeq.CommandLink
