import Pipeline.RTMQ
import RTMQ.Replay.ImageReplay
import Lean.Data.Json

/- Offline gate segments for the IO0 / RF0 oscilloscope fixture.
   The rig uses only the static subset of the RWG instruction set. -/
open RTMQ.Spec RTMQ.IR RTMQ.Lowering CatSeq IslandChecker

private abbrev kind := BoardKind.rwg .f1
private abbrev rig : Rig := ⟨#[⟨kind,0,fun _ => 0⟩]⟩
private def rf : RfChan rig := RfChan.onPort {board := 0} .f1 0

private def gate (width gap : Nat) (repeatWrite : Bool) : ProgramM rig Unit := do
  wait (8·ns)
  if repeatWrite then
    rf.on
    wait (128·ns)
    rf.on
    wait (128·ns)
    rf.off
  else
    rf.pulse ⟨width⟩
    if gap > 0 then
      wait ⟨gap⟩
      rf.pulse ⟨width⟩
  wait (4·ns)

private def segment (width gap : Nat) (repeatWrite : Bool) : Option Lean.Json := do
  let (_, .island m,env) ← (ProgramM.lower (gate width gap repeatWrite)).runRTProgram.toOption | none
  let p ← IslandScheduler.prepare .probeCompact m 0 (env 0).functions 0 0
  let entry : State kind := {ext := {board := {}, tim := 0x10001e}, rsm := 0x100002}
  let ⟨image,run⟩ ← IslandChecker.check p 0 {entry with rsm := 4}
  -- Exclude the checker sentinel. Assign the full timer-only mask before
  -- the segment. Entry still requires no pending request or live timer.
  guard (image.size == run.fetches+1 && image[run.fetches]? == some (encode (.nop .hold)))
  let code := #[encode (.amk rsmAddr (.reg 1) (.imm 4) .next)] ++ image.extract 0 run.fetches
  let exit ← runImage code code.size entry
  let writes ← ImageReplay.fetchedPdm code code.size kind entry
  let reference ← project m 0 0 {entry with rsm := 4}
  guard (exit.rsm == 4 && exit.holdAt.isNone && !exit.resumeMisaligned && exit.ext.board.pdm == 0x1111)
  guard (writes == reference.pdmWrites.map fun w => {w with cycle := w.cycle+1})
  return Lean.Json.mkObj [
    ("width", Lean.toJson width), ("gap", Lean.toJson gap), ("repeat", Lean.toJson repeatWrite),
    ("words", Lean.toJson (code.map BitVec.toNat)), ("duration", Lean.toJson exit.wallClock),
    ("writes", Lean.toJson (writes.map fun w => (w.cycle,w.value.toNat)))]

def main : IO Unit := do
  let singles := ((List.range 12).map (·+1) ++ [32,60,61,62,63,64,65,66,67,68,100]).map
    fun width => (width,0,false)
  let gaps := (List.range 12).map fun i => (64,i+1,false)
  -- At 50 MHz, both spacings span whole carrier periods but have different parity.
  let pairs := [105,110].flatMap fun period =>
    [1,2,6,63,64,65].map fun width => (width,period-width,false)
  for (n,g,r) in singles ++ gaps ++ [(64,0,true)] ++ pairs do
    let some result := segment n g r | throw (IO.userError s!"uncertified PDM gate {n}/{g}")
    IO.println result.compress
