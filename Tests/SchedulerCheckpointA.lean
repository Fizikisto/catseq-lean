import RTMQ.Replay.ImageReplay
import Conversion.CatSeqToRTMQ.Indexed.Pulses

namespace Tests.SchedulerCheckpointA
open RTMQ.Spec RTMQ.IR CatSeq RTMQ.Lowering ImageReplay

private def toneImage (value gate : BitVec 20) (repeatCommit alternate : Bool) :=
  let prep := if alternate then Instr.nop .next else .chi ft0Addr 0
  let last := if repeatCommit then Instr.clo sbgAddr 1 .next else .nop .next
  ([Instr.sfs fteAddr (.direct 31), prep, .clo ft0Addr value .next,
    .clo pdmAddr gate .next,.clo sbgAddr 1 .next,.clo pdmAddr 0x1111 .next] ++
    List.replicate 12 (Instr.nop .next) ++ [last,.nop .hold]).toArray.map encode

private def imageCheck (value gate : BitVec 20) (repeatCommit : Bool) :=
  ImageReplay.compare (.rwg .full) (toneImage 7 0x1110 true false)
    (toneImage value gate repeatCommit true) {ext := {board := {}}} 20

private abbrev rig : Rig := ⟨#[⟨.rwg .full,0,fun _ => 0⟩]⟩
private def channel (n : Fin 2) : RfChan rig :=
  {board := 0, kindEq := rfl, caps := .full, sbg := ⟨n.val, by omega⟩,
   toneOk := by have := n.isLt; simp [RwgCaps.full]; omega}

private def rounds : CompileM rig (Array Nat) := do
  let mut sizes := #[]
  for _ in [:30] do
    let arm (n : Fin 2) := CompileM.setTone (channel n) (.mhz 1) (.permille 100) (.deg 0)
    let _ ← CompileM.par (arm 0) (arm 1)
    sizes := sizes.push (← get).latest.toList.length
    CompileM.Core.wait ⟨64⟩
  return sizes

def check : IO Unit := do
  IO.ofExcept (imageCheck 7 0x1110 true)
  for (name, result) in [("capture", imageCheck 8 0x1110 true),
      ("missing repeated commit", imageCheck 7 0x1110 false),
      ("intermediate PDM", imageCheck 7 0x1111 true)] do
    unless result.isOk == false do throw (IO.userError s!"accepted {name}")
  -- Exercise the other two board models with real fetched encodings.
  let master (v : BitVec 20) := #[encode (.clo ttlAddr v .next),encode (.nop .hold)]
  let dsp (v : BitVec 20) := #[encode (.sfs dacInpAddr (.direct 1)),
    encode (.clo dacInpAddr v .next),encode (.nop .hold)]
  let m ← IO.ofExcept (replay .master (master 8) {ext := {board := {}}} 2)
  let r ← IO.ofExcept (replay .rsp (dsp 17) {ext := {board := {}}} 3)
  unless m.events == #[⟨0,.ttl 8⟩] && r.events == #[⟨1,.dac 1 17⟩] do
    throw (IO.userError "wrong latch or clock")
  IO.println "CA-01: equivalent encodings 1/1, mutations rejected 3/3, Master TTL and RSP DAC verified"
  let (sizes, _) ← IO.ofExcept (rounds.run {})
  unless sizes.size == 30 && sizes.all (· == 2) do throw (IO.userError s!"latest sizes {sizes}")
  IO.println s!"CA-02: 30 IQ joins, physical endpoints 2, latest[1]={sizes[0]!}, latest[30]={sizes[29]!}"

end Tests.SchedulerCheckpointA
