import Tests.Deployment
import Tests.Flex
import Pipeline.RTMQ.Deployment.Transport
import Pipeline.RTMQ.Domain
import RTMQ.Replay.ImageReplay

namespace Tests.ClockData
open CatSeq RTMQ RTMQ.IR RTMQ.Spec RTMQ.Assembly RTMQ.Lowering Tests.Deployment

def untilHold (image : Array Word) (start : NodeState Spec.Flex.Ext) (fuel := 60000) :
    Except String (NodeState Spec.Flex.Ext) := do
  let mut s := start
  for _ in [:fuel] do
    if s.holdAt.isSome then return s
    let some next := Spec.Flex.fetch image s | throw s!"Flex fetch at {s.pc}/{s.wallClock}"
    s := next
  throw "Flex did not return to hold"

/-- Route only the two selected outputs. Input 2 carries unrelated noise. -/
def levels (events : Array ImageReplay.Event) (t : Nat) : Word :=
  events.foldl (fun w e => match e.output with
    | .ttl v => if e.cycle ≤ t then (v >>> 8) &&& 3 else w
    | _ => w) 0 ||| (if t%2 == 0 then 4 else 0)

def transmit (n : Fin 16) : Except String (Array ImageReplay.Event) := do
  let sender : ProgramM rack Unit := wait 2·us *> wire.send n
  let (_,master) ← CatSeq.compile (.single (0 : BoardId rack)) sender
  let trace ← ImageReplay.replay .master master.primary {ext.board := {}} 3000
  return trace.events

def check : Except String Unit := do
  unless ClockData.fits 31 31 && !ClockData.fits 0 32 && !ClockData.fits 32 0 do
    throw "sample margin"
  let (op,im) ← assemble (.flex Spec.Flex.installed) wire.receive
  if (assemble (.flex Spec.Flex.installed) (ClockData.receive Spec.Flex.installed 1 1)).isOk then
    throw "unusable pin pair"
  for n in List.finRange 16 do
    let events ← transmit n
    let rise := 502 + ClockData.quarter
    for (delay,corrupt) in [(0,0),(3,0),(31,0),(0,1),(0,2),(0,3)] do
      let level (t : Nat) :=
        let v := levels events t
        if corrupt == 1 && rise+110 ≤ t && t < rise+180 then v ^^^ 2
        else if corrupt == 2 && rise+110 ≤ t && t < rise+180 then v &&& 6
        else if corrupt == 3 && rise+1140 ≤ t then v ||| 2
        else v
      let armed ← untilHold im.words {Tests.Flex.entry with ext.node.board.gpio.extTtlIn := level}
      let some awake := Spec.Flex.gpioArrival armed rise delay | throw "clock input"
      let done ← untilHold im.words awake
      let code := done.tcsMem[op.toNat]!.toNat
      unless (if corrupt == 0 then code == n.val else decide (code ≥ 16)) &&
          done.ext.node.board.tags.isEmpty do
        throw s!"wire {n.val} delay {delay} corrupt {corrupt} gave {code} at {done.wallClock}"

end Tests.ClockData
