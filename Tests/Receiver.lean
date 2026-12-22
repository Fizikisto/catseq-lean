import Pipeline.RTMQ.Exports
import Tests.ClockData

namespace Tests.Receiver
open CatSeq DeploymentPlan RTMQ RTMQ.Spec RTMQ.IR Deployment

rtdef rotation := do
  samples.forEachIndex (fun i => do
    DA8Out.commitAfter 49·us [(dac,← samples.loadAt i)]) (some 50·us)

def config : ReceiverConfig rack :=
  ⟨[⟨samples.object,.dch 0⟩],DA8.boot,pure ()⟩

def plan : Except String (DeploymentPlan rack) := do
  DeploymentPlan.check addresses (← fabric) [.single 2] [wire]

def data : Install.Section rack :=
  ⟨⟨samples.object,.dch 0⟩,(Array.range 20).map fun i => BitVec.ofNat 32 (100+i)⟩

def exports : List (Export rack) := [⟨`Lab.step,step 123⟩,⟨`Lab.rotate,rotation⟩]

def provider (p : DeploymentPlan rack) (cal : Calibration) :=
  p.publish exports (fun _ => pure (config,cal)) [data]

abbrev State := NodeState Spec.Flex.Ext

def cold : State :=
  {Tests.Flex.entry with ext.node.cache.words :=
    (List.range 20).foldl (fun m i => m.insert i (BitVec.ofNat 32 (100+i))) {}}

def launch (rx : Receiver rack) : Except String State := do
  let words := rx.entry.image.words
  let mut s := cold
  for _ in [:words.size] do
    if s.holdAt.isSome && s.rsm == 0x80 then
      unless s.pc == rx.armedPc && s.ext.node.board.spi.all (fun lane =>
          lane.control == 0x12 && lane.active.isNone) do throw "invalid initialized state"
      return s
    let some u := Spec.Flex.fetch words s | throw s!"boot at {s.pc}"
    s := u
  throw "not armed"

def latches (s : State) :=
  s.ext.node.board.trace.filterMap fun (t,e) => match e with
    | .latch 0 value => some (t,value.toNat)
    | _ => none

def run (rx : Receiver rack) (start : State) (code : Fin 16) (delay : Nat) (corrupt := false) :
    Except String State := do
  let events ← Tests.ClockData.transmit code
  let base := start.wallClock
  let rise := base + 502 + Assembly.ClockData.quarter
  let level := fun t => Tests.ClockData.levels events (t-base) ^^^
    (if corrupt && rise+110 ≤ t && t < rise+180 then 2 else 0)
  let s := {start with ext.node.board.gpio.extTtlIn := level,ext.node.board.trace := #[]}
  let some awake := Spec.Flex.gpioArrival s rise delay | throw "missing wake"
  let done ← Tests.ClockData.untilHold rx.entry.image.words awake
  let points := latches done
  if let some timing := (if corrupt then none else rx.times[code.val]?) then
    let body := rise + delay + timing.call.origin.toNat
    -- The periodic path initializes its countdown before the first period.
    let expected := if code == 0 then #[(body+750,123)] else
      (Array.range 20).map fun i => (body+2+12250+12500*i,100+i)
    unless points == expected do throw s!"latch drift {points[0]?} expected {expected[0]?}"
    unless done.wallClock == rise + delay + timing.ready && done.rsm == 0x80 &&
        done.pc == rx.armedPc && done.stk == 0 && done.ext.node.board.spi.all (·.active.isNone) do
      throw s!"rearm {done.wallClock-rise-delay} expected {timing.ready}, pc {done.pc}"
  else
    unless points.isEmpty && done.rsm == 0 && done.holdAt.isSome do throw "invalid dispatch"
  return done

rtdef counted (n : Nat) := do
  forRT n (DA8Out.commitAfter 3·us [(dac,.lit 12)]) (some 5·us)

def check : Except String Unit := do
  let table ← FunctionTable.publish wire [(← (counted (2^19-1)).body).region,
    (← (counted (2^19)).body).region]
  let receiver ← table.compile config
  unless receiver.times.map (·.phase) == #[2,3] do throw "counter materialization phase"
  let rx := (← provider (← plan) ⟨0,3,0,3,0,3⟩).channel.receiver
  -- IS1 compact receiver timing, measured from the first clock edge
  -- after wake latency through the next armed hold.
  unless rx.times.map (·.phase) == #[0,2] && rx.times.map (·.ready) == #[2159,251392] do
    throw "receiver observation or rearm changed"
  let mut s ← launch rx
  discard (run rx s 0 0 true)
  discard (run rx s 1 0)
  for n in ([0,1,1,0,2] : List (Fin 16)) do s ← run rx s n 3
  if (rx.table.compile {config with placements := []}).isOk then throw "missing rotational data"

end Tests.Receiver
