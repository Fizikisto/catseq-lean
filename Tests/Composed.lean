import Pipeline.RTMQ.Deployment.Refinement
import Tests.DeploymentInstall

namespace Tests.Composed
open CatSeq DeploymentPlan RTMQ RTMQ.IR RTMQ.Spec RTMQ.Lowering Deployment MultiDomain

/-- The receiver starts at another epoch and gains one tick per 200000.
    Map the actual Master trace, including every data transition, to that
    grid. The delay window below is synthetic, not a hardware bound. -/
def check : Except String Unit := do
  let p ← MultiDomain.plan
  let base ← Receiver.provider p Placement.bounds
  let simple : ProgramM rack Unit := wait 20·us *> call (← base.lookup `Lab.step) ()
  let solo ← p.compile simple [base.channel]
  unless solo.finalEpoch.map (·.duration) == some 5750 do throw "sequential CALL cursor"
  let cal : Calibration := ⟨0,5,1,5,0,5⟩
  let provider ← Receiver.provider p cal
  let b ← provider.prepare (← tasks provider)
  let a ← DeploymentInstall.images b
  let [(i,words)] := a.primary | throw "expected one primary"
  let [ch] := a.channels | throw "expected one shared receiver"
  let rx := ch.receiver
  let initial ← Receiver.launch rx
  let rows ← DeploymentInstall.evidence a initial
  discard (a.admit 4 rows)
  let [m,f] := rows | throw "wrong readback count"
  unless i == 0 && f.board == 2 && m.address.node == 7 && f.address.node == 7 &&
      m.address != f.address do throw "wrong qualified addresses"
  let project := fun t : Nat => initial.wallClock + 500 + t + t / 200000
  let mut s ← settle words {ext.board := {}}
  let mut flex := initial
  for (j,op,delay) in ([(1,0,2),(2,1,3),(3,1,2),(4,0,3)] : List (Nat × Nat × Nat)) do
    s ← command words {s with ext.board.trace := []} (BitVec.ofNat 32 j) (BitVec.ofNat 32 op)
    let outputs := s.ext.board.trace.reverse
    let events : Array ImageReplay.Event := outputs.toArray.map fun e => ⟨project e.cycle,.ttl e.value⟩
    let [on,off] := outputs.filter (fun e => e.mask.getLsbD 10) | throw "parallel pulse missing"
    unless on.value.getLsbD 10 && !off.value.getLsbD 10 && off.cycle == on.cycle+1750 do
      throw "parallel pulse drift"
    let clocks := outputs.filterMap fun e =>
      if e.mask.getLsbD 8 && e.value.getLsbD 8 then some e.cycle else none
    let some rise := clocks.head? | throw "no command"
    let some (_,slot) := b.slots[op]? | throw "unknown task"
    let [tx] := slot.frames | throw "missing scheduled frame"
    unless clocks == (List.range 10).map (fun k => rise + 128*k) &&
        rise + tx.window.origin == on.cycle + Assembly.ClockData.quarter &&
        tx.code.val == op && tx.target == 5000 &&
        slot.duration == (if op == 0 then 7500 else 255750) do
      throw s!"misaligned task {op}: {clocks}, light {on.cycle}, origin {tx.window.origin}, duration {slot.duration}"
    let edge := project rise
    let recv (corrupt : Bool) := do
      let levels := fun t => Tests.ClockData.levels events t ^^^
        (if corrupt && edge+110 ≤ t && t < edge+180 then 2 else 0)
      let armed := {flex with ext.node.board.gpio.extTtlIn := levels,ext.node.board.trace := #[]}
      let some awake := Spec.Flex.gpioArrival armed edge delay | throw "receiver missed clock"
      Tests.ClockData.untilHold rx.entry.image.words awake
    let invalid ← recv true
    unless (Receiver.latches invalid).isEmpty && invalid.rsm == 0 do throw "bad frame dispatched"
    flex ← recv false
    let points := Receiver.latches flex
    let offsets := if op == 0 then #[(750,123)] else
      (Array.range 20).map fun k => (12250+12500*k,100+k)
    let base := edge + delay + (on.cycle - rise)
    unless points == offsets.map (fun (dt,v) => (base+dt,v)) do
      throw s!"trajectory mismatch {points[0]?} base {base}"
    for ((t,_),(dt,_)) in points.zip offsets do
      let nominal := project (on.cycle + dt)
      unless nominal ≤ t && t ≤ nominal + cal.allowLate do throw "drift outside calibration"
    let ready := project (rise + tx.service.ready)
    unless ready ≤ flex.wallClock && flex.wallClock ≤ ready + cal.latest &&
        flex.wallClock < project (rise + tx.busy - Assembly.ClockData.quarter) do
      throw "rearm outside reservation"
    unless flex.pc == rx.armedPc && flex.rsm == 0x80 && flex.stk == 0 &&
        flex.wallClock == edge + delay + tx.service.ready &&
        flex.ext.node.board.spi.all (·.active.isNone) do throw "receiver not ready"
  for (epoch,op) in ([(5,7),(4,0)] : List (Word × Word)) do
    let bad ← selectTask words {s with ext.board.trace := []} 5 epoch op
    unless bad.ext.board.trace.isEmpty && bad.rsm == 0 && bad.ext.scratch[6] == 4 do
      throw "invalid selector dispatched or acknowledged"

end Tests.Composed
