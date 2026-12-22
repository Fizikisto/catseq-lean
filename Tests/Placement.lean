import Tests.Receiver
import Pipeline.RTMQ.Deployment.Placement

namespace Tests.Placement
open CatSeq DeploymentPlan RTMQ.IR RTMQ.Assembly Deployment

def bounds : Calibration := ⟨0,3,0,3,0,3⟩

def check : Except String Unit := do
  let p ← Receiver.plan
  let controller ← Receiver.provider p bounds
  let rx := controller.channel.receiver
  let place (prog : ProgramM rack Unit) := do
    p.placeEpoch [controller.channel] (← p.resolveEpoch (← prog.run).2)
  let some stepTime := rx.times[0]? | throw "step time"
  let needed := ClockData.quarter + stepTime.call.origin.toNat
  let stepOnce := call (← controller.lookup `Lab.step) () (m := ProgramM rack)
  let start (n : Nat) := wait ⟨n⟩ *> stepOnce
  let first ← place (start needed)
  let [frame] := first.frames | throw "missing transmission"
  unless frame.start == 0 && frame.release == ClockData.quarter + 3 + stepTime.ready + 1 &&
      first.duration == needed + 750 do throw "wrong placement or cursor"
  for variant in [start needed *> wait 0,wait ⟨needed⟩ *> (stepOnce *> wait 0)] do
    let same ← place variant
    let [only] := same.frames | throw "reassociated remote CALL"
    unless same.duration == first.duration && only.start == frame.start &&
        only.release == frame.release do throw "reassociation changed remote reservations"
  -- Compare actual production injection to the protocol test sender
  -- including the unused suffix between wire release and epoch end.
  let linkedFrame ← DomainArtifact.compileScheduled p.primary (first.primary.elaborateForLink (master := some p.primary.leader))
  let reference : ProgramM rack Unit := do
    wire.send frame.code
    wait ⟨↑(first.duration - ClockData.width)⟩
  let (_,referenceImage) ← CatSeq.compile p.primary reference
  for i in p.primary.members.attach do
    unless linkedFrame.image i == referenceImage.image i do throw "direct frame emission changed"
  let again (gap : Nat) := start needed *> wait ⟨gap⟩ *> stepOnce
  let next ← place (again (frame.release-750))
  let [_,second] := next.frames | throw "missing repeat"
  unless second.start == frame.release do throw "rearm gap"
  let leadAndPar : ProgramM rack Unit := do
    wait 20·us
    par
    | lead 3·us do stepOnce
    | wait 12·us
  let placed ← place leadAndPar
  let [f] := placed.frames | throw "missing lead"
  unless placed.duration == 8000 && f.start + needed == 4250 do throw "changed lead or join"
  -- The remote event comes before both pulse edges in time, but
  -- follows both edges and the zero-width stamp in lexical order.
  let nested (action : ProgramM rack Unit) : ProgramM rack Unit := do
    wait 20·us
    stage "nested" do
      par
      | marker.pulse 7·us
      | do
        Source.Builder.stamp "before"
        par
        | wait 12·us
        | lead 3·us do action
    wait 2·us
  let resolved ← p.resolveEpoch (← (nested stepOnce).planned).2
  let [request] := resolved.remote | throw "lost nested command"
  unless request.row == 3 && request.target == 4250 do throw "remote ordinal followed time"
  let [(_,rise),(_,fall),(.stamp "before",stamp),(.external (.invoke ..) ..,remote)] :=
    resolved.segment.trace.events | throw "fork flattened in the wrong order"
  unless [rise,fall,stamp,remote].map (·.lower.cycles) == [5000,6750,5000,4250] do
    throw "changed logical deadlines"
  let linked ← p.placeEpoch [controller.channel] resolved
  let [transmission] := linked.frames | throw "missing nested transmission"
  unless linked.duration == 8500 && transmission.start + needed == request.target do
    throw "nested remote substitution changed a deadline or join"
  discard (DomainArtifact.compileScheduled p.primary (linked.primary.elaborateForLink (master := some p.primary.leader)))
  -- Check the projection separately from the clock/data transport.
  let name := request.callee.symbol.toString
  let comparePrimary (epoch : Resolved p) (expected : ProgramM rack Unit) := do
    let projected ← DomainArtifact.compileScheduled p.primary ((ProgramM.emitPrimary epoch.segment fun i =>
      (epoch.remote.find? (·.row == i)).map (·.callee.symbol.toString)).elaborateForLink (master := some p.primary.leader))
    let (_,reference) ← CatSeq.compile p.primary expected
    for i in p.primary.members.attach do
      unless projected.image i == reference.image i do throw "changed a primary image"
  let replacement := Source.Builder.stamp name *> wait 3·us
  comparePrimary resolved (nested replacement)
  -- The earlier lead restores its parent cursor. Here the next edge
  -- must really move by the duration of the remote operation.
  let sequential (op : ProgramM rack Unit) := wait 20·us *> op *> marker.pulse 2·us *> wait 1·us
  let follow ← p.resolveEpoch (← (sequential stepOnce).planned).2
  let [tx,rise,fall] := follow.segment.trace.events | throw "lost sequential pulse"
  unless [tx,rise,fall].map (·.2.lower.cycles) == [5000,5750,6250] &&
      follow.segment.trace.cursor.lower.cycles == 6500 do throw "unpaid CALL duration"
  comparePrimary follow (sequential replacement)
  let same := Source.Builder.stamp (r := rack) (Γ := Source.arguments []) "same"
  let localOnly := nested (parAll [wait 1·us,same,same])
  let empty ← p.resolveEpoch (← localOnly.planned).2
  unless empty.remote.isEmpty do throw "spurious receiver"
  comparePrimary empty localOnly
  let rot ← place (wait 20·us *> call (← controller.lookup `Lab.rotate) ())
  let [g] := rot.frames | throw "missing rotation"
  let some rotTime := rx.times[1]? | throw "rotation time"
  unless g.start + ClockData.quarter + rotTime.call.origin.toNat + 2 == 5000 do
    throw "missing loop setup"
  let cut : TrigIn rack := {board := 0,source := .gpio 3}
  for bad in [start (needed-1),again (frame.release-751),wait 10·us *> parAll [stepOnce,stepOnce],
      wire.clock.high *> start needed,wait 20·us *> cut.rising.await *> stepOnce,
      wait 20·us *> ifRT (.gpio 0) stepOnce (wait 3·us)] do
    if (place bad).isOk then throw "unsafe command admitted"
  for cal in [{bounds with sampleLate := 32},{bounds with earliest := 4}] do
    if (Receiver.provider p cal).isOk then throw "invalid calibration"
  let narrow ← Receiver.provider p {bounds with allowLate := 2}
  let prog : ProgramM rack Unit := wait ⟨needed⟩ *> call (← narrow.lookup `Lab.step) ()
  if (p.placeEpoch [narrow.channel] (← p.resolveEpoch (← prog.run).2)).isOk then
    throw "invalid timing envelope"

end Tests.Placement
