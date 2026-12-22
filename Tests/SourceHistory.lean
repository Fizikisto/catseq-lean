import Conversion.CatSeqToRTMQ.Observation.Epoch

namespace Tests.SourceHistory
open CatSeq CatSeq.Source CatSeq.Observation RTMQ.IR RTMQ.Spec RTMQ.Lowering

private abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
private abbrev scope : Scope := {schema := Template.Schema.empty}
private def gate : TtlOut rack := .master 0 rfl 0
private def marker : TtlOut rack := .master 0 rfl 1
private def input : TrigIn rack := {board := 0,source := .gpio 3}
private def b := Template.Schema.empty.lowerBinding

private def run (p : Builder rack scope Unit) (answer := true) :=
  masterExposure p b {gpio := fun _ _ _ => some answer} 0 (.shot 0) 4

private def selectGate : Builder rack scope Unit :=
  Build.branch (.gpio 0) (gate.pulse 1·us) (marker.pulse 2·us) .fixed

private def chosen : List ImageReplay.Event := [⟨2,.ttl 5⟩,⟨252,.ttl 4⟩]

example : run selectGate = some ⟨⟨2,253,502⟩,chosen⟩ := by decide +kernel
example : (run selectGate).map (·.events) ≠ some [⟨3,.ttl 5⟩,⟨252,.ttl 4⟩] := by decide +kernel
example : (run selectGate).map (·.events) ≠ some (chosen ++ [⟨253,.ttl 4⟩]) := by decide +kernel
example : (run selectGate false).map (·.events) = some [⟨2,.ttl 6⟩,⟨502,.ttl 4⟩] ∧
    (run selectGate false).map (·.events) ≠ some chosen := by decide +kernel

private def pair (x y : Builder rack scope Unit) : Builder rack scope Unit := do
  par
  | x
  | y

example : run (pair gate.high marker.high) = some ⟨⟨2,3,3⟩,[⟨2,.ttl 7⟩]⟩ ∧
    run (pair gate.high marker.high) = run (pair marker.high gate.high) := by decide +kernel
example : (run (pair gate.high gate.low)).isNone ∧
    (run (pair gate.low gate.high)).isNone := by decide +kernel

private def cut : Builder rack scope Unit := do
  lag 1·us do gate.high
  Build.add (.emit (.sync (.trigger input)))
  lead 1·us do marker.high
  gate.low

private def across (wakes : List (Wake rack)) := do
  let (_,xs) ← observe cut b {} (masterLevels 0 4)
  timeline (r := rack) 0 (.shot 0) 4 wakes xs

example : across [⟨.trigger input,500,7⟩] =
    some [(0,⟨⟨2,253,253⟩,[⟨252,.ttl 5⟩]⟩),
          (1,⟨⟨757,758,758⟩,[⟨507,.ttl 7⟩,⟨757,.ttl 6⟩]⟩)] := by decide +kernel

example : (across []).isNone ∧ (across [⟨.trigger input,252,7⟩]).isNone ∧
    (across [⟨.trigger {board := 0,source := .gpio 4},500,7⟩]).isNone := by decide +kernel

private def repeated : Builder rack scope Unit := Build.loop (.counted 2) do
  gate.pulse 1·us
  wait 1·us

example : run repeated = some ⟨⟨2,753,1002⟩,chosen ++ [⟨502,.ttl 5⟩,⟨752,.ttl 4⟩]⟩ := by decide +kernel

-- A late effect, the cursor and the first safe continuation are distinct.
private def late : Builder rack scope Unit := do
  lag 2·us do gate.high
  wait 1·us

example : (observe late b {} (masterLevels 0 4)).bind (fun (_,xs) => do
    let .last x := xs | none
    return (x.region.cursor,x.region.latest,x.exit marker.pin,x.exit gate.pin)) =
    some (1·us,some 500,false,true) ∧
    (run late).map (·.timing.finish) = some 503 := by decide +kernel

example : clock (.inline 100) 0 [⟨-3,5,2⟩] = ⟨108,106,110⟩ := by decide +kernel
private def callSite : Block rack scope Unit :=
  .seq (.wait (.fixed 1·us)) (.emit (.external () 2·us {}))

private def spec : Inputs rack Unit :=
  {invoke := fun _ => some ⟨2·us,[⟨1·us,gate,true⟩]⟩}

example : (execute b spec 0 [] 0 0 callSite).map (fun x => (x.cursor,x.latest)) =
    some (3·us,some 500) ∧ (execute b {} 0 [] 0 0 callSite).isNone := by decide +kernel

-- Independent calibration fixture. Two cycles of skew, three of board
-- delay and five of channel lead must each be subtracted exactly once.
private abbrev calibrated : Rig := ⟨#[⟨.master,2,fun _ => 3⟩]⟩
private def delayed : TtlOut calibrated := {TtlOut.master (0 : BoardId calibrated) rfl 0 with lead := ⟨5⟩}

example : pinOffset ⟨⟨25⟩,delayed,true⟩ = 15 := by decide +kernel

example : (run (Build.add (.atTime (.fixed ⟨-10⟩) (.wait (.fixed 0))))).isNone ∧
    (run (Build.add (.offset true (.fixed ⟨-10⟩) (.wait (.fixed 0))))).isNone ∧
    projectMaster (r := rack) 0 (.shot 100) 4 ⟨⟨-10⟩,[]⟩ = some ⟨⟨102,102,102⟩,[]⟩ := by
  decide +kernel

example : (Region.exit (r := rack) ⟨⟨10⟩,[⟨⟨5⟩,gate,true⟩,
    ⟨⟨10⟩,{gate with lead := ⟨10⟩},false⟩]⟩ (masterLevels 0 0)).isNone := by decide +kernel

private def calibratedCut : Builder calibrated scope Unit := do
  lag 1·us do delayed.high
  Build.add (.emit (.sync (.trigger {board := 0,source := .gpio 3})))
  delayed.low

private def resumeAtTick (arrival : Nat) := do
  let (_,xs) ← observe calibratedCut b {} (masterLevels 0 4)
  timeline (r := calibrated) 0 (.shot 0) 4
    [⟨.trigger {board := 0,source := .gpio 3},arrival,7⟩] xs

example : (resumeAtTick 247).isNone ∧ resumeAtTick 248 =
    some [(0,⟨⟨2,243,248⟩,[⟨242,.ttl 5⟩]⟩),
          (1,⟨⟨265,256,265⟩,[⟨255,.ttl 4⟩]⟩)] := by decide +kernel

end Tests.SourceHistory
