import RTMQ.Controller.Recovery

namespace Tests.Recovery
open RTMQ.IR RTMQ.Spec RTMQ.Controller RTMQ.Controller.Recovery

private abbrev master : BoardDescriptor := ⟨.master,0,fun _ => 0⟩
private abbrev rig : Rig := ⟨#[master,master]⟩
private def abi : Protocol := {
  command := 1, args := 2, status := 3, decision := 4, state := 6, stopTag := 7,
  capacity := 8, capacityFits := by decide}

/-- A non-idle TTL can be cleared from a known time and stack boundary. -/
private def plan : Plan rig where
  fabric := .coordinated ⟨0,rfl,[(1,⟨.rtlink,{},0,0,20,0⟩)],65535,7,16,by decide,by decide,by decide⟩
  idle := {board := fun _ => {pins := ⟨256,0⟩}}
  accepts := fun _ s => s.wallClock ≥ 10
  image := fun _ => #[encode (.amk ttlAddr (.xp 1 4) (.reg 0) .next)]

private def sample (ttl : Word) (time := 20) : Snapshot rig
  | ⟨0,_⟩ | ⟨1,_⟩ => {wallClock := time, fetchAt := time, ext := {board := {ttl}}}

private def all (stage : Stage) (g := 8) : List (Receipt rig) :=
  [⟨0,g,stage,true⟩,⟨1,g,stage,true⟩]

private def tick := step (p := plan) abi 2
private def locked : State plan → Bool
  | .fault _ .externalResetRequired => true
  | _ => false
private def sparse : Except String Unit := do
  let onlyMaster : Plan rig := {plan with
    fabric := .single 0}
  let snapshot : Snapshot rig := fun i =>
    if i == 0 then sample 0 20 i else {sample 256 20 i with holdAt := some 10}
  let tick := step (p := onlyMaster) abi 2
  let ready : List (Receipt rig) := [⟨0,8,.quiesced,true⟩]
  let done : List (Receipt rig) := [⟨0,8,.restored,true⟩]
  for (en,flags) in [(2#32,0#32),(0,2)] do
    let bad : Snapshot rig := fun i => {snapshot i with excEnable := en, excFlags := flags}
    let .fault _ .externalResetRequired := tick (.quiescing 8) (.ready ready bad)
      | throw "EXC at recovery"
  let entry := tick (.quiescing 8) (.ready ready snapshot)
  let .restoring 8 := entry | throw "inactive board blocked recovery"
  let .active 8 _ none := tick entry (.commit done snapshot) | throw "inactive board blocked commit"
  for rs in [[], all .restored] do
    let .fault _ .externalResetRequired := tick entry (.commit rs snapshot)
      | throw "accepted incomplete or extra receipts"
  let .fault _ .externalResetRequired := tick entry (.commit done (sample 256))
    | throw "accepted dirty participant"


def check : Except String Unit := do
  sparse
  let running : State plan := .active 7 ⟨{serial := 9},.running ⟨0,3⟩ [⟨0,by decide⟩]⟩ (some 42)
  let fault := tick running (.failure .recoverable)
  let .fault 7 .recoverable := tick fault (.control 7 .resume) | throw "warm resume escaped fault"
  let pending := tick fault .recover
  let .quiescing 8 := pending | throw "expected a fresh generation"
  let dirty := sample 256
  let idle := sample 0
  if plan.allIdle dirty then throw "test must start outside idle"
  let ready := all .quiesced
  let done := all .restored
  for rs in [ready.tail,all .quiesced 7,ready ++ [⟨0,8,.quiesced,false⟩],done] do
    unless locked (tick pending (.ready rs dirty)) do throw "bad quiescence evidence"
  unless locked (tick pending (.ready ready (sample 256 0))) do throw "inadmissible entry"
  let halted : Snapshot rig := fun i => {dirty i with holdAt := some 20}
  unless locked (tick pending (.ready ready halted)) do throw "halted board"
  let wrong := {plan with image := fun _ => #[encode (.nop .next)]}
  if wrong.admissible dirty then throw "failed recovery image predicted success"
  let restoring := tick pending (.ready ready dirty)
  let .restoring 8 := restoring | throw "did not authorize the precompiled clear"
  for rs in [done.tail,all .restored 7,done ++ [⟨1,8,.restored,true⟩],
      [⟨0,8,.restored,true⟩,⟨1,8,.restored,false⟩],ready] do
    unless locked (tick restoring (.commit rs idle)) do throw "bad exit evidence"
  unless locked (tick restoring (.commit done dirty)) && locked (tick restoring .timeout) do
    throw "missing or dirty physical exit"
  let clean := tick restoring (.commit done idle)
  let .active 8 ⟨session,.standby⟩ none := clean | throw "failed standby commit"
  unless session == {} do throw "inherited session"
  let .active 8 ⟨_,.standby⟩ none := tick clean (.control 7 (.request ⟨1,0,3,1⟩))
    | throw "stale command restarted the shot"
  let stuck := tick (tick running (.control 7 .returned)) (.control 7 .timeout)
  unless locked (tick stuck .recover) do throw "completion timeout was warm-recoverable"
  let reset := tick stuck .externalReset
  unless locked (tick reset (.commit done idle)) do throw "reused ordinary recovery receipt"
  let .active 8 ⟨_,.standby⟩ none := tick reset (.commit (all .reinitialized) idle)
    | throw "external reinitialization did not establish standby"

end Tests.Recovery
