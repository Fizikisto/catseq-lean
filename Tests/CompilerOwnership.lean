import Tests.Entry.Fixture
import CatSeq.DSL.Buffer
import Tests.Receiver

/-! Permanent regressions for ADR 24. The Flex times come from fetched instructions, independently of
the source duration and the receiver placement calculations. -/

namespace Tests.CompilerOwnership
open CatSeq RTMQ.IR Deployment

private def axis (lane : Fin 16) : DA8Out rack := ⟨2,lane,rfl⟩

private def commit : Source.Build rack Γ E Unit :=
  DA8Out.commitAfter 50·us [(axis 0,.lit 10),(axis 1,.lit 11),(axis 2,.lit 12)]

rtdef once := do
  commit

rtdef setMark := do
  marker.high
  wait 5·us

private def cursor (p : ProgramM rack Unit) : Except String Int := do
  let (t,_) ← (do p; currentCursor : ProgramM rack Duration).run
  return t.cycles

rtdef nestedClock := do
  (wait 3·us : Source.Builder rack (Source.arguments []) Unit)
  stage "nested" do
    wait 2·us
    at 5·us do wait 1·us
    lead 1·us do wait 3·us
    lag 4·us do wait 2·us
  forRT 3 (wait 1·us) (some 2·us)

private def clocks : Except String Unit := do
  let tooLong : List (ProgramM rack Unit) :=
    [wait 60·us, (do (axis 0).load (.lit 1); wait 60·us),
     (do DA8Out.commitAfter 25·us [(axis 0,.lit 1)]; wait 40·us)]
  for body in tooLong do
    let over := forRT 2 body (some 50·us)
    if (Tests.installed over 2).isOk || (cursor over).isOk then throw "truncated loop body"
  let anchored : ProgramM rack Unit := do
    wait 2·us
    at 5·us do wait 1·us
  let (_,block) ← anchored.run
  unless (← cursor anchored) == 1500 do throw "stage-relative anchor moved"
  unless (← (← block.controlSummary CatSeq.Entry.checkEffect).fixedReturn) == 1500 do
    throw "stage anchor differs in the driver contract"
  unless (← cursor (forRT 3 commit (some 50·us))) == 37500 do throw "fixed loop cursor"
  unless (← nestedClock.duration) == 15·us do throw "nested CALL clock"
  unless (← cursor (wait 1·us *> call nestedClock ())) == 4000 do throw "caller clock"
  unless (← cursor (wait 1·us *> forRT 0 commit *> wait 1·us)) == 500 do throw "zero trips"
  unless (← cursor (forRT 1000000 (wait 1·us))) == 250000000 do throw "counted clock"
  let staged : ProgramM rack Unit := stage "iteration" do at 2·us do wait 1·us
  unless (← cursor (forRT 2 staged)) == 1500 do throw "iteration-local origin"
  let edge : TrigIn rack := {board := 2, source := .gpio 0}
  unless (← cursor (forRT 3 commit *> edge.rising.await *> wait 1·us)) == 250 do
    throw "clock did not restart at cut"
  let bounded : ProgramM rack Unit := ifRT (.gpio 2) (wait 1·us) (wait 2·us) .path
  let (_,path) ← (wait 1·us *> bounded).run
  unless (← path.controlSummary CatSeq.Entry.checkEffect).time == .bounded 750 do
    throw "lost path bound"
  for bad in [bounded,foreverRT (wait 1·us),forRT 2 edge.rising.await,
      forRT 2 commit (some 49·us),forRT 2 anchored,
      (do wait 3·us; at 2·us do wait 1·us)] do
    if (cursor bad).isOk then throw "accepted an invalid or uncertain cursor"
  let inside : ProgramM rack Unit := forRT 2 (do discard currentCursor)
  if inside.run.isOk then throw "invented an iteration number"

private def periodicCalls : Except String Unit := do
  let callMark : ProgramM rack Unit := call setMark ()
  let batch := forRT 3 callMark (some 7·us)
  let (_,raw) ← batch.run
  let .loop (.counted 3) (some period) header (.emit (.external op d use)) := raw
    | throw "DSL lost the source loop"
  let (_,compiled) ← batch.planned
  let .emit (.external (.invoke (.periods f 3 dt) _) span actual) := compiled
    | throw "missing periodic realization"
  unless f.name == setMark.name && dt == period && d == 5·us && span == 21·us &&
      actual == use && !use.effects.isEmpty do throw "periodic CALL contract"
  let (_,zero) ← (forRT 0 callMark (some 7·us)).planned
  let .emit (.external (.invoke (.periods _ 0 _) _) ticks resources) := zero
    | throw "missing zero-trip realization"
  unless ticks == 0 && resources == {} do throw "zero-trip CALL claims resources"
  unless (← cursor (parAll [wait 20·us,batch])) == (21·us).cycles do
    throw "position query missed the periodic fork maximum"
  let atOffset : ProgramM rack Unit := do
    wait 5·us
    lead 4·us do batch
  unless (← cursor atOffset) == (5·us).cycles do throw "periodic lead moved the parent"
  let asProgram (x : Source.UserBlock rack (Source.arguments [])) : ProgramM rack Unit :=
    Source.Build.add x
  for bad in [compiled, .emit (.external op 0 use), .emit (.external op d {}),
      .loop (.counted 3) (some period) header (.emit (.external op d {})),
      .loop (.counted 3) (some period) header (.emit (.external op 0 use)),
      .loop (.counted 3) (some period) header (.emit (.external op ⟨-1⟩ use)),
      .loop (.counted 0) (some period) header (.emit (.external op d {})),
      .loop (.counted 0) (some period) header (.emit (.external op 0 use)),
      .loop (.counted 3) (some period) (.wait (.fixed 1·us)) (.emit (.external op d use))] do
    if (asProgram bad).planned.isOk then throw "forged CALL or unexpected loop header"
    if (cursor (parAll [wait 1·us,asProgram bad])).isOk then
      throw "query accepted malformed CALL in rigid scope"
  for nested in [batch,asProgram compiled,forRT 0 callMark (some 7·us)] do
    let fn : Source.Callable rack [] [] := Source.define "nested" [] nested
    if fn.body.isOk then throw "nested periodic CALL passed leaf admission"
  let invalid : ProgramM rack Unit := parAll [wait 20·us,forRT 3 (wait 10·us)]
  let skipped : ProgramM rack Unit := do
    wait 5·us
    lead 4·us do forRT 0 (whileRT (.gpio 0) (wait 1·us))
  let ordinary : ProgramM rack Unit := parAll [wait 20·us,forRT 3 (marker.pulse 2·us) (some 7·us)]
  for bad in [invalid,skipped,ordinary] do
    if (cursor bad).isOk then throw "position bypassed rigid loop rejection"
  let inside : ProgramM rack Unit := do
    wait 10·us
    lead 4·us do
      forRT 3 (wait 2·us)
      discard currentCursor
  if inside.run.isOk then throw "position escaped a rigid offset"
  let erased := MonadTiming.par2 (invalid *> currentCursor) (pure ()) (fun _ => some ()) (fun _ => none)
  if erased.planned.isOk then throw "cancellation erased invalid position"
  if (forRT 3 callMark (some 4·us)).planned.isOk then throw "period below CALL duration"
  let (_,plain) ← (forRT 3 callMark).planned
  unless plain matches .loop _ none .. do throw "unrequested periodic service"

private def occurrenceScopes : Except String Unit := do
  let pulse : Source.MasterPulse rack := ⟨`Lab.gate,0,rfl,8,10,100,124⟩
  let width : ProgramM rack Unit :=
    pulse.callFor ⟨"width",.duration 400·ns,.duration 1·us⟩ (.lit 400·ns)
  for i in [(0 : BoardId rack),2] do
    let .error "imported width service requires a template caller" := Tests.installed width i
      | throw "cold local entry bypassed width admission"
    let framed : ProgramM rack Unit := do
      let counter ← wordVar i "counter"
      counter.set 1
      width
    let .error "imported width service requires a template caller" :=
        CatSeq.compile (.single i) framed
      | throw "live frame bypassed width admission"
  let located : ProgramM rack Unit := Source.Build.scope (.located ⟨"scope",11,23⟩) do
    stage "inner" do discard (wordVar 0 "n")
  let (_,body) ← located.planned
  let segment ← Source.ControlIR.timed body
  for action in [ProgramM.lower located,ProgramM.emitPrimary segment (fun _ => none)] do
    let .error e := action.elaborateForLink (master := some 0) | throw "missing local frame"
    unless e.contains "scope:11-23: [inner @ cursor=0] local operation requires an entry" do
      throw s!"lost source scope in rigid projection: {e}"
  let nested : ProgramM rack Unit := do
    par
    | wait 3·us
    | do
      wait 4·us
      let edge : TrigIn rack := {board := 0, source := .gpio 0}
      edge.rising.await
  let (_,fork) ← nested.planned
  let .error reason := Source.ControlIR.timed fork | throw "cut escaped a fork"
  unless reason == "synchronization in a rigid scope" do throw reason

private def scratch : Source.Buffer rack .mutable 2 := ⟨2,31⟩

rtdef storeFirst := do
  scratch.store 0 (.lit 99)

private def conflicts : Except String Unit := do
  let inlineWrite : ProgramM rack Unit := do marker.high; wait 5·us
  let invoked : ProgramM rack Unit := call setMark ()
  let together (p : ProgramM rack Unit) := parAll [p,marker.low]
  let fab ← fabric
  let conflict := "parallel writes share an endpoint"
  for p in [inlineWrite,invoked] do
    discard (CatSeq.compile fab (wait 50·us *> p))
    match CatSeq.compile fab (wait 50·us *> together p) with
    | .error e => unless e == conflict do throw e
    | .ok _ => throw "parallel write admitted"
  for p in [inlineWrite,invoked] do
    let .error e := cursor (together p) | throw "missing source conflict"
    unless e == conflict do throw e
  -- A conflict hidden below structured control must fail the same
  -- admission check, even without a rigid schedule for the whole program.
  let nested := forRT 2 (stage "nested" (together (callInto setMark () ())))
  let (_,body) ← nested.run
  let .error msg := body.controlSummary CatSeq.Entry.checkEffect
    | throw "structured admission missed a nested conflict"
  unless msg == "[nested] " ++ conflict do throw msg
  for count in [0,2] do
    let (_,loop) ← (forRT count invoked).run
    let (_,other) ← (marker.low : ProgramM rack Unit).run
    let disjoint := Source.Block.checkEffects (Source.ExecutionUse.region loop).effects
      (Source.ExecutionUse.region other).effects
    unless disjoint.isOk == (count == 0) do throw "wrong counted effects"
  let .error overlap := cursor (parAll [commit,callInto once () ()])
    | throw "CALL lost DA8 writes"
  unless overlap == "parallel loads share a DA8 output" do throw overlap
  let stores (i : Fin 2) := cursor (parAll [callInto storeFirst () (),scratch.store i (.lit 1)])
  discard (stores 1)
  if (stores 0).isOk then throw "CALL lost buffer extent"
  let send : Source.Event rack (Source.arguments []) :=
    .publish 1 ⟨2,3⟩ (.lit 1) (.lit 2)
  let use := Source.ExecutionUse.event send
  unless use.boards == [1] && use.deliveries == [2] do throw "delivery became execution"
  if (Source.Block.checkEffects use.effects use.effects).isOk then throw "lost mailbox write"

private def replay (p : ProgramM rack Unit) (duration : Nat) (ticks : Array Nat) :
    Except String Unit := do
  let driver ← installed p 2
  let final ← ClockData.untilHold driver.image.words Tests.Flex.entry
  let observed := (Receiver.latches final).map Prod.fst
  unless driver.contract.time == .fixed duration && observed == ticks do
    throw s!"unexpected source duration or Flex bank-2 latches {observed}"

def check : Except String Unit := do
  clocks
  periodicCalls
  occurrenceScopes
  conflicts
  let step : ProgramM rack Unit := commit
  let invoke : ProgramM rack Unit := callInto once () ()
  replay (step *> step *> step) 37500 #[12500,25000,37500]
  replay (forRT 3 step) 37500 #[12502,25039,37576]
  replay (forRT 3 step *> step) 50000 #[12502,25039,37576,50113]
  let (_,single) ← invoke.run
  let .emit (.external (.invoke (.register ..) _) duration _) := single | throw "CALL not atomic"
  unless duration == 50·us do throw "missing CALL duration"
  for p in [(invoke *> wait 0) *> step,invoke *> (wait 0 *> step)] do
    unless (← cursor p) == 25000 do throw "reassociation moved CALL"
    replay p 25000 #[12515,25000]
  if (installed (invoke *> wait 4·ns) 2).isOk then throw "lost explicit CALL deadline"
  for localOp in [invoke,call once ()] do
    for arms in [[localOp,wait 60·us],[wait 60·us,localOp]] do
      replay (parAll arms *> step) 27500 #[12515,27500]
    let (_,auto) ← CatSeq.compile (.single (2 : BoardId rack)) (parAll [localOp,wait 60·us])
    let .control _ := auto.info | throw "expected local Flex driver"
    if (installed (parAll [localOp,wait (50·us + 4·ns)]) 2).isOk then
      throw "parallel join hid CALL tail"
  replay (invoke *> step) 25000 #[12515,25000]
  replay (step *> invoke) 25000 #[12500,25038]
  replay (forRT 0 step (some 50·us)) 0 #[]
  replay (forRT 1 step (some 50·us)) 12500 #[12502]
  let repeated := forRT 3 step (some 50·us)
  replay repeated 37500 #[12502,25002,37502]
  replay (repeated *> step) 50000 #[12502,25002,37502,50002]
  if (installed (repeated *> wait 4·ns) 2).isOk then throw "unpaid final tail"

end Tests.CompilerOwnership
