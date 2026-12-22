import Tests.MachineFixture
import Pipeline.RTMQ

namespace Tests.SequenceTest
open CatSeq RTMQ.IR RTMQ.Spec

private def expose (ch : TtlOut r) (width : Duration) : Sequence r := do
  stage "expose" do
    wait 2·us
    ch.pulse width

private def explicitExposure (ch : TtlOut r) (width : Duration) : ProgramM r Unit := do
  stage "expose" do
    wait 2·us
    ch.pulse width

example (ch : TtlOut r) (width : Duration) :
    (expose ch width : ProgramM r Unit) = explicitExposure ch width := rfl

private def twice (body : Sequence r) : Sequence r := do
  body
  wait 5·us
  body

rtdef mark (pin : TtlOut r) := do
  pin.pulse 1·us

private def timed (gate marker : TtlOut r) : Sequence r LogicalPosition := do
  par
  | twice (expose gate 3·us)
  | wait 2·us
    lead 1·us do call (mark marker) ()
    lag 2·us do marker.pulse 1·us
  currentPosition

private abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩, ⟨.rwg .full,0,fun _ => 0⟩]⟩
private def fabric : BroadcastPlan rack := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
private def domain : SyncFabric rack :=
  .coordinated ⟨0,rfl,[(1,⟨.rtlink,{},0,0,20,0⟩)],65535,7,16,by decide,by decide,by decide⟩
private def gate : TtlOut rack := .rwg 1 .full rfl 0
private def marker : TtlOut rack := .master 0 rfl 8

private def reference : ProgramM rack Unit := do
  par
  | explicitExposure gate 3·us
    wait 5·us
    explicitExposure gate 3·us
  | wait 2·us
    lead 1·us do call (mark marker) ()
    lag 2·us do marker.pulse 1·us

private def logged :
    ReaderT (TtlOut rack) (WriterT (Array LogicalPosition) (ProgramM rack)) Unit := do
  tell #[← timed (← read) marker]

private def compareImages (expected actual : PointArtifact rack) : IO Unit := do
  for board in List.finRange rack.boards.size do
    let words := expected.imagesAt 0 board
    unless !words.isEmpty && actual.imagesAt 0 board == words do
      throw (IO.userError s!"Sequence image mismatch on board {board.val}")

rtdef shared (pin : TtlOut r) := do
  expose pin 3·us

example (r : Rig) : ProgramM r = Source.Builder r {schema := Template.Schema.empty} := rfl

#check_failure fun (body : Source.Build rack (Source.arguments []) String Unit) =>
  CatSeq.compile domain body

#check_failure fun (body : Source.Build rack (Source.arguments []) String Unit) =>
  Source.Builder.prepare (r := rack) (s := Template.Schema.empty) body 0 rfl

open Source in
example {s : Template.Schema} {i : BoardId rack} {entry : BoardCarry rack s}
    {before after : BoardSelection.State rack s} {op : UserOp rack {schema := s}}
    {dt : Duration} {use : ExecutionUse rack} {t : Template.Time s} {site : Nat}
    {rest : List (BoardSelection.Input rack s)} {writes : List (BoardSelection.Write i s)} :
    ¬ BoardSelection.Step i entry before rest ((.external op dt use,t),site) after writes := by
  intro step
  cases step with
  | away _ plain => exact plain op dt use rfl

private def scopedCalls : Except String Unit := do
  let s ← Template.Schema.create [⟨"f",.frequency 1·MHz,.frequency 2·MHz⟩]
  let Γ : Source.Scope := {schema := s}
  let input ← Source.Expr.parameter Γ "f" .frequency
  let f := Source.define (r := rack) "timed" [("f",.frequency)] (wait 1·us)
  let q := f.requestExpr (Γ := Γ) input
  let program : ReaderT Nat (Source.Builder rack Γ) Unit := q.invoke
  let (_,block) ← (program.run 0).run
  let .emit (.external (.invoke (.wired req) _) dt _) := block
    | throw "scoped CALL lost its event"
  unless req.site.signature.name == "timed" && dt == 1·us do throw "scoped CALL identity or time"
  let .error why := block.compile | throw "template dropped an unsupported CALL"
  unless why.contains "supported CALL contract" do throw why
  let .error cause := Source.projectBoard (0 : BoardId rack) (← block.schedule (.fixed 0) (.fixed 0)) {}
    | throw "projection ignored an unsupported CALL"
  unless cause.contains "supported CALL contract" do throw cause
  let locals : Source.Builder rack Γ Unit := do
    let dst ← wordVar 0 "register"
    dst.set 1
    let value ← dst.read
    dst.store value
  let (_,ops) ← locals.run
  let .error "leaf CALL has no local register frame" := ops.leaf
    | throw "local operation escaped leaf admission"
  let (_,localCall) ← (callInto (mark marker) () () : Source.Builder rack Γ Unit).run
  let .error "leaf CALL has no local register frame" := localCall.leaf
    | throw "local CALL escaped leaf admission"
  let fixed ← block.controlSummary (fun _ => pure ())
  unless (← fixed.fixedReturn) == 250 do throw "constant time became variable"
  let .error error := ops.compile | throw "template dropped a local operation"
  unless error.contains "local register frame" do throw error
  let nested := Source.define (r := rack) "nested" [] (call (mark marker) ())
  let .error "[nested] nested CALL requires an explicit continuation" := nested.body
    | throw "nested invocation escaped leaf admission"

private def checkShared : Except String Unit := do
  let body ← (shared gate).fixedTrace
  unless body.cursor.lower == 5·us && body.events.length == 2 do
    throw "callable helper lost its pulse"
  let s ← Template.Schema.create [⟨"delay", .duration 1·us, .duration 3·us⟩]
  let Γ : Source.Scope := {schema := s}
  let dt ← Source.Expr.parameter Γ "delay" .duration
  let action : Source.Builder rack Γ Unit := do
    Source.Builder.waitFor dt
    expose gate 3·us
  let logged : WriterT (Array (Source.Build.Position s)) (Source.Builder rack Γ) Unit := do
    liftM action
    tell #[← liftM (Source.Build.position (r := rack) (Γ := Γ) (E := UserOp rack Γ))]
  let (((), log), block) ← logged.run.run
  let summary ← block.controlSummary (fun _ => pure ())
  unless summary.time == .bounded 2000 do throw "variable duration lost its upper bound"
  let .error _ := summary.fixedReturn | throw "variable duration accepted as fixed"
  let island ← block.compile
  for t in [1·us,2·us,3·us] do
    let b ← s.bind [("delay",.duration t)]
    let trace := (island.bind b).trace
    let events ← trace.events.mapM fun (e,d) => do return ((← e.leaf).val,d)
    unless events == [(.edge gate true, t + 2·us), (.edge gate false, t + 5·us)] &&
        log.map (·.bind b) == #[⟨0, t + 5·us⟩] do throw "incorrect bound position"
  let .error "currentCursor varies over the parameter domain" :=
      (action *> currentCursor).run | throw "accepted varying source cursor"

private abbrev Stack := ReaderT (TtlOut rack)
  (WriterT (Array LogicalPosition) (ExceptT String (ProgramM rack)))

private def nested (cancel : Option Bool) : Stack Unit := do
  par
  | (← read).pulse 2·us
    tell #[← currentPosition]
    if cancel == some true then throw "left"
  | MonadTiming.check (cancel != some true) "right arm ran"
    wait 1·us
    tell #[← currentPosition]
    if cancel == some false then throw "right"

private def checkStack : Except String Unit := do
  for left in [true,false] do
    let (out,state) ← (ProgramM.lower ((nested (some left) gate).run.run) :
      CompileM rack _).run {cursor := ⟨7⟩}
    let .error msg := out | throw "typed cancellation lost"
    unless msg == (if left then "left" else "right") && state.cursor == ⟨7⟩ &&
        (state.sites 1).isEmpty do throw "cancelled fork leaked effects"
  let p : ProgramM rack _ := do
    let result ← (nested none gate).run.run
    stage "capture" do
      waitTrigger {board := 0, source := .gpio 8}
      return (result, ← currentPosition)
  let ((.ok ((),log),pos),_) ← CatSeq.compile domain p | throw "successful fork cancelled"
  unless log == #[⟨0,2·us⟩,⟨0,1·us⟩] && pos == ⟨1,0⟩ do throw "writer order or epoch"

  let cut : ProgramM rack Unit := waitTrigger {board := 0, source := .gpio 8}
  let .error "synchronization in a rigid scope" := CatSeq.compile domain (parAll [cut,wait 1·us])
    | throw "trigger accepted inside parallel arm"

  for illegal in [withLead 1·us cut, withLag 1·us cut, atTime 2·us cut] do
    let .error "synchronization in a rigid scope" := CatSeq.compile domain illegal
      | throw "elastic cut escaped a rigid timing scope"

private def checkControl : Except String Unit := do
  let arm (d : Duration) : ProgramM rack Unit := gate.pulse d
  let branching (policy : Source.JoinPolicy) : ProgramM rack Unit :=
    Source.Build.branch (.gpio 0) (arm 3·us) (arm 5·us) policy
  let (_,fixed) ← (branching .fixed).run
  let trace ← fixed.schedule (.fixed 0) (.fixed 0)
  unless trace.cursor.lower == 5·us && trace.events.length == 7 do
    throw "fixed choice mixed mutually exclusive effects or lost the common join"
  let (_,fork) ← (parAll [arm 3·us,arm 5·us]).run
  let .error "parallel writes share an endpoint" := fork.schedule (.fixed 0) (.fixed 0)
    | throw "parallel writes received branch treatment"
  let (_,path) ← (branching .path).run
  let .error "path-dependent join requires entry lowering" := path.schedule (.fixed 0) (.fixed 0)
    | throw "path join silently padded"
  for kind in [.counted 2, .whileTrue (.gpio 0), .forever] do
    let (_,loop) ← (Source.Build.loop kind (arm 3·us)).run
    let .error "runtime loop requires entry lowering" := loop.schedule (.fixed 0) (.fixed 0)
      | throw "runtime loop became linear time"

private def firstEpoch : Sequence rack := do
  par
  | gate.pulse 4·us
  | wait 2·us
    lead 1·us do marker.pulse 1·us
    lag 1·us do marker.pulse 1·us

private def acrossCut : ProgramM rack (LogicalPosition × LogicalPosition) := do
  stage "two epochs" do
    firstEpoch
    let before ← currentPosition
    waitTrigger {board := 0, source := .gpio 8}
    atTime 1·us do gate.pulse 1·us
    return (before, ← currentPosition)

private def indexedCut : CompileM rack Unit := do
  CompileM.withLabel "two epochs" do
    ProgramM.lower firstEpoch
    CompileM.waitForCut (.trigger {board := 0, source := .gpio 8})
    ProgramM.lower <| atTime 1·us do gate.pulse 1·us

open RTMQ.Lowering RTMQ.Lowering.RTProgramCompiler

private def triggerCycle := 2000

private def entries (markOwned : Word) : BoardStates rack
  | ⟨0,_⟩ => {ext := {board := {
    ttl := 1, dio := #v[255,0,1,0],
    extTtlIn := fun t => if t == triggerCycle then 1 else 0}}}
  -- RWG IO0 belongs to TTL for this shot. IO1..3 remain marks.
  | ⟨1,_⟩ => {ext := {board := {markOwned}}}

private def request (a : PointArtifact rack) (marks : Word := 14) : ShotRequest a 0 Nat where
  entries := entries marks
  initial := ⟨2,0,fun i => observeIsland _ (entries marks i).ext.board,0⟩
  io := {
    islandStart := fun t _ => t
    finishIsland := Nat.add
    -- Expected first cycle after GPIO wake and this fabric's steady barrier.
    trigger := fun _ s => some {s with externalState := triggerCycle + 32}
    barrier := fun _ _ s => some s
    call := fun _ _ _ => none }
  inputs := {trigger := fun _ _ _ => some (triggerCycle,0,0), call := fun _ _ _ => none}

-- Source timings relative to startup and the fresh origin after the GPIO cut.
private def expectedCut : Observation.Oracle rack (LogicalPosition × LogicalPosition) :=
  fun _ _ i =>
    let wake : List RTMQ.Lowering.ShotHistory.Item := [.gpio triggerCycle 0 0,.broadcast]
    let next := triggerCycle + 32
    if i == 0 then
      some ([.effect ⟨252,.ttl 257⟩,.effect ⟨502,.ttl 1⟩,.effect ⟨752,.ttl 257⟩,
        .effect ⟨1002,.ttl 1⟩] ++ wake ++ [.broadcast])
    else
      some ([.effect ⟨2,.ttl 1⟩,.effect ⟨1002,.ttl 0⟩] ++ wake ++
        [.effect ⟨next+250,.ttl 1⟩,.effect ⟨next+500,.ttl 0⟩,.broadcast])

private def checkCut : IO Unit := do
  match ok : compileWithResult fabric acrossCut with
  | .error e => throw (IO.userError e)
  | .ok (positions,a) =>
    unless positions == (⟨0,4·us⟩,⟨1,2·us⟩) do throw (IO.userError "epoch cursor drift")
    compareImages (← IO.ofExcept (Tests.MachineFixture.image fabric indexedCut)) a
    let (actual,artifact) ← IO.ofExcept (CatSeq.compile domain acrossCut)
    unless actual == positions do throw (IO.userError "domain result drift")
    for i in domain.members.attach do
      unless artifact.image i == a.imagesAt 0 i.val do throw (IO.userError "cut image drift")
    let q := request a
    let history := Observation.checkHistory acrossCut q expectedCut
    if valid : history.isSome then
      have _ := Observation.compilePoint_refined ok valid
      pure ()
    else throw (IO.userError "two-epoch histories disagree")
    unless (request a 15).certify.isNone do throw (IO.userError "accepted mark-owned IO0")
    let absent := {q with inputs.trigger := fun _ _ _ => none}
    unless (Observation.checkHistory acrossCut absent expectedCut).isNone do throw (IO.userError "accepted missing trigger evidence")

def check : IO Unit := do
  checkCut
  IO.ofExcept checkControl
  IO.ofExcept scopedCalls
  IO.ofExcept checkShared
  IO.ofExcept checkStack
  let expected ← IO.ofExcept (compileSeqLinked fabric (reference))
  let (pos, point) ← IO.ofExcept (CatSeq.compile domain (timed gate marker))
  let (((), log), recorded) ← IO.ofExcept (CatSeq.compile domain (logged gate).run)
  unless pos == ⟨0, 15·us⟩ && log == #[pos] do
    throw (IO.userError "Sequence lost the parallel join position or writer output")
  for i in domain.members.attach do
    let words := expected.imagesAt 0 i.val
    unless !words.isEmpty && point.image i == words && recorded.image i == words do
      throw (IO.userError "domain image drift")

  let s ← IO.ofExcept (Template.Schema.create [⟨"delay",.duration 2·us,.duration 12·us⟩])
  let w ← IO.ofExcept (Source.Expr.parameter {schema:=s} "delay" .duration)
  let varying : Source.Builder rack {schema:=s} LogicalPosition := do
    Source.Builder.waitFor w
    currentPosition
  let .error "currentCursor varies over the parameter domain" := varying.run
    | throw (IO.userError "accepted a varying timestamp")
  let crossing : Source.Builder rack {schema:=s} Unit := do
    par
    | Source.Builder.waitFor w
    | expose gate 3·us
  unless (Source.Builder.prepare crossing 0 rfl).isOk == false do
    throw (IO.userError "accepted crossing branch cursors")
  let family : ProgramM rack Unit := do
    wait 7·us
    expose gate 4·us
  let original : CompileM rack Unit := do
    CompileM.Core.wait 7·us
    CompileM.withLabel "expose" do
      CompileM.Core.wait 2·us
      CompileM.setTtl gate true
      CompileM.Core.wait 4·us
      CompileM.setTtl gate false
  compareImages (← IO.ofExcept (Tests.MachineFixture.image fabric original))
    (← IO.ofExcept (compileSeqLinked fabric family))

end Tests.SequenceTest
