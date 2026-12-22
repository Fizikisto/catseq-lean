import Tests.MachineFixture
import Examples.ClosedLoop
import Conversion.CatSeqToRTMQ.Indexed.Pulses
import Pipeline.RTMQ.Inspect

namespace Tests.FrontendV41
open RTMQ.Spec RTMQ.IR CatSeq RTMQ.Lowering
open Pulses
private abbrev caps : RwgCaps := ⟨4,3⟩
private abbrev rig := Examples.ClosedLoop.pair (.rwg caps)
private abbrev Program := CompileM rig
private def ch (i : Fin 4 := 0) : RfChan rig :=
  {board := 1, caps, kindEq := rfl, sbg := ⟨i.val,by omega⟩, toneOk := by have := i.isLt; simp; omega, markPin := some 3}
private def ttl (p : Fin 32) : TtlOut rig := .master 0 rfl p
private def tone : Program Unit := CompileM.setTone (ch 0) (.mhz 1) (.permille 100) (.deg 0)
private def initial : BoardId rig → IslandObservation
  | ⟨0,_⟩ => observeIsland .master {}
  | ⟨1,_⟩ => observeIsland (.rwg caps) {}
private def timeline (p : Program α) := do
  let (_,k,_) ← p.runRTProgram
  let .island m := k | throw "expected one island"
  inspectIsland m 0 initial
private def simultaneous : Program Unit := do
  CompileM.setTtl (ttl 0) true
  CompileM.setTtl (.rwg 1 caps rfl 0) true
  CompileM.setTtl (ttl 1) true
private def digitalOk := (timeline simultaneous).toOption.any fun t =>
  t.events.map (fun (i,e) => (i,e.cycle,e.addr,e.mask,e.value)) ==
    [(0,0,ttlAddr,3,3),(1,0,ttlAddr,1,1)]
private def ramp (d : Duration) : Program Unit := CompileM.rampTo (ch 0) (.mhz 2) (.permille 125) d
private def initialized (act : Program α) : Program α := CompileM.Core.withLead (512·ns) tone *> act
private def cursorOk := (initialized (ramp (.us 10) *> CompileM.currentAnchor)).runRTProgram.toOption.any
  fun (t,_,_) => t == ⟨2500⟩
theorem exactAnchors : digitalOk ∧ cursorOk := by decide +kernel

private def rejects (act : Program Unit) := !((CompileM.withLabel "test" act).runRTProgram (master := some 0)).isOk
private def conflicts := [tone *> tone,tone *> CompileM.Core.wait (.ns 20) *> tone,
  tone *> CompileM.Core.wait (.mk 15) *> tone,CompileM.setTtl (ttl 0) true *> CompileM.setTtl (ttl 0) false].all rejects
theorem conflictsFailClosed : conflicts := by decide +kernel

private def background := initialized <| CompileM.withBackground (ramp (.us 100))
  (CompileM.Core.wait (.us 20) *> ProgramM.lower ((ttl 0).pulse (.us 5)))
private def times (t : Timeline) (board : Nat) := t.events.filterMap fun (i,e) =>
  if i == board then some e.cycle else none
private def backgroundOk := (timeline background).toOption.any fun t => match times t 1 with
  | [_,origin,stop] => times t 0 == [origin+5000,origin+6250] && stop == origin+25000
  | _ => false
private def preOpen : Program Unit := do
  CompileM.Core.withLead (.ns 200) (CompileM.setTtl (ttl 1) true)
  CompileM.setTtl (ttl 0) true
private def preOpenOk := (timeline preOpen).toOption.any fun t => times t 0 == [0,50]

private def rigidOk :=
  [CompileM.setTtl (ttl 0) false, CompileM.resyncBarrier .steady,
   CompileM.waitForCut (.trigger { board := 0, source := .gpio 8 }), CompileM.masterCall 0,
   CompileM.constBranch (pure ()) (pure ()), CompileM.repeatUntil 1 (pure ())].all fun p =>
    rejects (CompileM.withBackground p (CompileM.setTtl (ttl 0) true))

theorem parallelWindows : backgroundOk ∧ preOpenOk ∧ rigidOk := by decide +kernel

private def batch : Program Unit := Rwg.setMultiTone <| (List.finRange 4).map fun i =>
  (ch i,⟨.mhz (i.val+1),.permille 100,.deg 0⟩)
private def counts (p : Program Unit) (stages commits : Nat) := (timeline p).toOption.any fun t =>
  t.stages.length == stages && (t.events.countP fun (_,e) => e.addr == sbgAddr) == commits
private def segments : Program Unit := Rwg.piecewiseRamp (ch 0)
  [⟨.mhz 3,.permille 150,.us 10,true⟩,⟨.mhz 2,.permille 120,.us 20,false⟩]
private def curvesOk := counts batch 4 1 && counts (initialized segments) 4 4 &&
  counts (initialized (Rwg.smoothRampTo (ch 0) (.mhz 2) (.permille 150) (.us 10))) 3 3
theorem rampCommits : curvesOk := by decide +kernel

private def arithmetic : Except String (RTFunc .master) := SubM.build 1 do
  let gpio ← SubM.readGpioInput
  let product ← SubM.mulLo gpio (.literal 3)
  SubM.ret [← SubM.div product (← SubM.param 0)]
private def checkedCost : Option Nat := do
  let lib ← compileRTFunc #[← arithmetic.toOption] 0 0 0
  let body ← (← lib.functions[0]?).isoBody?
  let _ ← checkRegAlloc body.words ({ext := {board := {}}} : NodeState MasterExt)
  return body.cycles
private def isoCalls : Program (CompileM.Subroutine rig) := do
  let fn ← CompileM.defSubroutine 0 (← liftM arithmetic)
  CompileM.runIsoSubroutine fn [0]
  CompileM.Core.wait (.mk 2)
  CompileM.runIsoSubroutine fn [3]
  return fn
private def calls : Program Unit := do
  let fn ← isoCalls
  CompileM.resyncBarrier .initial
  CompileM.masterCall fn.id [3]
private def replay (p : Program α) (i : BoardId rig) (s : IslandChecker.State rig.boards[i].kind) := do
  let (_, .island m, env) ← p.runRTProgram.toOption | none
  let cfg := env i
  let plan ← IslandScheduler.prepare .loopFixed3Word m i cfg.functions cfg.entryStk cfg.callerWidth
  let ⟨_,run⟩ ← IslandChecker.check plan 0 s
  return run.exit.wallClock
theorem emittedIslandTiming :
    replay isoCalls 0 {ext := {board := {}}} = some 160 ∧
    replay simultaneous 0 {ext := {board := {}}} = some 1 ∧
    replay simultaneous 1 {ext := {board := {markOwned := 14}}} = some 1 := by decide +kernel

private def fab := Examples.ClosedLoop.fabric (.rwg caps) ⟨.rtlink,{},0,0,20,0⟩
private def callsOk := (Tests.MachineFixture.image fab calls).toOption.any fun b =>
  let targets := ((b.imagesAt 0 0).toList.filter (fun (w : Word) => w >>> 20 == 11)).map (·.extractLsb' 0 20)
  targets.length == 3 && targets.eraseDups.length == 1
private def zeroRejected := match SubM.build (k := .master) 1 (do
    let a ← SubM.param 0
    SubM.ret [← SubM.div a (← SubM.constImm 0)]) with
  | .error "division by zero" => true
  | _ => false
theorem checkedSubroutine : checkedCost = some 58 ∧ callsOk ∧ zeroRejected := by decide +kernel

private def decodedCommits (p : Program Unit) := (Tests.MachineFixture.image fab p).toOption.map fun b =>
  (b.imagesAt 0 1).toList.countP fun w => match decode w with
    | some (.amk addr ..) => addr == sbgAddr
    | _ => false
theorem batchMachineWords : decodedCommits batch = some 1 ∧
    decodedCommits (Rwg.gatedPulse (ch 0) (.mhz 1) (.permille 100) (.deg 0) (.ns 0) (.us 1) (.ns 0)) = some 2 :=
  by decide +kernel

private def sourceIO : PeripheralSemantics .master Nat where
  step op n := match op with
    | .ttlRead => some (n,some 12)
    | .ttlWrite .. => some (n+1,none)
    | _ => none
private def cfg : Except String (RTFunc .master) := SubM.build 1 do
  let a ← SubM.param 0
  SubM.ifNonZero a (SubM.countLoop 3 (SubM.emitOp (.ttlWrite 1 1))) (pure ())
  SubM.ret [a]
private def reference (fn : Except String (RTFunc .master)) (arg : Word) := do
  runReference #[← fn.toOption] sourceIO 0 32 [arg] 0
theorem divisorAndLoopSemantics :
    reference arithmetic 0 = some (0,[36]) ∧ reference arithmetic 4 = some (0,[9]) ∧
    reference cfg 0 = some (0,[0]) ∧ reference cfg 7 = some (3,[7]) ∧
    (Tests.MachineFixture.image fab (do
      let fn ← CompileM.defSubroutine 0 (← liftM cfg) [(ttl 0).endpoint]
      CompileM.resyncBarrier .initial
      CompileM.masterCall fn.id [7])).isOk := by decide +kernel

private def shadowCheck (touch : Bool) : Program Unit := do
  CompileM.setTtl (ttl 0) true
  CompileM.setTone (ch 0) (.mhz 1) (.permille 100) (.deg 0) (some true)
  CompileM.Core.wait (.mk 128)
  let fn ← Tests.MachineFixture.subroutine 0 0 (SubM.ret []) (if touch then [(ttl 0).endpoint] else [])
  CompileM.runIsoSubroutine fn
  CompileM.updateTone (ch 0) {freq? := some (-1·kHz)}
  CompileM.assertTtl (ttl 0) true
theorem declaredClobbers : (shadowCheck false).runRTProgram.isOk ∧ !(shadowCheck true).runRTProgram.isOk := by decide +kernel

private def exportsOk := (timeline preOpen).toOption.any fun t =>
  let v := renderVcd t
  v.contains "$timescale 1ps $end" && v.contains "#200000\n" &&
    (renderTimelineJson t).compress.contains "\"ps\":200000"
theorem waveformMarkers : (timeline preOpen).toOption.map renderVcd = some (String.intercalate "\n"
    ["$timescale 1ps $end","$scope module board_0 $end","$var wire 32 b0_reg24 b0_reg24 $end",
     "$upscope $end","$enddefinitions $end","#0","b00000000000000000000000000000010 b0_reg24",
     "#200000","b00000000000000000000000000000011 b0_reg24",""]) := by decide +kernel

def check : IO Unit := do
  for (name,ok) in [("anchors",digitalOk && cursorOk),("conflicts",conflicts),
      ("parallel",backgroundOk && preOpenOk && rigidOk),("ramps",curvesOk),
      ("subroutine",checkedCost.isSome && callsOk && zeroRejected),("waveform",exportsOk)] do
    unless ok do throw (IO.userError s!"frontend check failed: {name}")
  let invalid := CompileM.withLabel "outer" (CompileM.withLabel "inner" (tone *> CompileM.Core.wait (.ns 20) *> tone))
  let .error msg := invalid.runRTProgram
    | throw (IO.userError "missing scheduling error")
  unless msg.contains "[outer @ cursor=" && msg.contains "[inner @ cursor=" do throw (IO.userError msg)
  let .error linked := Tests.MachineFixture.image fab invalid
    | throw (IO.userError "missing link placement error")
  unless linked == msg do throw (IO.userError linked)
  let .ok t := timeline preOpen | throw (IO.userError "missing timeline")
  IO.FS.withTempDir fun dir => do
    exportVcd t (dir / "trace.vcd")
    exportTimelineJson t (dir / "trace.json")
    unless (← IO.FS.readFile (dir / "trace.vcd")) == renderVcd t &&
        (Lean.Json.parse (← IO.FS.readFile (dir / "trace.json"))).toOption == some (renderTimelineJson t) do
      throw (IO.userError "timeline file mismatch")

private def nestedTime (param : Nat) : CompileM rig Anchor := do
  CompileM.Core.wait ⟨2 * param - (4 : Int)⟩
  CompileM.withLabel "outer" do
    CompileM.Core.wait ⟨3⟩
    CompileM.withLabel "inner" do
      CompileM.Core.atTime (Duration.mk 5) do
        CompileM.Core.wait ⟨1⟩
    CompileM.Core.atTime (Duration.mk 10) do
      CompileM.Core.withLead (Duration.mk 4) do
        CompileM.setTtl (ttl 0) true
  CompileM.currentAnchor

-- Outer starts at 2*p+16, inner finishes at 2*p+25. The lead writes at
-- 2*p+22, while the enclosing at leaves the cursor at 2*p+26.
example : (do
    let (a, s) ← (nestedTime 2).run {cursor := ⟨20⟩, stageOrigin := ⟨7⟩}
    pure (a, s.stageOrigin, s.label, s.pinned, s.rigid, (s.sites 0).map Pending.due)) =
    .ok (⟨30⟩, ⟨7⟩, "", false, false, [⟨26⟩]) := by rfl

example : ((CompileM.withLabel "outer" (CompileM.withLabel "inner" (modify fun s => {s with epoch := s.epoch + 1})) :
    CompileM rig Unit).run {stageOrigin := ⟨7⟩, cursor := ⟨20⟩}).toOption.map
    (fun p => p.2.stageOrigin) = some {} := by rfl

-- At p = 2 this target fits, but at p = 6 the cursor is already past it.
example : (CompileM.Core.atTime ⟨5⟩ (pure () : CompileM rig Unit)).run {cursor := ⟨6⟩} =
    .error "stage timeline overrun: cursor is past target anchor" := by rfl

example : (CompileM.Core.atTime ⟨-1⟩ (pure () : Program Unit)).run {cursor := ⟨-2⟩} =
    .error "stage timeline overrun: cursor is past target anchor" := by rfl

example : (CompileM.Core.withLead ⟨-1⟩ (pure () : Program Unit)).run {} = .error "negative lead" := by rfl

example : (CompileM.Core.wait ⟨-1⟩ : CompileM rig Unit).run {} =
    .error "negative wait duration" := by rfl


private def nestedJoin : CompileM rig Unit := do
  CompileM.parallelActions [
    CompileM.Core.wait ⟨5⟩ *> CompileM.setTtl (ttl 0) true,
    CompileM.parallelActions [
      CompileM.Core.wait ⟨3⟩ *> CompileM.setTtl (ttl 1) true,
      CompileM.Core.wait ⟨5⟩ *> CompileM.setTtl (ttl 2) true]]

#guard (nestedJoin.run {cursor := ⟨7⟩}).toOption.map
    (fun p => (p.2.cursor, (p.2.sites 0).map Pending.due)) ==
    some (⟨12⟩, [⟨12⟩, ⟨10⟩, ⟨12⟩])

-- The varying-frontier rejection lives on schema times.
private def delayBox : Template.Schema :=
  Template.Schema.ticks 2 4

example : (Template.Time.input (s:=delayBox) ⟨0,by decide⟩ rfl).join (.fixed ⟨4⟩) =
    .error "crossing template frontiers" := by rfl

example : (CompileM.par (CompileM.setTtl (ttl 0) true) (CompileM.setTtl (ttl 0) true) :
    Program (Unit × Unit)).run {} = .error "parallel writes share an endpoint" := by rfl

example : (CompileM.par (CompileM.protectPort 1 0 (.keepNominal .zero none))
    (Pulses.Rwg.rfOff (ch 0)) : Program (Unit × Unit)).run {} =
    .error "parallel switch on a protected RF port" := by rfl

end Tests.FrontendV41
