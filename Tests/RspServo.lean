import RTMQ.Analysis.HeldLatch
import Tests.MachineFixture
import Conversion.CatSeqToRTMQ.Indexed.Transition
import CatSeq.DSL.RTDef
import CatSeq.DSL.Entry
import Conversion.CatSeqToRTMQ.Indexed.Point
import RTMQ.Replay.ImageReplay

namespace Tests.RspServo
open RTMQ.Spec RTMQ.IR RTMQ.Lowering CatSeq IslandChecker

private abbrev rig : Rig := ⟨#[⟨.rsp,0,fun _ => 0⟩]⟩
private def out (n : Fin 2) : ServoOut rig := ⟨0,rfl,n,0x80000⟩
-- Even a zero upper route must clear the previous source selection.
example : (out 0).releaseSpacing.cycles = 3 := by decide
example : (⟨0,rfl,0,0x11800000⟩ : ServoOut rig).releaseSpacing.cycles = 3 := by decide

-- Masking the input still leaves the same full-width destination.
example : (⟨0,rfl,1,0x0c080000⟩ : ServoOut rig).releaseSpacing.cycles = 3 := by decide
example (ch : ServoOut r) :
    ch.releaseSpacing.cycles = (RspOp.servoPlan ch.channel (.route ch.idleRoute)).cycles := by
  exact congrArg Int.ofNat (RspOp.releaseCycles_eq_plan ch.channel ch.idleRoute)

private def entry : State .rsp := {ext := {board := {}},rsm := 4}
private def settings : List DspSetting :=
  [⟨.mixA,0x10200000⟩,⟨.mixB,0x10000007⟩,⟨.cnvControl,0x20000⟩,
   ⟨.kernel,5⟩,⟨.kernel,5⟩,⟨.kernel,5⟩,
   ⟨.preloadHigh,0xab⟩,⟨.preloadLow,0x12345678⟩]

rtdef sample (c : ServoOut r) := do
  wait 10·us
  c.pidConfig settings 0x11800000
  wait 1·us
  c.pidStart
  wait 100·us
  c.pidHold
  wait 1·us
  c.pidRelease

private def experiment : ProgramM rig Unit := do
  wait 1·us
  call (sample (out 0)) ()
  wait 1·us

private def compareSample (actual : RspState) : Except String Unit := do
  let c := out 0
  let inline : CompileM rig Unit := ProgramM.lower do
    wait 11·us
    c.pidConfig settings 0x11800000
    wait 1·us
    c.pidStart
    wait 100·us
    c.pidHold
    wait 1·us
    c.pidRelease
    wait 1·us
  let (_, .island m,env) ← inline.runRTProgram | throw "expected inline servo island"
  let some p := IslandScheduler.prepare .loopFixed3Word m 0 (env 0).functions 0 0 | throw "inline prepare"
  let some ⟨_,run⟩ := IslandChecker.check p 0 entry | throw "inline replay"
  let direct := run.exit.ext.board
  unless run.calls.isEmpty && direct.lanes == actual.lanes do throw "CALL and inline lane mismatch"
  let anchors (b : RspState) :=
    let start := (b.trace.reverse.head?.map (·.cycle)).getD 0
    b.trace.reverse.map fun e => (e.cycle - start,e.addr,e.value)
  unless anchors direct == anchors actual do throw "CALL and inline relative gate or route mismatch"
  let (_,a) ← inline.run {}
  let (_,b) ← (ProgramM.lower experiment).run {}
  let some lanes := a.shadow.servoInputs 0 | throw "lost inline Servo facts"
  unless b.shadow.servoInputs 0 == some lanes do throw "lost CALL Servo facts"
  for ch in List.finRange 2 do
    let expected := actual.lanes[ch]
    let lane := lanes[ch]
    unless lane.gate == expected.gate && lane.route == expected.route &&
        lane.regs == expected.regs && lane.preload == expected.preload &&
        lane.kernel == expected.kernel do throw "Servo facts disagree with replay"

private def checkRun : Except String String := do
  let (_, .island m,env) ← (ProgramM.lower experiment).runRTProgram | throw "expected single servo island"
  let some p := IslandScheduler.prepare .loopFixed3Word m 0 (env 0).functions 0 0 | throw "prepare failed"
  let some ⟨_,run⟩ := IslandChecker.check p 0 entry | throw "linked cell replay failed"
  let [call] := run.calls | throw "missing real CALL"
  let b := run.exit.ext.board
  compareSample b
  let gates := (b.trace.filter (·.addr == dgtCfgAddr)).reverse
  let [start,stop,disable] := gates | throw "missing sampling anchors"
  unless disable.value == 0 && disable.cycle > stop.cycle && start.value == 1 && stop.value == 0 && stop.cycle-start.cycle == 25000 do
    throw s!"gate cycles {start.cycle}, {stop.cycle}"
  let interval := stop.cycle-start.cycle
  unless interval - 24921 == 79 do throw "sampling window correction differs"
  let cfg := b.configTrace.reverse
  let [route,release] := (b.trace.filter (·.addr == rfgInpAddr)).reverse | throw "route count"
  unless release.cycle == disable.cycle + 3 && release.value == 0x80000 do
    throw s!"unexpected idle route at {release.cycle} after disable at {disable.cycle}"
  unless cfg.all (fun e => route.cycle - e.cycle ≤ 2500) && cfg.length == settings.length && cfg.all (fun e =>
      call.pre.wallClock ≤ e.cycle && e.cycle < route.cycle) &&
      b.lanes[0].kernel == #[5,5,5] && b.lanes[0].preload == 0xab12345678 &&
      call.summary.servoWrites.length == settings.length+5 do throw "config or call summary mismatch"
  let idle : IdleBoard := {servos := #v[.released 0x80000,.released]}
  idle.audit .rsp run.exit
  for gate in [start,stop] do
    let lanes := b.lanes.set 0 {b.lanes[0] with gate := gate.value,route := 0x11800000}
    let pending := {run.exit with ext.board.lanes := lanes,ext.board.trace := [gate]}
    if (idle.audit .rsp pending).isOk then throw "Controller accepted unparked lane"
  return s!"R31-02 CALL {call.pre.wallClock}, config cycles {cfg.map (·.cycle)}, route {route.cycle}, START {start.cycle}, HOLD {stop.cycle}, interval {interval}, delta +{interval-24921}; KRN {b.lanes[0].kernel.toList.map BitVec.toNat}, ACU {b.lanes[0].preload.toNat}"

private abbrev pair : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.rsp,0,fun _ => 0⟩]⟩
private def fabric : SyncFabric pair := .coordinated
  ⟨0,rfl,[(1,⟨.rtlink,{},0,0,20,0⟩)],65535,7,16,by decide,by decide,by decide⟩
private def initial : (i : BoardId pair) → State pair.boards[i].kind
  | ⟨0,_⟩ => {ext := {board := {}},rsm := 4}
  | ⟨1,_⟩ => {ext := {board := {lanes := #v[{route := 0x80000},{}]}},rsm := 4}

-- Lane 1 uses DGT1 and its own MIX/CNV/ACU/MUA chain. Lane 0 stays released.
private def live : RspLane := {
  gate := 1, route := 0x21900000, kernel := #[3,2,1]
  regs := #v[0x23100000, 1, 0, 0x80000, 0x7ffff, 0x20300000, 0x20040000, 0,
    0x22100000, 0x300, 0, 0x22900000, 0, 0] }

private def liveBoard (lane : RspLane) : IdleBoard :=
  {servos := #v[.released 0x80000,.running ⟨lane.regs,lane.kernel,lane.preload⟩]}

private def liveEntry (lane : RspLane) : (i : BoardId pair) → State pair.boards[i].kind
  | ⟨0,_⟩ => initial 0
  | ⟨1,_⟩ => {(initial 1) with ext.board.lanes := #v[{route := 0x80000},lane]}

private def runningChecks : Except String Unit := do
  let inv : IdleInvariant pair := {board := fun i => if i == 1 then liveBoard live else {}}
  let ch : ServoOut pair := ⟨1,rfl,1,0x01900000⟩
  let cycle : ProgramM pair Unit := do
    wait 1·us
    ch.pidHold
    wait 1·us
    ch.pidStart
    wait 1·us
  let pin := TtlOut.master (r := pair) 0 (p := 8)
  for lane in [live, {live with parallelData := 0x7777, muaHeld := 0x12345}] do
    let register := CheckedTransition.register inv "running" fabric (liveEntry lane)
    let _ ← register (pin.pulse 1·us)
    let _ ← register cycle
    for action in [ch.pidHold, ch.pidRelease, ch.pidConfig [⟨.offset,5⟩] live.route] do
      if (register (wait 1·us *> action *> wait 1·us)).isOk then
        throw "accepted held, released or live reconfiguration"
  let audit := (liveBoard live).audit .rsp
  for bad in [{live with gate := 0}, {live with gate := 2}, {live with route := 0x11900000},
      {live with route := 0x21800000}, {live with kernel := #[3,2,2]}, {live with preload := 8},
      {live with regs := live.regs.set 6 0x20040001}] do
    if (audit (liveEntry bad 1)).isOk then throw "accepted servo drift"
  for bad in [{live with regs := live.regs.set 0 0x23000000},
      {live with regs := live.regs.set 3 0x10000 |>.set 4 0},
      {live with regs := live.regs.set 8 0x12100000}, {live with kernel := #[]}] do
    if ((liveBoard bad).audit .rsp (liveEntry bad 1)).isOk then
      throw "accepted unsupported servo topology or limits"
  let s := liveEntry live 1
  if (audit {s with ext.board.dac := #v[0,1]}).isOk ||
      (audit {s with ext.board.lanes := #v[{route := 0x80000,parallelData := 1},live]}).isOk then
    throw "weakened static DAC or released lane"
  if ((liveBoard live).audit .master (initial 0)).isOk then throw "running servo on Master"

private inductive Finish where
  | releasedIdle | samplingActive | heldFrozen
  deriving DecidableEq

private def slot (finish : Finish) : ProgramM pair Unit := do
  let ch : ServoOut pair := ⟨1,rfl,0,0x80000⟩
  wait 1·us
  ch.pidConfig settings 0x11800000
  wait 1·us
  ch.pidStart
  wait 100·us
  unless finish == .samplingActive do
    ch.pidHold
    wait 1·us
  if finish == .releasedIdle then ch.pidRelease
  wait 1·us

private def controllerChecks : Except String Unit := do
  let inv : IdleInvariant pair := {board := fun _ => {servos := #v[.released 0x80000,.released]}}
  let _ ← CheckedTransition.register inv "released" fabric initial (slot .releasedIdle)
  for (phase,reason) in [(Finish.samplingActive,"sampling active"),(.heldFrozen,"held")] do
    match CheckedTransition.register inv "unfinished" fabric initial (slot phase) with
    | .error msg => unless msg.contains reason do throw msg
    | .ok _ => throw "Controller accepted unfinished servo"

rtdef holdChannel (c : ServoOut r) := do
  c.pidHold

private def staleCall : CompileM rig Unit := ProgramM.lower do
  (out 0).pidStart
  wait 1·us
  call (holdChannel (out 0)) ()
  wait 1·us
  (out 0).pidRelease
  wait 1·us
  call (holdChannel (out 0)) ()

rtdef repeated (c : ServoOut r) (io : RspControl r) := do
  wait 1·us
  c.pidConfig [⟨.kernel,5⟩,⟨.kernel,5⟩,⟨.kernel,5⟩] 0x80000
  wait 1·us
  io.setDds 8
  wait 1·us
  c.pidStart
  wait 1·us
  c.pidHold

private def checkCounted : Except String Unit := do
  let program : CompileM rig Unit := ProgramM.lower do
    wait 1·us
    forRT 5 (call (repeated (out 0) ⟨0,rfl⟩) ()) (some 5·us)
    wait 1·us
  let (_, .island m,env) ← program.runRTProgram | throw "missing counted island"
  let some p := IslandScheduler.prepare .loopFixed3Word m 0 (env 0).functions 0 0 | throw "counted plan"
  let some ⟨_,run⟩ := IslandChecker.check p 0 entry | throw "counted replay"
  let b := run.exit.ext.board
  unless b.lanes[0].kernel == Array.replicate 15 5 &&
    (b.trace.filter (·.addr == extDdsAddr)).length == 5 &&
    (b.trace.filter (·.addr == dgtCfgAddr)).length == 10 do throw "lost periodic strobes"

private def reversed : CompileM rig Unit := ProgramM.lower <| (out 0).pidConfig [⟨.preloadLow,1⟩,⟨.preloadHigh,2⟩] 0
private def conflict : CompileM rig Unit := ProgramM.lower do
  (out 1).pidConfig [] 0x21800000
  wait 1·us
  (out 0).pidConfig [⟨.offset,13⟩] 0

private def activeWrite : CompileM rig Unit := ProgramM.lower do
  (out 0).pidStart
  wait 1·us
  (out 0).pidConfig [⟨.offset,9⟩] 0

private def concurrentAlias : CompileM rig Unit := ProgramM.lower do
  (out 1).pidConfig [] 0x21800000
  wait 1·us
  CatSeq.parAll [(out 1).pidStart,(out 0).pidConfig [⟨.offset,12⟩] 0]

-- A raw service cannot supply a logical endpoint earlier than its CALL.
#check_failure fun (f : CompileM.Subroutine rig) =>
  CompileM.runIsoSubroutine f (sourceEnd := some ⟨500⟩)
#check_failure fun (f : CompileM.Subroutine rig) =>
  CompileM.runLocalSubroutine f (sourceEnd := some ⟨500⟩)

-- Inject the same invalid physical ordering at the site boundary after
-- raw sourceEnd was removed. Logical START then DISABLE, physical reverse.
private def reordered : CompileM rig Unit := do
  let start ← Tests.MachineFixture.subroutine 0 0 (do SubM.emitOp (.servo 0 .start []); SubM.ret [])
  ProgramM.lower do wait 1·us; (out 0).pidConfig [⟨.offset,0⟩] 0; wait 1·us
  CompileM.runIsoSubroutine start
  ProgramM.lower do
    wait 1·us
    MonadDevice.emit (.servo (out 0) .disable [])
    wait 25·us
  modify fun s => {s with sites := fun i => (s.sites i).map fun x =>
    if x.op matches .callIso .. then {x with due := ⟨5250⟩} else x}

rtdef holdOnly (ch : ServoOut rig) := do
  wait 1·us
  ch.pidHold
  wait 1·us

private def checkServoFacts : Except String Unit := do
  let cycle : CompileM rig Unit := ProgramM.lower do
    wait 1·us
    (out 0).pidStart
    wait 1·us
    (out 0).pidHold
    wait 1·us
  let arm : CompileM rig Unit := ProgramM.lower do
    wait 1·us
    (out 0).pidConfig [⟨.offset,5⟩] 0
    wait 1·us
    (out 0).pidStart
    wait 1·us
  let reject (p : CompileM rig Unit) (expected : String) : Except String Unit := do
    match p.runRTProgram with
    | .ok _ => throw s!"accepted servo program despite {expected}"
    | .error e => unless e.contains expected do throw e
  discard (CompileM.repeatUntil 0 activeWrite).runRTProgram
  discard (CompileM.repeatUntil 1 arm).runRTProgram
  discard (CompileM.repeatUntil 3 cycle).runRTProgram
  reject (arm *> arm) "sampling active"
  reject (CompileM.repeatUntil 2 arm) "retry changes a servo entry configuration"
  let opaqueHold : CompileM rig Unit := do
    ProgramM.lower do wait 1·us; (out 0).pidStart; wait 1·us
    let f ← Tests.MachineFixture.subroutine 0 0 (do SubM.ret []) [.servo 0 0]
    CompileM.runIsoSubroutine f
    ProgramM.lower do wait 1·us; (out 0).pidHold; wait 1·us
  reject opaqueHold "uncovered servo clobber"
  let wrongBank : CompileM rig Unit := do
    discard (Tests.MachineFixture.subroutine 0 0 (do SubM.emitOp (.servo 0 .start []); SubM.ret []) [.servo 0 1])
  reject wrongBank "uncovered servo clobber"
  let wrongBoard : CompileM pair Unit := do
    discard (Tests.MachineFixture.subroutine 1 0 (do SubM.emitOp (.servo 0 .start []); SubM.ret []) [.servo 0 0])
  let master : CompileM pair Unit := do
    discard (Tests.MachineFixture.subroutine 0 0 (do SubM.ret []) [.servo 0 0])
  for bad in [wrongBoard,master] do
    match bad.runRTProgram with
    | .error "uncovered servo clobber in CALL contract" => pure ()
    | _ => throw "wrong provider admitted or wrong reason"
  let (_,lost) ← (CompileM.Internal.invalidate [.servo (0 : BoardId rig) 0]).run {}
  unless (lost.shadow.servoInputs 0).isNone do throw "invalidation fabricated reset state"
  reject (CompileM.repeatUntil 2 reordered) "reordered Servo writes"
  reject (reordered *> CompileM.flushIsland *> arm) "reordered Servo writes"
  discard (CompileM.constBranch cycle cycle *> cycle).runRTProgram
  reject (CompileM.repeatUntil 2 (CompileM.constBranch arm (pure ()))) "retry changes a servo entry configuration"
  let periodic : CompileM rig Unit := ProgramM.lower do
    wait 1·us
    (out 0).pidStart
    wait 1·us
    forRT 3 (call (holdOnly (out 0)) ()) (some 5·us)
    wait 1·us
  reject periodic "hold requires a sampling channel"
  let called := ProgramM.lower experiment
  reject (CompileM.repeatUntil 2 called) "retry changes a servo entry configuration"
  let hold := ProgramM.lower (do wait 1·us; call (holdChannel (out 0)) (); wait 1·us)
  discard (CompileM.constBranch arm arm *> hold).runRTProgram
  for diverge in [CompileM.constBranch arm (pure ()),CompileM.constBranch (pure ()) arm] do
    reject (diverge *> hold) "unknown servo state"
    reject (diverge *> cycle) "unknown servo state"
    reject (diverge *> ProgramM.lower (out 1).pidStart) "unknown servo state"
    discard (diverge *> ProgramM.lower (RspControl.setDds (⟨0,rfl⟩ : RspControl rig) 8)).runRTProgram
  -- At a join, matching stopped gates need not have matching stop histories.
  let (_,after) ← (cycle *> CompileM.flushIsland).run {}
  unless after.shadow.servoLane 0 0 == some {} do throw "gate remained active after HOLD"
  reject (CompileM.constBranch cycle (pure ()) *> cycle) "unknown servo state"

private def checkLatch : Except String Unit := do
  let program : CompileM rig Unit := ProgramM.lower do
    for ch in List.finRange 2 do
      let idle := BitVec.ofNat 32 (0x18 + ch.val) <<< 20
      let feedback := BitVec.ofNat 32 (ch.val+1) <<< 28 ||| idle
      let c := out ch
      wait 1·us
      c.pidConfig [] idle
      wait 1·us
      c.pidConfig [⟨.gain,0xe4000⟩,⟨.clampHigh,0x7ffff⟩,⟨.muaInput,0x40000⟩] feedback
      wait 1·us
      c.pidStart
      wait 1·us
      MonadDevice.emit (.servo c .disable [])
      wait 1·us
      c.pidConfig [⟨.muaInput,0x20000⟩] idle
    wait 1·us
  let (_, .island m,env) ← program.runRTProgram | throw "missing latch island"
  let some p := IslandScheduler.prepare .loopFixed3Word m 0 (env 0).functions 0 0 | throw "latch prepare"
  let some ⟨_,run⟩ := IslandChecker.check p 0 entry | throw "latch linked replay"
  let b := run.exit.ext.board
  let routes := (b.trace.filter (·.addr == rfgInpAddr)).reverse
  unless routes.map (·.value) == [0x01800000,0x11800000,0x01800000,
    0x01900000,0x21900000,0x01900000] do throw "unexpected RFG handoff"
  for ch in List.finRange 2 do
    unless b.lanes[ch].parallelData == 0xa000 do throw "wrong final latch"

private def checkReplay : Except String Unit := do
  let image (gain : BitVec 20) := (#[Instr.sfs muaAddr (.direct 1), .clo 0x32 gain .next,
    .sfs dgtCfgAddr (.direct 1), .clo dgtCfgAddr 1 .next, .clo dgtCfgAddr 1 .next,
    .clo extDdsAddr 8 .next,.clo extDdsAddr 8 .next,.clo extAdcAddr 3 .next,
    .sfs dacInpAddr (.direct 5),.clo dacInpAddr 17 .next,.nop .hold]).map encode
  let t ← ImageReplay.replay .rsp (image 19) entry 11
  let #[a,b,c,d,e,f] := t.events | throw "incorrect digital event count"
  let .gate 1 1 lanes := a.output | throw "DGT misclassified"
  unless a.cycle == 3 && b.cycle == 4 && b.output == a.output && lanes[1].reg 0x32 == 19 &&
      c.output == .extDds 8 && d.output == .extDds 8 && e.output == .extAdc 3 &&
      f.output == .dac 5 17 do throw "wrong register or snapshot"
  if (ImageReplay.compare .rsp (image 19) (image 20) entry 11).isOk then throw "lost gate snapshot"
  let terminal (v : BitVec 20) := (#[Instr.sfs cnvAddr (.direct 1),.clo 0x3b v .next,.nop .hold]).map encode
  if (ImageReplay.compare .rsp (terminal 4) (terminal 5) entry 3).isOk then throw "lost terminal queue"

private def rf0 : RspLane := {
  gate := 1, route := 0x11800000, kernel := #[3,2,1]
  regs := #v[0x13000000, 1, 0, 0x80000, 0x7ffff, 0x10300000, 0x10040000, 0,
    0x12000000, 0x300, 0, 0x12800000, 0, 0] }

private def checkSample (i : Fin 2) (l : RspLane) : Except String Unit := do
  let x : RspState := {
    lanes := (Vector.replicate 2 {}).set i l
    dspInput := fun t _ => if t < 20 then 0x10000 else 0x32000}
  let m := if i == 0 then 0x01800000 else 0x01900000
  let stopped := Rsp.latch x 5 i .hold
  let dark := Rsp.latch stopped 8 i (.route 0x80000)
  let a := Rsp.latch dark 11 i (.route m)
  let a' := Rsp.latch a 14 i (.route m)
  let b := Rsp.latch (Rsp.latch a' 17 i (.route 0x80000)) 20 i (.route m)
  let wrong := Rsp.latch b 22 i .start
  unless dark.lanes[i].parallelData == 0 && a.lanes[i].parallelData == 0x9000 &&
      a'.lanes[i].parallelData == 0x9000 && b.lanes[i].parallelData == 0xb200 &&
      wrong.lanes[i].route == m && wrong.lanes[i].gate == 1 do
    throw "RSP stopped clocked MUA must still read its bus"
  let entry : Feedback.Facts := {generation := some 7}
  let capture := fun n => Feedback.transfer 0 i n l entry .freeze
  let some s := capture 3 | throw "qualified freeze rejected"
  let some other := capture 4 | throw "second freeze rejected"
  let read := fun f => Feedback.transfer 0 i 5 dark.lanes[i] f .restoreHeld
  let some restored := read s | throw "held restore rejected"
  unless restored.held == s.held && restored.code == some (.sampled ⟨0,i,7,3⟩) &&
      (s.join s) == s && (s.join other).generation == some 7 &&
      (read (s.join other)).isNone && (read entry).isNone &&
      (read {s with generation := some 8}).isNone &&
      (Feedback.transfer 1 i 5 dark.lanes[i] s .restoreHeld).isNone &&
      (Feedback.transfer 0 i 5 a.lanes[i] s .pulseStart).isNone do
    throw "RSP accepted missing, changed or mismatched sample identity"
  for op in [ServoIntent.setStatic ⟨0⟩, .setSetpoint ⟨-1,by decide⟩, .resumeFeedback] do
    let some next := Feedback.transfer 0 i 6 dark.lanes[i] s op | throw "transition rejected"
    if (read next).isSome then throw "RSP retained stale sample"
  unless (Feedback.transaction i .blank).anchor.value == 0x80000 &&
      (Feedback.transaction i (.setStatic ⟨0⟩)).anchor.value == 0x80000 &&
      (Feedback.transaction i .restoreHeld).anchor.value == m &&
      (Feedback.transaction i .resumeFeedback).before == some (.route l.route) do
    throw "RSP transaction route mismatch"

rtdef flash (c : ServoOut r) := do
  wait 1·us
  c.pulseHeld 2·us
  wait 1·us

private def cycleHeld (c : ServoOut r) (body : ProgramM r Unit) : ProgramM r Unit := do
  wait 1·us
  c.freeze
  wait 1·us
  c.blank
  wait 1·us
  body
  wait 1·us
  c.resumeFeedback
  wait 1·us

private def flashes (c : ServoOut r) : ProgramM r Unit := do
  call (flash c) ()
  wait ⟨20⟩
  call (flash c) ()
  wait 1·us
  forRT 5 (call (flash c) ()) (some 5·us)

private def prepareSample (p : ProgramM rig Unit) : Except String (List Servo.Observation × RspState) := do
  let shadow : RigShadow rig := EndpointMap.ofList [
    (.servo 0 0, {servo := some {lane := rf0}}),(.servo 0 1, {servo := some {lane := live}})]
  let (_,s) ← (p.lower *> CompileM.flushIsland).run
    {shadow, islandEntryShadow := shadow, feedback := some []}
  let body ← CheckedTransition.rigid "held" s
  let plan ← (IslandScheduler.prepareDetailed .loopFixed3Word body 0 (s.env 0).functions 0 0).mapError (IslandScheduler.diagnose body 0)
  let st : State .rsp := {entry with ext.board := {lanes := #v[rf0,live], dspInput := fun _ _ => 0x10000}}
  let some ⟨_,run⟩ := IslandChecker.check plan 0 st | throw "linked replay failed"
  return ((s.feedback.getD []).reverse,run.exit.ext.board)

rtdef consumeSample (c : ServoOut r) := do
  wait 1·us
  c.pulseHeld 1·us
  wait 1·us
  c.setStatic ⟨0⟩
  wait 1·us

rtdef mixedServo (c : ServoOut r) := do
  wait 1·us
  c.blank
  wait 1·us
  c.pidConfig [] 0x80000
  wait 1·us

rtdef branchServo (c : ServoOut r) := fun (flag : .bit) => do
  wait 1·us
  Source.Builder.choose (.flag flag) c.blank c.blank
  wait 1·us

private def checkPlacement : Except String Unit := do
  let c := out 0
  let check := fun (p : ProgramM rig Unit) (ticks : List Nat) => do
    let (log,b) ← prepareSample p
    unless log.map (·.tick) == ticks.map Int.ofNat && b.trace.reverse.map (·.cycle) == ticks do
      throw s!"different feedback deadlines {log.map (·.tick)} and {b.trace.reverse.map (·.cycle)}"
    for row in log do
      if row.edge == some (.commit .pulseStart) then
        unless row.facts.held == some ⟨0,0,0,1⟩ do throw "CALL lost the original sample"
  let reject := fun (p : ProgramM rig Unit) (why : String) => do
    match prepareSample p with
    | .ok _ => throw s!"accepted {why}"
    | .error msg => unless msg.contains why do throw s!"expected {why}, got {msg}"
  check (do wait 1·us; c.freeze; wait 1·us; c.blankFor ⟨3⟩; wait 1·us; c.restoreHeld)
    [250,500,503,753]
  reject (do wait 1·us; c.freeze; wait 1·us; c.blankFor ⟨2⟩) "servo anchor setup"
  check (do wait 1·us; c.blank; wait 1·us; c.showLive) [250,500]
  check (cycleHeld c (forRT 2 (call (flash c) ()) (some 5·us)))
    [250,500,1000,1500,2250,2750,3498,3500]
  reject (cycleHeld c (call (mixedServo c) ())) "uncovered"
  reject (cycleHeld c (call (branchServo c) true)) "straight checked"
  let shadow : RigShadow rig := EndpointMap.ofList [(.servo 0 0,{servo := some {lane := rf0}})]
  let closed := fun (op : CompileM rig Unit) (why : String) => do
    let p := ProgramM.lower (do wait 1·us; c.freeze; wait 1·us)
    match (p *> op).run {shadow, islandEntryShadow := shadow, feedback := some []} with
    | .ok _ => throw s!"accepted {why}"
    | .error msg => unless msg.contains why do throw s!"expected {why}, got {msg}"
  closed (CompileM.repeatUntil 0 (pure ())) "cannot retry"
  closed (CompileM.repeatUntil 2 (pure ())) "cannot retry"
  closed (CompileM.waitForCut (.message ⟨0,5⟩)) "unbounded cut"
  closed (CompileM.constBranch (pure ()) (pure ())) "rigid path"
  closed (CompileM.resyncBarrier .steady) "control boundary"
  closed (CompileM.flushIsland *> ProgramM.lower c.restoreHeld) "journal is sealed"
  closed (CompileM.flushIsland *> CompileM.flushIsland) "original island"
  closed (CompileM.Internal.invalidate [.servo 0 1] *> ProgramM.lower c.restoreHeld)
    "unknown feedback configuration"
  check (cycleHeld c (c.pulseHeld ⟨3⟩)) [250,500,750,753,1001,1003]
  reject (cycleHeld c (c.pulseHeld ⟨2⟩)) "servo anchor setup"
  let resume := fun d => do wait 1·us; c.freeze; wait d; c.resumeFeedback; wait 1·us
  check (resume ⟨5⟩) [250,253,255]
  reject (resume ⟨4⟩) "servo anchor setup"
  check (cycleHeld c (flashes c))
    [250,500,1000,1500,2020,2520,3270,3770,4520,5020,5770,6270,7020,7520,8270,8770,9518,9520]
  reject (cycleHeld c (do call (flash c) (); wait ⟨19⟩; call (flash c) ())) "exclusive CALL"
  check (cycleHeld c (forRT 5 (call (flash c) ()) (some 4·us)))
    [250,500,1000,1500,2000,2500,3000,3500,4000,4500,5000,5500,5998,6000]
  reject (cycleHeld c (forRT 5 (call (flash c) ()) (some ⟨999⟩))) "periodic"
  reject (cycleHeld c (forRT 5 (call (consumeSample c) ()) (some 5·us))) "missing sample"
  reject (cycleHeld c (do call (flash c) (); wait 1·us; c.setStatic ⟨0⟩; wait 1·us; call (flash c) ())) "missing sample"
  reject (cycleHeld c (do c.setSetpoint ⟨42,by decide⟩; wait 1·us; c.restoreHeld)) "missing sample"
  reject (do wait 1·us; c.pidHold; wait 1·us; c.restoreHeld) "missing sample"
  reject (do wait 1·us; c.freeze; wait 1·us; c.pidRelease; wait 1·us; c.restoreHeld) "missing sample"
  reject (do wait 1·us; c.freeze; wait 1·us; c.resumeFeedback; wait 1·us; c.restoreHeld) "missing sample"
  let both := fun (gap : Duration) => do
    wait 1·us
    CatSeq.parAll [c.blank, wait gap *> (out 1).blank]
    wait 1·us
  check (both ⟨3⟩) [250,253]
  reject (both ⟨2⟩) "servo anchor setup"
  if (ProgramM.lower (cycleHeld c (flashes c))).runRTProgram.isOk then
    throw "unchecked delivery of a conditional feedback program"
  let (first,b) ← prepareSample (do c.freeze; wait ⟨5⟩; c.resumeFeedback)
  unless first.map (·.tick) == [0,3,5] && b.trace.reverse.map (·.cycle) == [1,4,6] do
    throw "leading selector lost its pre-roll"
  let (zero,_) ← prepareSample (cycleHeld c (forRT 0 (call (flash c) ()) (some 5·us)))
  unless zero.length == 4 do throw "zero trips changed sample history"
  reject (do wait 1·us; c.freeze; wait 1·us; MonadDevice.emit (.feedback c .reconnect)) "missing feedback enable"
  let (_,target) ← prepareSample (cycleHeld c (c.setSetpoint ⟨-1,by decide⟩))
  unless target.lanes[0].reg 0x37 == 0x100fffff && target.lanes[0].parallelData == 0 do
    throw "feedback target confused with static code"
  let (_,fixed) ← prepareSample (do wait 1·us; c.freeze; wait 1·us; c.setStatic ⟨0xabcd⟩)
  unless fixed.lanes[0].parallelData == 0xabcd do throw "wrong static code"
  let req : Servo.Request := ⟨0,0,.commit .blank⟩
  let state : SeqState rig := {feedback := some []}
  if (CompileM.Internal.recordFeedback state 0 [] [req]).isOk then throw "missing CALL writes"
  let w : ServoWrite := ⟨0,rfgInpAddr,0x80000⟩
  if (CompileM.Internal.recordFeedback state 0 [w,w] [req]).isOk then throw "partial CALL summary"

private def running (l : RspLane) : ServoStandby := .running ⟨l.regs,l.kernel,l.preload⟩

private def policy (a b : ServoStandby) : IdleInvariant pair :=
  {board := fun i => if i == 1 then {servos := #v[a,b]} else {}}

private def inputState (a b : RspLane) (source : Nat → BitVec 6 → BitVec 20) :
    (i : BoardId pair) → State pair.boards[i].kind
  | ⟨0,_⟩ => initial 0
  | ⟨1,_⟩ => {(initial 1) with ext.board := {lanes := #v[a,b], dspInput := source}}

private def exposure (ch : Fin 2) (v : BitVec 20) (stop through : Nat) : Servo.Input pair :=
  ⟨1,ch,true,[stop-1],[⟨stop-1,stop,through,v⟩]⟩

private def checkFeedback : Except String Unit := do
  let z : RspLane := {route := 0x80000}
  let c : ServoOut pair := ⟨1,rfl,0,0x80000⟩
  let inv := policy (running rf0) (.released 0x80000)
  let src := inputState rf0 z (fun _ _ => 0x10000)
  let check := CheckedTransition.checkFeedback inv inv "held" fabric src
  let _ ← check [exposure 0 0x10000 250 8270] (cycleHeld c (flashes c))
  let _ ← check [exposure 0 0x10000 250 750] (cycleHeld c (c.pulseHeld ⟨3⟩))
  let d : ServoOut pair := ⟨1,rfl,1,0x80000⟩
  let other := policy (.released 0x80000) (running live)
  let alt := inputState z live (fun _ _ => 0x32000)
  let _ ← CheckedTransition.checkFeedback other other "RF1" fabric alt
    [exposure 1 0x32000 250 8270] (cycleHeld d (flashes d))
  let _ ← check [exposure 0 0x10000 250 1500] (do
    wait 1·us
    c.freeze
    wait 1·us
    c.blankFor 1·us
    wait 1·us
    c.restoreHeld
    wait 1·us
    c.blank
    wait 1·us
    c.restoreHeld
    wait 1·us
    c.resumeFeedback
    wait 1·us)
  let both := policy (running rf0) (running live)
  let paired := inputState rf0 live (fun _ lane => if lane == 0x18 then 0x10000 else 0x32000)
  let _ ← CheckedTransition.checkFeedback both both "staggered" fabric paired
    [exposure 0 0x10000 250 750,exposure 1 0x32000 255 755] (do
      CatSeq.parAll [wait ⟨5⟩ *> cycleHeld d (d.pulseHeld 1·us), cycleHeld c (c.pulseHeld 1·us)])
  let two := do
    cycleHeld c (c.pulseHeld 1·us)
    cycleHeld c (c.pulseHeld 1·us)
  let step := inputState rf0 z (fun t _ => if t < 1600 then 0x10000 else 0x32000)
  let twice : Servo.Input pair :=
    ⟨1,0,true,[249,1749],[⟨249,250,750,0x10000⟩,⟨1749,1750,2250,0x32000⟩]⟩
  let _ ← CheckedTransition.checkFeedback inv inv "fresh" fabric step [twice] two
  let idle := ServoStandby.released 0x80000 0 #v[0x13000000,1,0,0x80000,0x7ffff]
  let parked := policy idle (.released 0x80000)
  let release := CheckedTransition.checkFeedback inv parked "off" fabric src
  let finish := fun (endStep : ProgramM pair Unit) => do
    wait 1·us
    c.freeze
    wait 1·us
    c.blank
    wait 1·us
    endStep
    wait 1·us
  let _ ← release [exposure 0 0x10000 250 500] (finish c.pidRelease)
  let _ ← release [exposure 0 0x10000 250 500] (finish (c.setStatic ⟨0xabcd⟩ *> wait 1·us *> c.pidRelease))
  let edited := {rf0 with regs := rf0.regs.set 6 0x100fffff}
  let _ ← CheckedTransition.checkFeedback inv (policy (running edited) (.released 0x80000))
    "signed" fabric src [exposure 0 0x10000 250 500] (cycleHeld c (c.setSetpoint ⟨-1,by decide⟩))
  let reject := fun {target : IdleInvariant pair}
      (result : Except String (CheckedTransition fabric inv target)) (why : String) => do
    match result with
    | .error e => unless e.contains why do throw s!"expected {why}, got {e}"
    | .ok _ => throw s!"accepted {why}"
  let pulse := cycleHeld c (c.pulseHeld 1·us)
  let t := exposure 0 0x10000 250 750
  reject (check [] pulse) "missing input"
  reject (check [t,t] pulse) "duplicate"
  reject (check [{t with amplitudeMode := false}] pulse) "amplitude mode"
  reject (check [{t with captures := []}] pulse) "missing last valid"
  reject (check [{t with valid := []}] pulse) "unstable"
  reject (check [{t with valid := [249,250]}] pulse) "unstable"
  reject (check [{t with valid := [249,725]}] pulse) "update during freeze"
  reject (check [exposure 0 0x10000 249 750] pulse) "unstable"
  reject (check [exposure 0 0x10000 250 749] pulse) "expired"
  reject (check [exposure 0 0x10000 250 1250] pulse) "restart"
  reject (check [exposure 1 0x10000 250 750] pulse) "unused"
  reject (check [t] (cycleHeld c (do c.pulseHeld 1·us; wait 1·us; c.pulseHeld 1·us))) "expired"
  let changed := fun v => inputState rf0 z (fun tick _ => if tick < 1300 then 0x10000 else v)
  for v in [(0x32000 : BitVec 20),0x10001] do
    reject (CheckedTransition.checkFeedback inv inv "changed" fabric (changed v)
      [exposure 0 0x10000 250 8270] (cycleHeld c (flashes c))) "unstable"
  reject (CheckedTransition.checkFeedback inv inv "stale" fabric step
    [{twice with valid := [249], captures := [⟨249,250,750,0x10000⟩,⟨249,1750,2250,0x32000⟩]}] two) "unstable"
  reject (release [exposure 0 0x10000 250 500] (finish (pure ()))) "incomplete feedback discharge"
  reject (release [exposure 0 0x10000 250 500] (finish (c.setStatic ⟨0⟩))) "missing explicit release"
  reject (release [exposure 0 0x10000 250 500] (finish c.pidHold)) "hold requires"
  reject (check [t] (finish (pure ()))) "incomplete feedback discharge"
  reject (check [t] (cycleHeld c (RspControl.setDds (⟨1,rfl⟩ : RspControl pair) 8))) "mode changed"
  let badIdle := ServoStandby.released 0x80000 1 #v[0x13000000,1,0,0x80000,0x7ffff]
  reject (CheckedTransition.checkFeedback inv (policy badIdle (.released 0x80000)) "wrong code"
    fabric src [exposure 0 0x10000 250 500] (finish c.pidRelease)) "wrong gate, route or code"
  for bad in [{rf0 with route := 0x11900000},{rf0 with kernel := #[1,2]},
      {rf0 with regs := rf0.regs.set 3 0x7ffff},{rf0 with preload := 10},
      {rf0 with regs := rf0.regs.set 0 0x23000000}] do
    reject (CheckedTransition.checkFeedback inv inv "bad entry" fabric
      (inputState bad z (fun _ _ => 0x10000)) [t] pulse) "running configuration"
  let stale : (i : BoardId pair) → State pair.boards[i].kind
    | ⟨0,_⟩ => initial 0
    | ⟨1,_⟩ => {(src 1) with ext.board.trace := [⟨0,dgtCfgAddr,-1,1,some 1⟩]}
  reject (CheckedTransition.checkFeedback inv inv "bad release history" fabric stale [t] pulse)
    "held or routed away"
  let _ ← check [exposure 0 0x10000 1 1] (do c.freeze; wait ⟨5⟩; c.resumeFeedback; wait 1·us)
  let _ ← check [⟨1,0,true,[],[]⟩] (do wait 1·us; c.blank; wait 1·us; c.showLive; wait 1·us)

def check : IO Unit := do
  IO.ofExcept checkFeedback
  IO.println "RSP Controller: linked per-lane gates, routes, 20-bit samples, peer state and discharge checked"
  IO.ofExcept checkPlacement
  IO.println "RSP anchored feedback: inline, two CALLs, counted reuse, exact gap and one-tick-short checks"
  IO.ofExcept (checkSample 0 rf0)
  IO.ofExcept (checkSample 1 live)
  IO.println "RSP held evidence: both lanes, repeated and changed inputs, joins and invalidation"
  IO.println (← IO.ofExcept checkRun)
  let sameTick : CompileM rig Unit := ProgramM.lower do
    wait 1·us
    CatSeq.parAll [(out 1).pidConfig [] 0x01800000,(out 0).pidConfig [⟨.offset,12⟩] 0]
  match sameTick.runRTProgram with
  | .ok _ => throw (IO.userError "accepted simultaneous config and RF sample")
  | .error msg => IO.println s!"R31-02 reject same-tick write-trigger: {msg}"
  IO.ofExcept checkServoFacts
  IO.ofExcept checkLatch
  IO.println "R31-02 static latch: RF0/RF1 config and release, exactly 3 route writes per lane including entry"
  IO.ofExcept controllerChecks
  IO.ofExcept runningChecks
  IO.ofExcept checkCounted
  for (name,act) in [("PRL before PRH",reversed),("RF1 -> MUA0",conflict),("cross-bank parallel",concurrentAlias),("active coefficients",activeWrite),("stale CALL",staleCall),("unstarted hold",ProgramM.lower (out 0).pidHold)] do
    match act.runRTProgram with
    | .ok _ => throw (IO.userError s!"accepted {name}")
    | .error msg => IO.println s!"R31-02 reject {name}: {msg}"
  if (auditCallWords .rsp false [.clo 0x32 2 .next]).isSome then throw (IO.userError "missing SFS accepted")
  if (auditCallWords .rsp false [.sfs rfgInpAddr (.direct 0),.clo rfgInpAddr 0 .next]).isSome then
    throw (IO.userError "accepted unpaired wide RSP route")
  if (auditCallWords (.rwg .f1) false [.sfs fteAddr (.direct 0),.chi fteAddr 0xFFF,
      .amk sbgAddr (.xp 1 0) (.imm 1) .next]).isSome then
    throw (IO.userError "accepted CHI-only RWG control before strobe")
  IO.println "R31-02 reject missing group SFS: auditCallWords = none"
  IO.ofExcept checkReplay
  IO.println "R31-02 verified: 5 loop periods, 15 KRN pushes, 10 gate resets, 5 IO_UPDATE pulses; released and running contracts checked, held exits rejected"

end Tests.RspServo
