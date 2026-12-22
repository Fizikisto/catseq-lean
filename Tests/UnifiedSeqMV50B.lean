import Tests.MachineFixture
import RTMQ.Conversion.FuncToMachine.PeriodicPlacement
import Conversion.CatSeqToRTMQ.Device.LocalPlacement
import Conversion.CatSeqToRTMQ.Indexed.Pulses

namespace Tests.UnifiedSeqMV50B
open RTMQ
open RTMQ.Spec RTMQ.IR RTMQ.Lowering CatSeq

private def diamond := SubM.build 1 (k := .master) do
  let v ← SubM.param 0
  SubM.ifNonZero v (SubM.emitOp (.ttlWrite 1 1)) (SubM.emitOp (.ttlWrite 1 0))
  SubM.ret []

private def client : Array LinkBlock := #[⟨[],.call 2 1⟩,⟨[],.haltHold⟩]

private def runDiamond (v : Word) := do
  let fn ← diamond.toOption
  let lib ← compileRTFunc #[fn] 2 0 0
  let c ← lib.functions[0]?
  let d ← c.diamond?
  let (sym, im) ← linkProgram (client ++ lib.blocks)
  let addr ← sym.entryPc[2]?
  let entry : NodeState (CohExt BoardKind.master.State) := {ext := {board := {}},rsm := 4}
  let cert ← checkFunctionCall im addr c {entry with tcsMem := entry.tcsMem.set 2 v} 0 (fun _ _ => true)
  return (d.yes.cycles, d.no.cycles, cert.exit.wallClock, cert.exit.ext.board.ttl, cert.fetches)

theorem bothDiamondPaths :
    runDiamond 0 = some (63,63,63,0,21) ∧ runDiamond 1 = some (63,63,63,1,18) := by decide +kernel

private def multiply (op : MulDivOp) := do
  let fn ← (SubM.build 1 (k := .master) do
    let v ← SubM.param 0
    let out ← if usesDivision op then SubM.div v (.literal 3) else SubM.mulLo v (.literal 3)
    SubM.ret [out]).toOption
  let code ← (← compileRTFunc #[fn] 0 0 0).functions[0]?
  return (← code.constBodyCycles?,← code.roundtripCycles?)
theorem pipelineCosts :
    multiply .plo = some (14,34) ∧ multiply .div = some (42,62) := by decide +kernel

private def chargedSink : Except String Unit := do
  let setup : List (RTStmt .master) := [.operands (.arg 0) (.literal 3),.result .plo (.localSlot 0)]
  let row : Placement.Packet .master :=
    ⟨100,0,"product",0,setup,.writeGpioReg 1 (.value (.localSlot 0)),0⟩
  let [p] ← Placement.charge 1 [row] | throw "missing product"
  let allocated ← Placement.allocateFor 1 {} setup
  unless p.setup == allocated.cycles && p.width == 1 && p.setup ≥ mulGap do
    throw "register readiness leaked into physical width"
  if (Placement.charge 1 [{row with before := setup.take 1,issue := .result .plo (.localSlot 0)}]).isOk then
    throw "movable result admitted as physical commit"
  if (PeriodicPlacement.loopBody [(.peripheral (.pdmWrite 1) : RTStmt (.rwg .full))]).isOk then
    throw "state-dependent operation entered counted footer sizing"

example : chargedSink.isOk := by decide +kernel

private def slopeTest (axis : RTMQ.RampMath.RampAxis) (dt : Nat) (x y : Word) : Option Bool := do
  let fn ← (SubM.build 2 (k := .master) do
    let (_,r) ← SubM.linearSlope axis (← SubM.param 0) (← SubM.param 1) ⟨dt⟩
    SubM.ret [r]).toOption
  let c ← (← compileRTFunc #[fn] 2 0 0).functions[0]?
  let b ← c.isoBody?
  let block ← fn.blocks[0]?
  let allocated ← LocalTiming.allocate fn (if fn.leaf then {} else ({} : AllocState).wait 2) block.body
  let .ret vs := block.term | none
  let moves ← moveArgs fn vs
  let scale ← axis.scale? dt
  let value (w : Word) := if axis == .frequency then w.toInt else Int.ofNat (w.truncate 20).toNat
  let expected ← signedRounded? axis.width ((value y-value x)*rampScale scale) dt
  let reg : NodeState (CohExt BoardKind.master.State) := {ext := {board := {}},rsm := 4}
  let entry := {reg with tcsMem := (reg.tcsMem.set 2 x).set 3 y}
  let library ← compileRTFunc #[fn] 2 0 0
  let (sym,im) ← linkProgram (client ++ library.blocks)
  let addr ← sym.entryPc[2]?
  let cert ← checkLinkedCall im addr b entry 0 (fun _ out => out == [expected.signExtend 32])
  return cert.exit.pc == 1 && b.cycles == allocated.cycles + moves.length &&
    b.words.all (fun i => match i with | .mulDiv op _ => !usesDivision op | _ => true)

private def cross (reverse : Bool) : Option Bool := do
  let x ← (Freq.ofUHz (-39600000000000)).toFtw?
  let y ← (Freq.ofUHz 42300000000000).toFtw?
  slopeTest .frequency 127 (if reverse then y else x) (if reverse then x else y)

theorem signedCrossings : cross false = some true ∧ cross true = some true := by decide +kernel

theorem residualCorrection : slopeTest .frequency 127 0x80000000 0x7ffffffe = some true := by
  decide +kernel

theorem fullAmplitude : slopeTest .amplitude 128 0x7ffff 0 = some true ∧
    slopeTest .amplitude 1025 0 0x7ffff = some true := by decide +kernel

private def microHertz (dt : Nat) : Option Bool := do
  let x ← (Freq.ofUHz 29103).toFtw?
  let y ← (Freq.ofUHz 29104).toFtw?
  guard (x == 0 && y == 1)
  slopeTest .frequency dt x y

theorem quantizedBoundary : microHertz 127 = some true ∧ microHertz 128 = some true := by
  decide +kernel

theorem signedHalfTies : slopeTest .frequency 128 0 2 = some true ∧
    slopeTest .frequency 128 2 0 = some true := by decide +kernel

theorem twoLimbDuration : slopeTest .frequency (2^32+1) 0x80000000 0x7fffffff = some true := by
  decide +kernel

private abbrev caps : RwgCaps := ⟨1,1⟩
private abbrev solo : Rig := ⟨#[⟨.rwg caps,0,fun _ => 0⟩]⟩
private def channel := (RfChan.onPort (rig := solo) {board := 0} caps 0).localRt

-- The linked-call fixture deliberately exercises raw allocator packets on
-- board 0, channel 0, with no calibration delays. Preserve its historical
-- issue trace without exposing a second timed RF interface to programs.
private def segment (f : RtVal Freq) (a : RtVal Amp) (ticks : Nat) : SubM (.rwg caps) Unit := do
  let target ← channel.beginRamp f a ⟨ticks⟩
  let entry ← get
  let start ← liftM (Placement.allocate entry {} entry.body.toList)
  channel.set target.freq target.amp target.phase target.phaseReset
  let prepared ← get
  let extra := (prepared.body.extract entry.body.size prepared.body.size).toList
  let some issue := extra.getLast? | throw "missing ramp endpoint"
  modify fun _ => {prepared with body := entry.body}
  let job : Placement.Packet _ := ⟨start.cycles+ticks-1,0,entry.label,0,extra.dropLast,issue,0⟩
  let priced ← liftM (Placement.charge prepared.locals [job])
  discard (Placement.emit 0 0 0 priced start)

open scoped CatSeq.SubM.DSL in
private def trajectory : SubM (.rwg caps) Unit := do
  let f ← SubM.param 0
  let mask ← SubM.param 1
  let src ← f - (16 : UInt32)
  let dst ← f + (24 : BitVec 32)
  SubM.emitOp (.pdmWrite 0x1110)
  channel.set src (0·FS)
  if mask != 0 then
    segment src (0.1·FS) 256
    segment dst (0.1·FS) 512
    segment dst (0·FS) 256
  SubM.ret []

private def twice : CompileM solo Unit := do
  let f ← Tests.MachineFixture.subroutine 0 2 trajectory
  CompileM.runLocalSubroutine f [0x10000,1]
  CompileM.Core.wait ⟨4⟩
  CompileM.runLocalSubroutine f [0x20000,0]

private def runTwice : Option (Nat × Nat × Word × List Nat) := do
  let (_, .island m,env) ← twice.runRTProgram.toOption | none
  let plan ← IslandScheduler.prepare .loopFixed3Word m 0 (env 0).functions 0 0
  let ⟨_,cert⟩ ← IslandChecker.check plan 0 {ext := {board := {}},rsm := 4}
  let result := cert.exit.ext.board
  let captured ← result.captured[0]
  return (cert.calls.length,captured[2].toNat,result.pdm,result.trace.map ObsEvent.cycle)

private def failed (body : SubM (.rwg caps) Unit) (fragment : String) :=
  match SubM.build 1 (SubM.withStage "pickup" body *> SubM.ret []) with
  | .error message => ("[pickup @ block 0, statement 0] " ++ fragment).toList.isPrefixOf message.toList
  | .ok _ => false

private def afterJoin (same : Bool) : SubM (.rwg caps) Unit := do
  SubM.emitOp (.pdmWrite 0x1110)
  let v ← SubM.param 0
  SubM.ifNonZero v (channel.set (.const 0) (0·FS))
    (channel.set (.const (if same then 0 else 1·MHz)) (0·FS))
  let t ← channel.known
  channel.set t.freq (0.125·FS) t.phase t.phaseReset
  segment (1·MHz) (0.125·FS) 256

private def resident := (RfChan.onPort (rig := solo) {board := 0} caps 0
  (safety := .keepNominal (0.1·FS) none)).localRt

private def afterReset (left right : Bool) : SubM (.rwg caps) Unit := do
  let arm := fun flag => channel.set (.const 0) (0·FS) (phaseReset := flag)
  SubM.ifNonZero (← SubM.param 0) (arm left) (arm right)
  SubM.emitOp (.rwgCommit 1 0 0 0)

private def asymmetricStage : SubM (.rwg caps) Unit := do
  let op := SubM.stageLiteral 0 0 0 0 0 0 0
  SubM.ifNonZero (← SubM.param 0) (SubM.emitOp (.rwgStage 0 op)) (pure ())
  SubM.emitOp (.rwgCommit 1 0 0 0)

private def rawRamp : SubM (.rwg caps) Unit := do
  let op := SubM.stageLiteral (RwgControl.control 1) 0 0 1 0 0 0
  SubM.emitOp (.rwgStage 0 op)
  SubM.emitOp (.rwgCommit 1 0 0 0)

private def gatedRamp (a b : Word) : SubM (.rwg caps) Unit := do
  SubM.ifNonZero (← SubM.param 0) (SubM.emitOp (.pdmWrite a)) (SubM.emitOp (.pdmWrite b))
  rawRamp

theorem joinedRampPorts :
    failed rawRamp "ramp requires an open RF port" ∧
    failed (gatedRamp 0x1110 0x1111) "ramp requires an open RF port" ∧
    failed (gatedRamp 0x1111 0x1110) "ramp requires an open RF port" ∧
    (SubM.build 1 (gatedRamp 0x1110 0x1100 *> SubM.ret [])).isOk := by
  decide +kernel

theorem joinedStrobes :
    failed (afterReset true false) "phaseReset PAR_UPD" ∧
    failed (afterReset false true) "phaseReset PAR_UPD" ∧
    (SubM.build 1 (afterReset false false *> SubM.ret [])).isOk ∧
    failed asymmetricStage "branch-dependent uncommitted RWG stage" := by
  decide +kernel

theorem shadowGuards :
    failed (segment (1·MHz) (0·FS) 256) "unknown RF tone" ∧
    failed (discard (channel.known)) "unknown RF tone" ∧
    failed (afterJoin false) "unknown RF tone" ∧
    (SubM.build 1 (afterJoin true *> SubM.ret [])).isOk ∧
    failed (SubM.emitOp (.pdmWrite 0x1110) *> resident.set (.const 0) (0·FS)) "protected tone amplitude" ∧
    failed resident.off "protected RF port" ∧
    failed (channel.set (.const 0) (0·FS) *> segment (.const 0) (0.1·FS) 128) "ramp requires an established open PDM" := by
  decide +kernel

private def armBoundary (mismatch : Bool) : Option (Option Nat × Option Nat × Option Word × Bool) := do
  let fn ← (SubM.build 1 (k := .rwg caps) do
    let v ← SubM.param 0
    SubM.ifNonZero v
      (do SubM.emitOp (.rwgCommit 1 0 0 0); SubM.emitOp (.pdmWrite 0x1110))
      (do SubM.wait 17; SubM.emitOp (.rwgCommit 1 0 0 0)
          SubM.emitOp (.pdmWrite 0x1111)
          SubM.emitOp (.pdmWrite (if mismatch then 0x1111 else 0x1110)))
    SubM.ret []).toOption
  let d ← (← (← compileRTFunc #[fn] 0 0 0).functions[0]?).diamond?
  return (d.boundary.strobe[0].firstNeed,d.boundary.strobe[0].lastRelease,
          d.boundary.finalPdm,d.boundary.preservesOpen[0])

theorem conservativeBoundary :
    armBoundary false = some (some 37,some 65,some 0x1110,false) ∧ armBoundary true = none := by
  decide +kernel

private abbrev masterRig : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
private def dynamicGpio (v : Word) := do
  let pin := (TtlOut.master (r := masterRig) 0 rfl 2).localRt
  let fn ← (SubM.build 1 (k := .master) do pin.set (← SubM.param 0); SubM.ret []).toOption
  let lib ← compileRTFunc #[fn] 2 0 0
  let code ← lib.functions[0]?
  let (sym,im) ← linkProgram (client ++ lib.blocks)
  let entry : NodeState (CohExt BoardKind.master.State) := {ext := {board := {}},rsm := 4}
  let effect ← (← Observation.compileEffect fn code) [v]
  let cert ← checkFunctionCall im (← sym.entryPc[2]?) code {entry with tcsMem := entry.tcsMem.set 2 v} 0
    (fun e _ => observeIsland .master e.board == effect 0 (observeIsland .master entry.ext.board))
  return cert.exit.ext.board.ttl

theorem gpioObservation : dynamicGpio 0 = some 0 ∧ dynamicGpio 17 = some 4 := by decide +kernel

private abbrev rspRig : Rig := ⟨#[⟨.rsp,0,fun _ => 0⟩]⟩
private def dynamicDac : Option Word := do
  let dac := (DacOut.mk (rig := rspRig) 0 rfl 1 0).localRt
  let fn ← (SubM.build 1 (k := .rsp) do dac.set (← SubM.param 0); SubM.ret []).toOption
  let lib ← compileRTFunc #[fn] 2 0 0
  let (sym,im) ← linkProgram (client ++ lib.blocks)
  let code ← lib.functions[0]?
  let entry : NodeState (CohExt BoardKind.rsp.State) := {ext := {board := {}},rsm := 4}
  let value : Word := 0xffabc123
  let effect ← (← Observation.compileEffect fn code) [value]
  let cert ← checkFunctionCall im (← sym.entryPc[2]?) code {entry with tcsMem := entry.tcsMem.set 2 value} 0
    (fun e _ => observeIsland .rsp e.board == effect 0 (observeIsland .rsp entry.ext.board))
  return cert.exit.ext.board.dac[1]

theorem dacObservation : dynamicDac = some 0xbc123 := by decide +kernel

open scoped CatSeq.SubM.DSL in
private def arithmetic := SubM.build (k := .master) 1 do
  let x ← SubM.param 0
  let a ← x + 2
  let b ← (11 : BitVec 32) - a
  let c ← (b * (7 : UInt32)) &&& (63 : BitVec 32)
  let d ← c ||| (1 : UInt32)
  let e ← d ^^^ x
  let l ← e <<< (3 : UInt32)
  let r ← l >>> (2 : BitVec 32)
  if r != 0 then
    SubM.emitOp (.ttlWrite 1 1)
  else
    SubM.emitOp (.ttlWrite 1 0)
  SubM.ret [r]

private def arithmeticResult := do
  let fn ← arithmetic.toOption
  let io : PeripheralSemantics .master Unit := {step := fun _ _ => some ((),none)}
  let (_,results) ← runReference #[fn] io 0 4 [3] ()
  return results

theorem scopedOperators : arithmeticResult = some [80] := by decide +kernel

private def divergentRamp : SubM (.rwg caps) Unit := do
  SubM.emitOp (.pdmWrite 0x1110)
  channel.set (.const 0) (0·FS)
  SubM.ifNonZero (← SubM.param 0) (channel.set (1·MHz) (0·FS)) (pure ())
  segment (2·MHz) (0·FS) 256

theorem divergentEndpoint : failed divergentRamp "unknown RF tone" := by decide +kernel

example : (3 : UInt32) * 5 + 1 = 16 := by decide
#check_failure fun (v : VReg) => v + (1 : UInt32)
#check_failure fun (v : VReg) => v &&& (1 : BitVec 32)

private def lifetimes (count : Nat) : Except String (Bool × Nat) := do
  let fn ← SubM.build (k := .master) 0 do
    let xs ← (List.range count).mapM fun i => SubM.constImm (BitVec.ofNat 32 (i+1))
    let mut sum ← SubM.constImm 0
    for x in xs do sum ← SubM.add sum (.value x)
    let first :: _ := xs | throw "empty fixture"
    SubM.ret [sum,first]
  let some lib := compileRTFunc #[fn] 2 0 0 | throw "live-range library"
  let some (sym,im) := linkProgram (client ++ lib.blocks) | throw "live-range link"
  let some addr := sym.entryPc[2]? | throw "live-range entry"
  let some iso := lib.functions[0]?.bind (·.isoBody?) | throw "live-range body"
  let entry : NodeState (CohExt BoardKind.master.State) := {ext := {board := {}},rsm := 4}
  let expected := BitVec.ofNat 32 (count*(count+1)/2)
  let some _ := checkLinkedCall im addr iso entry 0 (fun _ out => out == [expected,1])
    | throw "slot reuse lost a live output"
  return (fn.leaf,fn.locals)

def check : IO Unit := do
  unless (← IO.ofExcept (lifetimes 7)) == (true,8) &&
      (← IO.ofExcept (lifetimes 8)) == (false,17) do
    throw (IO.userError "wrong eight-slot leaf boundary")
  unless runTwice = some (2,131056,0x1110,[1289,1216,960,937,425,340,84,37]) do
    throw (IO.userError "twoLinkedCalls: unexpected call count, captured frequency, PDM or event trace")

end Tests.UnifiedSeqMV50B
