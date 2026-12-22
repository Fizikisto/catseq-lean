import Tests.MachineFixture
import Examples.ClosedLoop
import Conversion.CatSeqToRTMQ.Indexed.Point

namespace Tests.FrontendV42
open Lean RTMQ.Spec RTMQ.IR CatSeq
open Pulses.Rwg
run_cmd do
  let env ← getEnv
  for leaf in ["Scan" ++ "Grid", "Scan" ++ "Axis", "compile" ++ "Scan" ++ "Grid"] do
    if env.contains (.str `CatSeq leaf) then throwError "unexpected host declaration {leaf}"

private abbrev caps : RwgCaps := ⟨8,3⟩
private abbrev rig := Examples.ClosedLoop.pair (.rwg caps)
private abbrev Program := CompileM rig
private def bank (p : Fin 4 := 0) : RfBank rig 8 := {board := 1, caps, kindEq := rfl, port := p}
private def ch (k : Fin 8) := (bank 0).lane k
private def tone (n := 1) : StaticTone := {freq := .mhz n, amp := .permille 100}
private def ttl : TtlOut rig := .master 0 rfl 7
private def pause (n := 256) : Program Unit := CompileM.Core.wait (.mk n)
private def set (k : Fin 8) (reset := false) : Program Unit := setStaticTone (ch k) {(tone 1) with phaseReset := reset}
private def prepare : Program Unit := CompileM.stageStatic (ch 0) (tone 1)
private def beginRamp : Program Unit := startLinearRamp (ch 0) (.mhz 2) (.permille 200) (.mk 256)
private def stop : Program Unit := stopRamp (ch 0)
private def failWith (p : Program Unit) (msg : String) := match p.runRTProgram with
  | .error e => (List.range (e.toList.length+1)).any fun n => msg.toList.isPrefixOf (e.toList.drop n)
  | _ => false
private def boundaries := [pure (),CompileM.resyncBarrier .steady].all fun boundary =>
  failWith (CompileM.withLabel "staging" prepare *> boundary) "staging" &&
  failWith (prepare *> boundary) "uncommitted" &&
  failWith (set 0 *> pause *> beginRamp *> boundary) "unstopped"
private def foreground := (set 0 *> pause *> beginRamp *> pause 64 *>
  ProgramM.lower (ttl.pulse (.mk 32)) *> pause 160 *> stop).runRTProgram.isOk
theorem dualBufferBoundaries : boundaries ∧ foreground := by decide +kernel

private def specs (p : Program Unit) : Except String (List (Nat × ToneSpec)) := do
  let (_, .island m, _) ← p.runRTProgram | throw "expected island"
  return (m.sites 1).filterMap fun row => match row.op with
    | .peripheral (.rwgStage idx spec) => some (idx.val,spec)
    | _ => none
private def code (p : Program Unit) : Except String (List Instr) := do
  let fab := Examples.ClosedLoop.fabric (.rwg caps) ⟨.rtlink,{},0,0,20,0⟩
  let artifact ← Tests.MachineFixture.image fab p
  let some ops := (artifact.imagesAt 0 1).toList.mapM decode | throw "invalid instruction"
  return ops
private def commits (p : Program Unit) := (code p).toOption.map fun ops => ops.countP fun
  | .amk a .. => a == sbgAddr
  | _ => false
private def together : Program Unit := do
  CompileM.withLabel "shared port" do
    CompileM.parallelActions [set 0, set 1, CompileM.setTtl ttl true]
private def ramps : Program Unit := do
  CompileM.parallelActions [
    rampTo (ch 0) (.mhz 3) (.permille 200) (.mk 256),
    rampTo (ch 1) (.mhz 2) (.permille 250) (.mk 256)]
private def async (act : Program Unit) : Program Unit :=
  CompileM.parallelActions [act,pause 96 *> set 1]
private def capture : Program Unit := CompileM.commitRf (ch 0) [.strobe (ch 0)]
private def portMatrix := commits together == some 1 && commits (together *> pause *> ramps) == some 3 &&
  (async (set 0)).runRTProgram.isOk && (prepare *> pause *> capture).runRTProgram.isOk &&
  failWith (async (set 0 true)) "phaseReset" &&
  failWith (set 0 *> pause *> async (beginRamp *> pause *> stop)) "mid-ramp" &&
  failWith (async (prepare *> pause *> capture)) "premature" &&
  failWith (prepare *> pause *> prepare *> capture) "overwritten" &&
  failWith (set 0 *> pause 13 *> CompileM.commitRf (ch 1) [.strobe (ch 1)]) "spacing" &&
  failWith (set 0 true *> CompileM.resyncBarrier .steady *> set 1) "phaseReset"
theorem portCaptureMatrix : portMatrix := by decide +kernel

private def pdmWords (p : Program Unit) := (code p).toOption.map fun ops => ops.filterMap fun
  | .clo a v _ => if a == pdmAddr then some v.toNat else none
  | _ => none
private def hardPulse : Program Unit := ProgramM.lower <| (ch 0).pulse (.mk 8)
private def pdmMatrix := pdmWords hardPulse == some [0x1110,0x1111] && commits hardPulse == some 0 &&
  pdmWords (CompileM.parallelActions [ProgramM.lower (bank 1).on,rfOn (ch 0)] *> pause 8 *> ProgramM.lower (bank 1).off) ==
    some [0x1100,0x1110] &&
  failWith (rfOn (ch 0) *> hardPulse) "closed port" && failWith (rfOn (ch 0) *> rfOff (ch 0)) "conflicting" &&
  [beginRamp,rampTo (ch 0) (.mhz 2) (.permille 200) (.mk 256)].all fun p =>
    failWith (rfOff (ch 0) *> p) "rfOn"
theorem pdmSwitching : pdmMatrix := by decide +kernel
private def four := (List.range 4).map fun i => tone (i+1)
private def grid : Program Unit := setBankGrid (bank 0) four
private def patch : TonePatch := {amp? := some (.permille 250)}
private def dirty := (specs (grid *> pause *> ProgramM.lower ((bank 0).update [(2,patch)]))).toOption.any fun rows =>
  rows.map Prod.fst == [0,1,2,3,2] && rows.getLast?.any fun (_,s) =>
    -- The first grid established all derivatives as zero. AP0 reuses that
    -- same APE word, so no amplitude control or derivative row is reissued.
    s.fte == 0 && s.ape == 0xf1000000 && s.ap0 == (Amp.permille 250).toAp0
private def flagMatrix := dirty && (specs (set 0 *> pause *> updateTone (ch 0) {})).toOption.any (·.length == 1) &&
  (specs (set 0 *> pause *> set 0 true)).toOption.any (fun rows => rows.map (fun r => r.2.fte.getLsbD 4) == [false,true]) &&
  (specs (set 0 *> pause *> Pulses.Rwg.rampFreqTo (ch 0) (.mhz 3) (.mk 256))).toOption.any
    (fun rows => rows[1]?.any fun (_,s) => s.ape == 0 && s.loadedSubfiles == 2)
private def stageWordCount (p : Program Unit) := (code p).toOption.map fun ops => ops.countP fun
  | .sfs addr .. => addr == fteAddr
  | .chi addr .. | .clo addr .. => pofAddr ≤ addr && addr ≤ ap3Addr
  | _ => false
theorem loadEnables : flagMatrix := by decide +kernel
theorem machineWordSavings :
    stageWordCount (grid *> pause *> ProgramM.lower ((bank 0).update [(2,patch)])) = some (4*22 + 4) ∧
    stageWordCount (grid *> pause *> ProgramM.lower ((bank 0).update [(0,patch),(1,patch),(2,patch),(3,patch)])) =
      some (4*22 + 4*4) := by decide +kernel

private def antiGhost := (specs (grid *> pause *> setBankGrid (bank 0) [tone 5,tone 6])).toOption.any fun rows =>
  rows.map Prod.fst == [0,1,2,3,0,1,2,3] && (rows.drop 6).all (fun (_,s) => s.ap0 == 0 && s.ape != 0)
private def knot (a b : Freq) : MultiPolyKnot 8 :=
  let s : PolySegment := ⟨.us 10,.smooth a b,.const (.permille 100),.zero⟩
  ⟨s.duration,[(0,s),(1,s)]⟩
private def knots : Program Unit := piecewiseBankRamp (bank 0) [knot (.mhz 1) (.mhz 2),knot (.mhz 2) (.mhz 3)]
theorem bankTransitions : antiGhost ∧ commits knots = some 3 := by decide +kernel

private def calibrated : Program Unit := do
  let path := {(ch 0) with pdmDelay := .mk 80, sbgDelay := .mk 8}
  rfOn path
  setStaticTone path (tone 1)
private def deadlines := (calibrated.runRTProgram).toOption.any fun result => match result.2.1 with
  | .island m => (m.sites 1).map (fun s => s.desired.eval 0) == [0,72,72]
  | _ => false
private def cubic : Program Unit := piecewisePolyRamp (ch 0) [
  ⟨.mk 128,.const (.mhz 1),.cubic .zero 32 64 (-32) (.ratio 64 0x7ffff),.zero⟩]
private def derivatives := (specs cubic).toOption.any fun rows =>
  rows.head?.any fun (_,s) => s.ape == 0xF9200000 && s.ap1.toInt == 128 &&
    s.ap2.toInt == 2048 && s.ap3.toInt == -12288
theorem calibratedDeadlinesAndCubic : deadlines ∧ derivatives := by decide +kernel

private def crossIsland := pdmWords (ProgramM.lower (bank 1).on *> CompileM.flushIsland *> rfOn (ch 0)) ==
    some [0x1101,0x1100] &&
  failWith (CompileM.constBranch (pure ()) (ProgramM.lower (bank 1).on) *> rfOn (ch 0)) "unknown sibling PDM" &&
  failWith (set 0 *> pause *> CompileM.parallelActions [rfOff (ch 0),beginRamp *> pause *> stop]) "parallel PDM"
private def bankPatches := commits (grid *> pause *> ProgramM.lower ((bank 0).rampAmp
  [(0,.permille 200),(2,.permille 300)] (.mk 256))) == some 3 &&
  commits (grid *> pause *> setBankGrid (bank 0) four) == some 1 &&
  failWith (setBankGrid (bank 0) (List.replicate 9 (tone 1))) "too many" &&
  failWith (set 0 *> updateTone (ch 0) {freq? := some (125·MHz)}) "tuning range"
theorem stateAndBankGuards : crossIsland ∧ bankPatches := by decide +kernel

private def checkGrid : Except String Unit := do
  let clear : Program Unit := ProgramM.lower ((bank 0).setGrid [])
  let keep : Program Unit := ProgramM.lower ((bank 0).setGrid [] false)
  let arm (n : Nat) := setBankGrid (bank 0) [tone n] *> pause
  let split := CompileM.constBranch (arm 10) (arm 12)
  let key := WireEndpoint.generator (ch 0).board (ch 0).sbg
  let reject (p : Program Unit) (expected : String) : Except String Unit := do
    let .error why := p.run {} | throw s!"accepted {expected}"
    unless why.contains expected do throw s!"expected {expected}, got {why}"
  let held (reset : Bool) : Program Unit :=
    setStaticTone (ch 1) {freq := 1·MHz, amp := .zero, phase := 0.25·turn, phaseReset := reset}
  let live := held false *> pause *> startLinearRamp (ch 1) 2·MHz .zero 10·us *> pause 2500
  let reset := held true *> pause *> setBankGrid (bank 0) [tone 2]
  let cleared ← specs (live *> clear)
  let [_,_,(1,stop)] := cleared | throw "missing stop on a silent ramp"
  unless stop.fte.getLsbD 29 && stop.ft1 == 0 && stop.ap0 == 0 &&
      some stop.ft0 == (2·MHz).toFtw? do throw "bad silent ramp endpoint"
  let [_,_,(1,clean)] ← specs reset | throw "missing sibling reset clear"
  unless !clean.fte.getLsbD 4 && clean.pof == (0.25·turn).toPof do
    throw "wrong phase after clearing an armed sibling"
  unless (← specs (held false *> pause *> clear)).length == 1 do
    throw "steady zero with phase should stay silent"
  let resident : RfBank rig 1 :=
    {board := 1, caps, kindEq := rfl, port := 0, safety := .keepNominal 0.05·FS}
  let guarded := setBankGrid resident []
  reject guarded "unused protected lane"
  let zero := setStaticTone (ch 0) {freq := 1·MHz, amp := .zero} *> pause
  reject (zero *> guarded) "inconsistent physical calibration"
  reject (rfOn (resident.lane 0) *> pause *> clear) "unused protected lane"
  let sibling := {(ch 1) with safety := .keepNominal 0.05·FS}
  reject (rfOn sibling *> pause *> zero *> guarded) "protected tone amplitude"
  reject (split *> clear) "unknown mute frequency"
  reject (CompileM.constBranch (arm 10) (pause) *> clear) "unknown mute frequency"
  reject (CompileM.Internal.invalidate [key] *> clear) "unknown mute frequency"
  reject (prepare *> clear) "uncommitted RF tone"
  reject (prepare *> piecewiseBankRamp (bank 0) [knot (.mhz 1) (.mhz 2)]) "uncommitted ramp entry"
  reject (CompileM.repeatUntil 2 (clear *> pause *> arm 10)) "retry changes an unused grid lane"
  reject (CompileM.repeatUntil 2 (CompileM.constBranch clear (pure ()) *> arm 10))
    "retry changes an unused grid lane"
  reject (pause *> clear *> CompileM.Core.withLead 4·ns (set 0)) "out-of-order endpoint access"
  reject (CompileM.parallelActions [clear, set 0]) "parallel writes share an endpoint"
  let (_,ignored) ← (split *> keep).run {}
  unless (ignored.sites 1).isEmpty do throw "clearUnused opt-out touched a lane"
  let (_,cold) ← (clear *> clear).run {}
  unless (cold.sites 1).isEmpty do throw "cold grid emitted a tone"
  let (_,warm) ← (CompileM.constBranch (arm 10) (arm 10) *> clear *> pause *> clear).run {}
  let some (_,.held t) := ((warm.shadow.lookup key).getD {}).sbg.active.tone
    | throw "missing post-join mute"
  unless t.freq == .mhz 10 && t.amp == .zero && (warm.sites 1).length == 2 do
    throw "common frequency should produce exactly one mute"
  discard ((CompileM.repeatUntil 2 (keep *> pause *> arm 10)).run {})
  discard ((CompileM.parallelActions [set 0,keep]).run {})

def check : IO Unit := do
  IO.ofExcept checkGrid
  for (label,ok) in [("island boundaries",boundaries && foreground),("shared port",portMatrix),
      ("PDM",pdmMatrix),("load enables",flagMatrix),("anti-ghosting",antiGhost),("bank knots",commits knots == some 3),
      ("calibrated paths",deadlines),("derivatives",derivatives),("state and bank guards",crossIsland && bankPatches)] do
    unless ok do throw (IO.userError s!"frontend regression: {label}")
end Tests.FrontendV42
