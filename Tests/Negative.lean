import Tests.MachineFixture
import Pipeline.RTMQ.Artifact
import Examples.ClosedLoop

namespace Tests.Negative
open RTMQ.Spec RTMQ.IR CatSeq RTMQ.Lowering
open Examples.ClosedLoop (fabric ttlFabric wide)

private def fixed : ParamDomain := ⟨0,0⟩
private abbrev rfRig (caps : RwgCaps) : Rig := ⟨#[⟨.rwg caps,0,fun _ => 0⟩]⟩

private def stage (i : Fin 128) (tone : ToneSpec) : RigidIsland (rfRig .basic) fixed :=
  {logicalDuration := .fixed 32, sites := fun | ⟨0,_⟩ => [⟨.fixed 22,0,.peripheral (RwgOp.rwgStage i tone)⟩]}

theorem basicRejectsMultiToneAndCubic :
    (IslandScheduler.prepare .loopFixed3Word (stage 1 (constTone 1 2 0)) 0 #[] 0 0).isNone ∧
    (IslandScheduler.prepare .loopFixed3Word (stage 0 (cubicRamp 11 12 13 14 1 2 3 4 0))
      0 #[] 0 0).isNone := by decide +kernel

example : ∀ order : Fin 4,
    let ctrl := RwgControl.control order 7
    let t : ToneSpec := {fte := ctrl, ape := ctrl}
    let d : RwgDynTone := {sbg := 0, fteBase := ctrl, apeBase := ctrl}
    t.fitsCaps .f1 = (order == 0) ∧ t.fitsCaps .f1S = decide (order ≤ 1) ∧
    t.fitsCaps .f16MSP ∧ d.valid .f1 = (order == 0) ∧
    d.valid .f1S = decide (order ≤ 1) ∧ d.valid .f16MSP := by decide +kernel

example :
    let stop := fun caps => stopDerivatives 0x11000000 (rampClearOrder caps ({} : SbgShadow (rfRig caps)).active.axes.1.order true)
    stop .f1 = 0x11000000 ∧ stop .f1S = 0x31000000 ∧ stop .f16MSP = 0xf1000000 := by decide

private def strobes (spacing : Nat) : RigidIsland (rfRig .basic) fixed where
  logicalDuration := .fixed 40
  sites
    | ⟨0,_⟩ => [⟨.fixed 0,0,.peripheral (RwgOp.rwgCommit 1 0 0 0)⟩,
                ⟨.fixed spacing,0,.peripheral (RwgOp.rwgCommit 1 0 0 0)⟩]

theorem strobeBoundary :
    (IslandScheduler.prepare .loopFixed3Word (strobes 13) 0 #[] 0 0).isNone ∧
    (IslandScheduler.prepare .loopFixed3Word (strobes 14) 0 #[] 0 0).isSome := by decide +kernel

private def recursive : RTFunc .master :=
  ⟨0,0,#[⟨0,[],.call 0 [] 1⟩,⟨0,[],.ret []⟩]⟩

private def windowed : RTFunc .master := ⟨9,0,#[⟨0,[],.ret []⟩]⟩

theorem rejectRecursionAndOverflow :
    (compileRTFunc #[recursive] 1 0 0).isNone ∧
    (compileRTFunc #[windowed] 1 (4096-50) 0).isSome ∧
    (compileRTFunc #[windowed] 1 (4097-50) 0).isNone := by decide +kernel

theorem ttlWakeOnly :
    let env : RTProgramCompiler.RigEnv (Examples.ClosedLoop.pair .master) := fun _ => {}
    let wake := RTProgram.resyncBarrier (dom := wide) .steady .wake
    (checkRTProgram ttlFabric env wake).isOk ∧
    (checkRTProgram ttlFabric env (.constBranch wake wake)).isOk = false ∧
    (checkRTProgram ttlFabric env (.repeatUntil 2 wake)).isOk = false := by decide +kernel

theorem barrierBudgetEdges :
    let valid := fun lag phase =>
      Barrier.ValidBarrierRoute ⟨.rtlink,{},lag,0,80,0⟩ phase .wake 4 10
    valid 34 .initial ∧ !valid 35 .initial ∧ valid 25 .steady ∧ !valid 26 .steady := by decide

example : RwgCaps.f1 = ⟨1, 0⟩ ∧ RwgCaps.basic = .f1 ∧ RwgCaps.f1S = ⟨1, 1⟩ := by decide

example : RwgCaps.f16MSP = ⟨16, 3⟩ ∧ RwgCaps.full = ⟨32, 3⟩ := by decide

private def aodBank : RfBank (rfRig .f16MSP) 16 := .onPort 0 .f16MSP 1
example : (aodBank.lane 15).sbg.val = 47 := rfl
#check_failure (RfChan.onPort 0 .f16MSP 1 (tone := 16) : RfChan (rfRig .f16MSP))

private abbrev rampCaps := RwgCaps.f1S
private abbrev rampRig := Examples.ClosedLoop.pair (.rwg rampCaps)

private def rf0 : RfChan rampRig := {board := 1, caps := rampCaps, kindEq := rfl, sbg := 0, toneOk := by decide, markPin := some 0}

private def tone (f : Nat) (a : Amp) : CompileM rampRig Unit :=
  CompileM.setTone rf0 (.mhz f) a (.deg 0)

private def arms : CompileM rampRig Unit :=
  CompileM.constBranch (tone 1 (.permille 100)) (tone 2 (.permille 200))

private def ramp : CompileM rampRig Unit :=
  CompileM.rampTo rf0 (.mhz 3) (.permille 150) (.mk 96)

private def rampArtifact (p : CompileM rampRig Unit) :=
  Tests.MachineFixture.image (fabric (.rwg rampCaps) ⟨.rtlink,{},0,0,20,0⟩) p

private def errorText : Except String α → Option String
  | .ok _ => none
  | .error e => some e

theorem divergentShadowsRequireReinitialization :
    errorText (rampArtifact (arms *> ramp)) = some "RF tone shadow is unknown" ∧
    (rampArtifact (arms *> tone 1 (.permille 100) *> CompileM.Core.wait (.mk 64) *> ramp)).isOk := by decide +kernel

theorem retryPreservesKnownShadow :
    errorText (rampArtifact (tone 1 (.permille 100) *> CompileM.repeatUntil 2 (tone 2 (.permille 200)))) =
      some "retry body changes an established RF tone shadow" := by decide +kernel

theorem unitAndWireRejections :
    (Duration.ofPs? 4001).isNone ∧ ((Freq.mhz 130).toFtw?).isNone ∧
    ((Freq.mhz 130).toFtw? 0).isNone ∧ ((Freq.mhz 65).toFtw? 2).isNone ∧
    ¬ PairwiseDisjoint (rf0.endpoints ++ rf0.endpoints) ∧
    ¬ PairwiseDisjoint (rf0.endpoints ++ [(TtlOut.rwg rf0.board rampCaps rfl 0).endpoint]) ∧
    PairwiseDisjoint (rf0.endpoints ++ [(TtlOut.rwg rf0.board rampCaps rfl 1).endpoint]) := by decide

theorem marksMustAgree :
    errorText (commitTogether (board := rf0.board) [RwgCommit.mark 0 true,RwgCommit.mark 0 false]) =
      some "conflicting RWG mark commands" := by decide

theorem disjointPinWritesIgnoreUnmaskedBits (i : BoardId rig) :
    mergeOps i .master (.ttlWrite 1 3) (.ttlWrite 2 0) = .ok (.ttlWrite 3 1) ∧
    mergeOps i (.rwg .f1) (.ttlWrite 1 0) (.ttlWrite 2 3) = .ok (.ttlWrite 3 2) ∧
    mergeOps i .rsp (.extDio 0x30 0x3030) (.extDio 0x3000 0x2000) =
      .ok (.extDio 0x3030 0x2030) := by
  exact ⟨rfl, rfl, rfl⟩

theorem overlappingPinWritesStillCollide (i : BoardId rig) :
    mergeOps i .master (.ttlWrite 1 1) (.ttlWrite 1 1) = .error "same-cycle pin collision" := rfl

example (i : BoardId rig) :
    mergeOps i (.rwg .f1) (.ttlWrite 1 1) (.ttlWrite 1 1) = .error "same-cycle pin collision" ∧
    mergeOps i .rsp (.extDio 0x20 0x20) (.extDio 0x30 0x20) = .error "same-cycle pin collision" ∧
    mergeOps i .rsp (.extDio 0x10 0x2030) (.extDio 0x1000 0x2020) = .ok (.extDio 0x1010 0x10) :=
  ⟨rfl, rfl, rfl⟩

private def rspOutput (pin : Fin 2) (high : Bool) : Option Word := do
  let action : CompileM (Examples.ClosedLoop.pair .rsp) Unit :=
    CompileM.setTtl (.rsp 1 rfl pin) high
  let .ok (_, .island m, _) := action.runRTProgram | none
  let initial := observeIsland .rsp {}
  return (← m.projectAt 0 1 0 initial).latch

theorem rspUsesSoftwareOutputLanes :
    rspOutput 0 true = some 0x30 ∧ rspOutput 1 false = some 0x2000 ∧
    rspOutput 1 true = some 0x3000 := by decide +kernel

end Tests.Negative
