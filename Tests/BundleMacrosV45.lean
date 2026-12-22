import Conversion.CatSeqToRTMQ.Indexed.Lifecycle
import Examples.ClosedLoop

namespace Tests.BundleMacrosV45
open RTMQ.Spec RTMQ.IR CatSeq

private abbrev caps : RwgCaps := ⟨8, 3⟩

private abbrev rig := Examples.ClosedLoop.pair (.rwg caps)


private abbrev Program := ProgramM rig Unit

structure Source (r : Rig) where
  tone : RfChan r
  gate : TtlOut r
  deriving Bundle, PatchableBundle

structure Panel extends Source rig where
  bank : RfBank rig 2
  deriving Bundle, PatchableBundle

structure Rack where
  panel : Panel
  trigger : TrigIn rig
  deriving Bundle, PatchableBundle

structure Empty (r : Rig) where
  deriving Bundle, PatchableBundle

structure BareEmpty where

/-- error: cannot infer Rig for Tests.BundleMacrosV45.BareEmpty: add a (rig : Rig) parameter -/
#guard_msgs in
deriving instance Bundle for BareEmpty

/-- error: cannot infer Rig for Tests.BundleMacrosV45.BareEmpty: add a (rig : Rig) parameter -/
#guard_msgs in
deriving instance PatchableBundle for BareEmpty

#check_failure (inferInstance : Bundle rig BareEmpty)

#check_failure (inferInstance : PatchableBundle rig BareEmpty)

structure MixedRig (r : Rig) where
  line : TtlOut rig

/-- error: Tests.BundleMacrosV45.MixedRig.line belongs to a different Rig -/
#guard_msgs in
deriving instance Bundle for MixedRig

private def source : Source rig := {
  tone := RfChan.onPort 1 caps 1
  gate := { pin := .master 0 (pin := 1) } }

private def bank : RfBank rig 2 := RfBank.onPort 1 caps 2 (baseTone := 3)

private def rack : Rack := {
  panel := { toSource := source, bank }
  trigger := { board := 0, source := .gpio 8 } }

private def direct : RfChan rig := { board := 1, caps, sbg := 32 }

example : source.tone = direct ∧ source.tone.sbg.val = 32 ∧ (bank.lane 1).sbg.val = 68 := by
  decide

example : Bundle.leaves rack ==
    [.rfChan source.tone, .ttlOut source.gate, .rfChan (bank.lane 0), .rfChan (bank.lane 1),
      .readOnly (.input 0 (.gpio 8))] := by decide +kernel

example : (Bundle.leaves (Empty.mk : Empty rig)).isEmpty := by decide

#check_failure (RfChan.onPort 1 caps 1 (tone := 32) : RfChan rig)

#check_failure (RfBank.onPort 1 caps 0 (baseTone := 7) : RfBank rig 2)

#check_failure ({ board := 0, caps, sbg := 0 } : RfChan rig)

#check_failure ({ trigger := true } : Rack.Patch)

private def input (pin : Nat) (valid : pin < 32 := by decide) : TrigIn rig :=
  { board := 0, source := .gpio pin valid }

private def lowPin : TtlOut rig := .master 0 (p := 0)

private def byteConflict (lines : List (BundleAtom rig)) := match dedupAtoms lines with
  | .error msg => msg == "Master GPIO byte direction conflict: board 0, byte 0"
  | .ok _ => false

example : Bundle.verifyDisjoint (input 8, lowPin) ∧
    (dedupAtoms (Bundle.leaves (lowPin, input 8))).isOk ∧
    byteConflict (Bundle.leaves (input 2, lowPin)) ∧
    byteConflict (Bundle.leaves (lowPin, input 2)) := by decide +kernel

private def sharedPad := Bundle.endpoints (input 0, lowPin)

example : !hasUniqueEndpoints sharedPad ∧ !sortedKeys sharedPad ∧ !sortedKeys sharedPad.reverse ∧
    !(dedupAtoms (Bundle.leaves (input 0, lowPin))).isOk ∧
    !(dedupAtoms (Bundle.leaves (input 8, input 8))).isOk := by decide +kernel

private def rwgInput : TrigIn rig := { board := 1, source := .gpio 2 }

private def marked : RfChan rig := { source.tone with markPin := some 2 }

example : PairwiseDisjoint sharedPad := by
  simp [PairwiseDisjoint, sharedPad, Bundle.endpoints, Bundle.leaves, BundleAtom.endpoints,
    lowPin, input, BundleAtom.endpoint, TtlOut.endpoint, TtlOut.master, TtlPin.board, TtlPin.index]

example : !(Bundle.verifyDisjoint (input 0, lowPin)) ∧
    !(Bundle.verifyDisjoint (input 2, lowPin)) ∧
    !(Bundle.verifyDisjoint (lowPin, (marked, rwgInput))) ∧
    !(Bundle.verifyDisjoint (marked, TtlOut.rwg (r := rig) 1 caps (p := 2))) ∧
    Bundle.verifyDisjoint ((input 8, lowPin), (marked, input 9)) ∧
    Bundle.verifyDisjoint (marked, input 2) ∧
    !(Bundle.verifyDisjoint (lowPin, lowPin)) ∧
    (dedupAtoms (Bundle.leaves (lowPin, lowPin))).isOk := by decide +kernel

example : !(Bundle.verifyDisjoint (marked, rwgInput)) ∧
    !(dedupAtoms (Bundle.leaves (rwgInput, marked))).isOk ∧
    Bundle.verifyDisjoint (rwgInput, TtlOut.rwg (r := rig) 1 caps (p := 3)) := by decide +kernel

example : (input 8).config.source.mask = 0x80 ∧
    ({ board := 0, source := .trg1 } : TrigIn rig).config.source.mask = 0x100 ∧
    ({ board := 0, source := .trg0 } : TrigIn rig).config.source.mask = 0x200 := by decide

#check_failure ({ board := 0 } : TrigIn rig)

#check_failure ({ board := 0, source := .gpio } : TrigIn rig)

#check_failure ({ board := 1, source := .trg1 } : TrigIn rig)

#check_failure ({ board := 0, source := .gpio 32 } : TrigIn rig)

#check_failure ({ board := 1, source := .gpio 4 } : TrigIn rig)

structure Timing (r : Rig) where
  first : TtlOut r
  hold : Duration
  second : TtlOut r

derive_bundle Timing [.second, .first]

structure View where
  timing : Timing rig
  enable : TtlOut rig
  hold : Duration

instance : Bundle rig View := bundle_via [.enable, .timing]

private def lines : Timing rig := ⟨source.gate, 1·us, { pin := .master 0 (pin := 2) }⟩

private def view : View := ⟨lines, { pin := .master 0 (pin := 3) }, 2·us⟩

example : (Bundle.namedLeaves view).map Prod.fst =
    ["enable", "timing.second", "timing.first"] := by decide +kernel

example : Bundle.leaves view == [.ttlOut view.enable, .ttlOut lines.second, .ttlOut lines.first] ∧
    ((Bundle.reset view : CompileM rig Unit) *> CompileM.Core.wait (2·us) *> Bundle.shutdown view).runRTProgram.isOk := by
  decide +kernel

private abbrev enableOnly : Bundle rig View := bundle_via [.enable]

example : enableOnly.leaves view == [.ttlOut view.enable] := by decide

private def tune : TonePatch := { freq := +1.16076·MHz, amp := 0.08·FS }

example : tune.freq? = some (+1.16076·MHz) ∧ tune.amp? = some (0.08·FS) := by decide

private def retune (p : TonePatch) := { p with freq := -1·MHz }

example : (retune tune).amp? = tune.amp? := by decide

private def preset : Panel.Patch := { tone := { amp := 0.08·FS }, gate := true }

private def update : Program :=
  rack.set { panel := { preset with gate := false } }

private def image (action : Program) : Option (List Instr × List Instr) := do
  let fab := Examples.ClosedLoop.fabric (.rwg caps) ⟨.rtlink, {}, 0, 0, 20, 0⟩
  let compiled ← (compileSeqLinked fab <| do
    source.tone.set (1·MHz) (0.1·FS)
    CatSeq.wait (2·us)
    action).toOption
  return (← (compiled.imagesAt 0 0).toList.mapM decode,
    ← (compiled.imagesAt 0 1).toList.mapM decode)

private def reference : Program := do
  source.tone.update { amp := 0.08·FS }
  source.gate.set false

private def identicalImage (a b : Program) := (image a).any fun actual =>
  (image b).any fun expected => actual == expected

example : identicalImage update reference ∧ identicalImage (rack.set {}) (pure ()) ∧
    identicalImage (rack.set { panel := { tone := {} } }) (pure ()) := by decide +kernel

private def scan : Program := do
  stage "scan" do
    par
      | source.tone.rampFreqTo (+1.16076·MHz) (10·us)
      | at 2·us do source.gate.pulse (1·us)

private def scanTiming : Option (Nat × List Nat) := do
  let program : Program := do
    source.tone.set (1·MHz) (0.1·FS)
    CatSeq.wait (2·us)
    scan
  let (_, .island island, _) ← (ProgramM.lower program).runRTProgram.toOption | none
  return (island.logicalDuration.eval 0, (island.sites 0).map fun s => s.desired.eval 0)

example : (image scan).isSome ∧ scanTiming = some (3000, [1000, 1250]) := by decide +kernel

private def bankPatch : Program := do
  (bank.lane 0).set (1·MHz) (0.1·FS)
  CatSeq.wait (2·us)
  rack.set { panel := { bank := #[{ freq := +1.16076·MHz }] } }

example : (image bankPatch).isSome ∧
    !(ProgramM.lower (rack.set { panel := { bank := #[{}, {}, {}] } } : Program)).runRTProgram.isOk := by decide +kernel

private abbrev analogRig := Examples.ClosedLoop.pair .rsp

structure Analog where
  out : DacOut analogRig
  deriving Bundle, PatchableBundle

example : (ProgramM.lower ((Analog.mk { board := 1, channel := 0 }).set { out := 23 } :
    ProgramM analogRig Unit)).runRTProgram.isOk := by decide +kernel

end Tests.BundleMacrosV45
