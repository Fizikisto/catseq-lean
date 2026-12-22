import CatSeq.Wiring

namespace Tests.Wiring
open CatSeq RTMQ.Spec RTMQ.IR

private abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.rwg .f16MSP,0,fun _ => 0⟩]⟩

structure Beam (r : Rig) where
  rf : RfChan r
  shutter : TtlOut r
  deriving Bundle

structure Grabber (r : Rig) where
  clock : TrigIn r
  dataPin : TrigIn r
  deriving Bundle

structure Panel (r : Rig) where
  beam : Beam r
  inputs : Grabber r
  bank : RfBank r 2
  settling : Duration

derive_bundle Panel [.beam, .inputs, .bank]

private def panel : Panel rack where
  beam := ⟨RfChan.onPort 1 .f16MSP 0, .master 0 (p := 8)⟩
  inputs := ⟨{board := 0, source := .gpio 0}, {board := 0, source := .gpio 1}⟩
  bank := RfBank.onPort 1 .f16MSP 1
  settling := 1·us

example : Bundle.verifyDisjoint panel ∧ (Bundle.endpoints panel).length = 6 ∧
    !(Bundle.verifyDisjoint (panel, panel.inputs.clock)) := by decide +kernel

example : (Bundle.namedLeaves panel).map Prod.fst =
    ["beam.rf", "beam.shutter", "inputs.clock", "inputs.dataPin", "bank[0]", "bank[1]"] :=
  by decide +kernel

example : (Bundle.namedLeaves [panel.beam, panel.beam]).map Prod.fst =
    ["[0].rf", "[0].shutter", "[1].rf", "[1].shutter"] := by decide +kernel

example : (Bundle.namedLeaves (panel.beam, panel.bank)).map Prod.fst =
    ["fst.rf", "fst.shutter", "snd[0]", "snd[1]"] := by decide +kernel

private def swapped : Panel rack :=
  { panel with inputs := ⟨panel.inputs.dataPin, panel.inputs.clock⟩ }

example : Bundle.verifyDisjoint swapped ∧
    (Bundle.namedLeaves swapped != Bundle.namedLeaves panel) := by decide +kernel

structure Mixed (r : Rig) where
  output : TtlOut r
  other : Grabber rack

/-- error: Tests.Wiring.Mixed.other belongs to a different Rig -/
#guard_msgs in
deriving instance Bundle for Mixed

end Tests.Wiring
