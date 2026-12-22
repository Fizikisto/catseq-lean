import RTMQ.Profile.Rig

namespace RTMQ.IR
open RTMQ.Spec

structure IdlePins where
  mask : Word
  value : Word
  deriving DecidableEq

def IdlePins.matches (pins : IdlePins) (value : Word) :=
  value &&& pins.mask == pins.value

/-- Task-wide requirements. Each positive AP0 floor also keeps its physical port open. -/
structure RwgProtection where
  openPorts : List (Fin 4) := []
  floors : List (Fin 128 × Nat) := []

/-- Configuration of a local ADC → MIX → CNV → ACU → MUA → RFG loop.
    The kernel and preload are separate registers in the RSP model. -/
structure RunningServo where
  regs : Vector Word 14
  kernel : Array Word
  preload : BitVec 40

inductive ServoStandby where
  | released (route : Word := 0) (parallelData : BitVec 16 := 0)
      (mua : Vector Word 5 := .replicate 5 0)
  | running (config : RunningServo)

/-- A missing nominal tone denotes a transient generator with AP0=0. -/
structure IdleBoard where
  pins : IdlePins := ⟨0, 0⟩
  direction : Word := 0
  pdm : Word := 0x1111
  nominal : Fin 128 → Option (Word × BitVec 20) := fun _ => none
  protection : RwgProtection := {}
  adc : Word := 0
  bias : Vector Word 4 := .replicate 4 0
  servos : Vector ServoStandby 2 := .replicate 2 .released
  dac : Vector Word 2 := .replicate 2 0

structure IdleInvariant (rig : Rig) where
  board : BoardId rig → IdleBoard

end RTMQ.IR
