import RTMQ.Assembly.Communication
import RTMQ.Conversion.ScheduleToMachine.Wait

namespace RTMQ.Assembly.ClockData
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

/-- MSB first: start, four-bit command, complemented command and stop. -/
def encodeFrame (n : Fin 16) := 512 + 32*n.val + 2*(15-n.val)

def decodeFrame (bits : Nat) : Option (Fin 16) :=
  let n := Fin.ofNat 16 (bits/32)
  if bits == encodeFrame n then some n else none

theorem roundtrip (n : Fin 16) : decodeFrame (encodeFrame n) = some n := by
  exact (by decide : ∀ k, decodeFrame (encodeFrame k) = some k) n

theorem valid {bits : Nat} {n : Fin 16} (ok : decodeFrame bits = some n) :
    bits = encodeFrame n := by
  simp only [decodeFrame,beq_iff_eq] at ok
  split at ok
  · cases ok; assumption
  · contradiction

def symbols := 10
def quarter := 32
def width := symbols * 4 * quarter

/-- The bound includes edge detection and wake latency, path skew and
    accumulated sampling drift over the entire frame, in receiver ticks. -/
def fits (early late : Nat) := early < quarter && late < quarter

theorem within_phase {early late : Nat} (ok : fits early late) (phase t : Nat)
    (lo : phase + quarter ≤ t + early) (hi : t ≤ phase + quarter + late) :
    phase < t ∧ t < phase + 2*quarter := by
  simp [fits] at ok
  omega

private def advance (tick : Nat) : Code Unit := do
  let cost := codeCycles (← get).pending.toList
  unless cost ≤ tick do throw "GPIO sample deadline missed"
  emit (linearWait (tick-cost))

private def extract (dest word : Reg) (pin : Nat) : Code Unit := do
  alu .shr dest word (.imm (BitVec.ofNat 8 pin))
  alu .and_ dest dest (.imm 1)

/-- Arm once on the initial rising edge, then sample both phases at
    fixed offsets. Read GPIO levels, never the event mask as payload.
    Any sampled framing error sets a bit above the command nibble. -/
def receive (caps : FlexCaps) (clock data : Nat) : Code Reg := do
  unless clock < min 32 caps.nDio && clock != data do throw "invalid Clock/Data pair"
  configureFlexInput caps data
  discard (waitFlexEdge clock true none)
  let bits ← variableReg 0
  let bad ← variableReg 0
  let word ← slot
  let bit ← slot
  for j in [:symbols] do
    advance (4*j*quarter + quarter)
    readCSR word 0x16
    extract bit word data
    alu .shl bits bits (.imm 1)
    alu .bor bits bits (.reg bit)
    extract bit word clock
    alu .xor_ bit bit (.imm 1)
    alu .bor bad bad (.reg bit)
    advance (4*j*quarter + 3*quarter)
    readCSR word 0x16
    extract bit word clock
    alu .bor bad bad (.reg bit)
  let opcode ← slot
  alu .shr opcode bits (.imm 5)
  alu .and_ opcode opcode (.imm 15)
  alu .xor_ bit opcode (.imm 15)
  alu .shl bit bit (.imm 1)
  alu .bor word opcode (.imm 16)
  alu .shl word word (.imm 5)
  alu .bor word word (.reg bit)
  alu .xor_ word word (.reg bits)
  alu .bor bad bad (.reg word)
  alu .shl bad bad (.imm 4)
  alu .bor opcode opcode (.reg bad)
  return opcode

end RTMQ.Assembly.ClockData
