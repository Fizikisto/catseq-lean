import RTMQ.Controller.Dispatch
import RTMQ.Controller.Model

namespace RTMQ.Controller
open RTMQ.Spec

/-- The emitted comparison is unsigned. The following NOP leaves the
    comparison result available for the mask or the indirect branch. -/
theorem range_instructions (d x bound : Reg) (s : Assembly.Driver) :
    (inRange d x bound).run s = .ok ((),{s with pending := s.pending ++
      #[.alu .csb d (.reg x) (.reg bound), .nop .next]}) := rfl

private def mask (p : Bool) : Word := if p then -1 else 0

private theorem mask_and (a b : Bool) :
    aluValue .and_ (mask a) (mask b) = mask (a && b) := by
  cases a <;> cases b <;> rfl

theorem range_value (x : Word) (limit : Nat) (fits : limit < 2^32) :
    aluValue .csb x (BitVec.ofNat 32 limit) =
      if decide (x.toNat < limit) then -1 else 0 := by
  simp [aluValue, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

/-- ALU evaluation with the deposited command words as inputs. Register
    readiness, communication and scheduling are checked by image replay. -/
def selectionMask (c : Command) (abi : Protocol) (slots : Nat) (epoch : Word) : Word :=
  let current := aluValue .equ (aluValue .add epoch 1) c.epoch
  let opcode := aluValue .csb c.opcode (BitVec.ofNat 32 (slots+1))
  let args := aluValue .equ c.argsEpoch c.epoch
  let count := aluValue .csb c.count (BitVec.ofNat 32 (abi.capacity+1))
  aluValue .and_ (aluValue .and_ (aluValue .and_ current opcode) args) count

theorem selection_correct (c : Command) (abi : Protocol) (slots : Nat) (epoch : Word)
    (fits : slots+1 < 2^32) :
    selectionMask c abi slots epoch = if c.valid abi slots epoch then -1 else 0 := by
  have cap : abi.capacity+1 < 2^32 := by have := abi.capacityFits; omega
  unfold selectionMask
  rw [range_value _ _ fits, range_value _ _ cap]
  change aluValue .and_ (aluValue .and_ (aluValue .and_
    (mask (epoch + 1 == c.epoch)) (mask (decide (c.opcode.toNat < slots+1))))
    (mask (c.argsEpoch == c.epoch))) (mask (decide (c.count.toNat < abi.capacity+1))) = _
  rw [mask_and, mask_and, mask_and]
  simp [mask, Command.valid, Nat.lt_succ_iff, and_assoc]
  split <;> split <;> first | rfl | grind

theorem stop_mask (remaining : Word) :
    aluValue .and_ (aluValue .neq remaining 0) (aluValue .equ 1 0) = 0 := by
  simp [aluValue]

end RTMQ.Controller
