import RTMQ.Conversion.ScheduleToMachine.Wait

/-! Common issue and writeback contract for allocated scalar writes.
An independent following instruction may occupy the TCS gap. -/
namespace RTMQ.Lowering
open RTMQ.Spec RTMQ.IR

def writeback (independent : Nat) := tcsGap - independent

theorem writeback_safe (n : Nat) : tcsGap ≤ n + writeback n := by
  unfold writeback; omega

inductive RegisterWrite where
  | constant (dst : Reg) (value : Word)
  | alu (op : AluOp) (dst : Reg) (a b : RegOrImm8)
  | result (op : MulDivOp) (dst : Reg)

namespace RegisterWrite

def target : RegisterWrite → Reg
  | .constant d _ | .alu _ d .. | .result _ d => d

def reads (r : Reg) (a b : Option RegOrImm8) : Bool :=
  a == some (.reg r) || b == some (.reg r)

def words : RegisterWrite → List Instr
  | .constant d w => loadImm d w
  | .alu op d a b => [.alu op d a b]
  | .result op d => [.mulDiv op d]

def issue (w : RegisterWrite) := w.words.length - 1
def ready (w : RegisterWrite) := w.issue + 1 + tcsGap

def code (w : RegisterWrite) (overlap : Bool) :=
  w.words ++ Gap.emit .interlock (writeback overlap.toNat)

theorem charged (w : RegisterWrite) (overlap : Bool) :
    codeCycles (w.code overlap) = (w.code overlap).length ∧
    (w.code overlap).length + overlap.toNat = w.ready := by
  cases w with
  | constant d v =>
    simp only [ready,issue,code,words,loadImm]
    by_cases h : shortImm v <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> cases overlap <;> exact ⟨rfl,rfl⟩
  | alu | result => cases overlap <;> exact ⟨rfl,rfl⟩

end RegisterWrite
end RTMQ.Lowering
