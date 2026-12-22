import RTMQ.Checker.Scan.State
namespace RTMQ.Lowering.Scan
open RTMQ.Spec

def Preserved (d e : Data) := ∀ i : Nat, i ∉ [2,3,29,224,225,226,227,228,229] →
  e.mem.getD i 0 = d.mem.getD i 0

theorem Preserved.trans {d e f : Data} (a : Preserved d e) (b : Preserved e f) :
    Preserved d f := fun i h => (b i h).trans (a i h)

theorem put_cell (d : Data) (r : Reg) (v : Word) (i : Nat) :
    (d.put r v).mem.getD i 0 = if i = addr r then v else d.mem.getD i 0 := by
  by_cases h : i = addr r
  · subst i
    have hr : addr r < 4096 := by have := r.isLt;unfold addr;split <;> omega
    simp [Data.put,Vector.getD,Vector.set!,hr]
  · simp [Data.put,Vector.getD,Vector.set!,h,Ne.symm h]

theorem logged_mem (d : Data) (t : Nat) (a b : Word) :
    (logged d t a b).mem = d.mem := rfl
theorem pulse_mem (d : Data) (t n : Nat) : (pulse d t n).mem = d.mem := rfl

theorem protected_cells (d : Data) (p t : Nat) (w n a b : Word) :
    Preserved d (result d p t w n a b) := by
  intro i h
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  obtain ⟨h2,h3,h29,h224,h225,h226,h227,h228,h229⟩ := h
  simp only [result,post,polled,recorded,logged_mem,progress,active,pulse_mem,
    row,load,put_cell]
  simp +ground only [addr,↓reduceIte,h2,h3,h29,h224,h225,h226,h227,h228,h229]

theorem started (d : Data) (a b : Word) : Preserved d ((d.put 36 a).put 37 b) := by
  intro i h
  have h228 : i ≠ 228 := by rintro rfl;exact h (by decide)
  have h229 : i ≠ 229 := by rintro rfl;exact h (by decide)
  rw [put_cell,put_cell]
  simp +ground only [addr,↓reduceIte,h228,h229]

theorem ttl (v : Word) (low : v &&& 1 = 0) : masked (masked v 1 1) 1 0 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bit := congrArg (fun x => x.getLsbD i) low
  cases h : (1#32).getLsbD i <;>
    simp only [masked,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi
      ] at bit ⊢ <;> simp_all

theorem History.restores (h : History) (t width : Nat) (job epoch : Word)
    (low : h.board.ttl &&& 1 = 0) : (h.event t width job epoch).board.ttl = h.board.ttl :=
  ttl _ low
end RTMQ.Lowering.Scan
