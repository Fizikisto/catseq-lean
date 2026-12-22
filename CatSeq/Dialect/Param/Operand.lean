import CatSeq.Dialect.Param.Schema

/-! Domain-checked expressions with a proof of the inputs needed to refresh them. -/
namespace CatSeq.Template

variable {s : Schema}

def Agree (keys : List s.Index) (a b : Binding s) : Prop :=
  ∀ i ∈ keys, a.values[i] = b.values[i]

instance (keys : List s.Index) (a b : Binding s) : Decidable (Agree keys a b) := by
  unfold Agree
  infer_instance

structure Operand (s : Schema) (α : Type) where
  keys : List s.Index
  eval : Binding s → α
  stable : ∀ a b, Agree keys a b → eval a = eval b

def invariant (s : Schema) (keys : List s.Index) :=
  keys.all fun i => s.fields[i].lower.scalar == s.fields[i].upper.scalar

theorem invariant_agree {s : Schema} {keys : List s.Index} (h : invariant s keys)
    (a b : Binding s) : Agree keys a b := by
  intro i hi
  have eq := eq_of_beq (List.all_eq_true.mp h _ hi)
  have av := a.valid i
  have bv := b.valid i
  simp only [Schema.box] at av bv
  apply Value.inject ((a.typed i).trans (b.typed i).symm)
  omega

namespace Operand

def fixed (v : α) : Operand s α := ⟨[], fun _ => v, by intros; rfl⟩

def map (f : α → β) (x : Operand s α) : Operand s β :=
  ⟨x.keys, fun b => f (x.eval b), fun a b h => congrArg f (x.stable a b h)⟩

/-- Preserve the exact dependency set when combining separately relocated
fields into a word for a register-backed shot. -/
def zipWith (f : α → β → γ) (x : Operand s α) (y : Operand s β) : Operand s γ where
  keys := (x.keys ++ y.keys).eraseDups
  eval b := f (x.eval b) (y.eval b)
  stable a b h := by
    have hx : Agree x.keys a b := fun i hi => h i (by simp [hi])
    have hy : Agree y.keys a b := fun i hi => h i (by simp [hi])
    rw [x.stable a b hx,y.stable a b hy]

def affine (x : Affine s.fields.length) : Operand s Int where
  keys := (List.finRange s.fields.length).filter fun i => x.coeff[i] != 0
  eval b := x.eval fun i => b.values[i].scalar
  stable := by
    intro a b h
    unfold Affine.eval
    congr 2
    funext i
    by_cases zero : x.coeff[i] = 0
    · simp [zero]
    · have eq := h i (by simp only [List.mem_filter, List.mem_finRange, true_and, bne_iff_ne]; exact zero)
      exact congrArg (fun v : Value => x.coeff[i] * v.scalar) eq

end Operand
end CatSeq.Template
