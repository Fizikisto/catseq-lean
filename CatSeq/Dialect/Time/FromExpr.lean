import CatSeq.Dialect.Param.Expr
import CatSeq.Dialect.Time

namespace CatSeq.Source
open Template

namespace Expr
variable {Γ : Scope}

private theorem durationKind {k : Kind} (h : fieldType k = .duration) :
    k = .duration := by cases k <;> first | rfl | cases h

private theorem readDuration (v : Template.Value) (h : fieldType v.kind = .duration) :
    cast (congrArg Ty.Value h) (fieldValue v) = Duration.mk v.scalar := by
  cases v <;> first | rfl | cases h

/-- Translate a source duration once. The certificate relates the schedule
to direct evaluation for every assignment, preserving repeated operands. -/
def toTime (x : Expr Γ .duration) :
    Except String { u : Time Γ.schema // ∀ b env, x.eval b env = .ok (u.eval b) } :=
  match x with
  | .lit d => .ok ⟨.fixed d, by simp [eval]⟩
  | .input i => .ok ⟨.input i.index (durationKind i.typed), by
      intro b env
      simp only [eval, Time.input, Time.eval, Affine.eval_input]
      exact congrArg Except.ok (readDuration _ ((congrArg fieldType (b.typed i.index)).trans i.typed))⟩
  | .ref _ | .result _ => .error "realtime duration requires a timing contract"
  | .binary .addTime l r => do
    let a ← l.toTime
    let b ← r.toTime
    return ⟨a.val + b.val, by
      intro shot env
      simp only [eval, a.property, b.property, Time.eval_add]
      rfl⟩
  | .binary .subTime l r => do
    let a ← l.toTime
    let b ← r.toTime
    return ⟨a.val - b.val, by
      intro shot env
      simp only [eval, a.property, b.property, Time.eval_sub]
      rfl⟩

end Expr
end CatSeq.Source
