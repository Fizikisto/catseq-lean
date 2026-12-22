import Scheduling.Dialect.Problem

namespace Scheduling

/-- Bounds on one symbolic time difference, valid for every binding. The
producer chooses the analysis and proves its result for the entire domain. -/
structure Bounds {β : Type} (eval : β → Int) where
  lo : Int
  hi : Int
  covers : ∀ b, lo ≤ eval b ∧ eval b ≤ hi

namespace Bounds
variable {β : Type} {eval : β → Int}

def nonnegative (gap : Bounds eval) : Bool := decide (0 ≤ gap.lo)

def fits (gap : Bounds eval) (w : Window) : Bool :=
  decide ((w.earliest : Int) ≤ gap.lo ∧ gap.hi ≤ w.latest)

theorem nonnegative_sound {gap : Bounds eval} (ok : gap.nonnegative) (b : β) :
    0 ≤ eval b := Int.le_trans (of_decide_eq_true ok) (gap.covers b).1

theorem fits_sound {gap : Bounds eval} {w : Window} (ok : gap.fits w) (b : β) :
    (w.earliest : Int) ≤ eval b ∧ eval b ≤ w.latest := by
  simp only [fits, decide_eq_true_eq] at ok
  exact ⟨Int.le_trans ok.1 (gap.covers b).1, Int.le_trans (gap.covers b).2 ok.2⟩

end Bounds
end Scheduling
