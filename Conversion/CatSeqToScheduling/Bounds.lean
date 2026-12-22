import CatSeq.Dialect.Time
import Scheduling.Bounds

namespace CatSeq.Template.Time
variable {s : Schema}

/-- Form differences before bounding so repeated columns cancel and the
minimizer chooses a corner independently for each constraint. -/
def bounds (d : Time s) : Scheduling.Bounds (fun b => (d.eval b).cycles) :=
  ⟨d.lower.cycles,d.upper.cycles,d.eval_bounds⟩

def precedes (x y : Time s) : Bool := (y - x).bounds.nonnegative

theorem precedes_iff (x y : Time s) : x.precedes y = x.before y := rfl

theorem precedes_sound {x y : Time s} (ok : x.precedes y) (b : Binding s) :
    x.eval b ≤ y.eval b := by
  have h := Scheduling.Bounds.nonnegative_sound (gap := (y-x).bounds) ok b
  rw [Time.eval_sub] at h
  change 0 ≤ (y.eval b).cycles - (x.eval b).cycles at h
  exact Int.le_of_sub_nonneg h

end CatSeq.Template.Time
