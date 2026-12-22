namespace Scheduling

/-- Return instructions count toward the drain. -/
def Boundary.padding (release body tail : Nat) := release - (body + tail)

/-- A deadline fixes an instant. Drain and cut use the first available
instant. Only a cut discards the old time origin. -/
inductive TimeBoundary where
  | deadline | drain | cut
  deriving DecidableEq

def TimeBoundary.plan (kind : TimeBoundary) (target used tail : Nat) : Option Nat :=
  if kind = .deadline ∧ target < used + tail then none
  else some (Scheduling.Boundary.padding target used tail)

theorem deadline_iff (target used tail delay : Nat) :
    TimeBoundary.deadline.plan target used tail = some delay ↔
      used + delay + tail = target := by
  simp [TimeBoundary.plan, Scheduling.Boundary.padding]
  omega

theorem drain_earliest {kind : TimeBoundary} (elastic : kind ≠ .deadline)
    (target used tail delay : Nat) :
    kind.plan target used tail = some delay ↔
      used + delay + tail = max target (used + tail) := by
  simp [TimeBoundary.plan, elastic, Scheduling.Boundary.padding]
  omega

theorem cut_eq_drain (target used tail : Nat) :
    TimeBoundary.cut.plan target used tail = TimeBoundary.drain.plan target used tail := by
  simp [TimeBoundary.plan]

end Scheduling
