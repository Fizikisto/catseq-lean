import Scheduling.Dialect.Boundary
import Scheduling.Dialect.Time

namespace Scheduling

/-- Times relative to the first preparation instruction. Origin locates
    body observations and may be signed after calibration. Only duration
    advances the source cursor. All other costs are machine reservations. -/
structure CallTiming where
  origin : Int
  duration : Nat
  completion : Nat
  peripheral : Nat := 0
  deriving DecidableEq

namespace CallTiming

def effect (t : CallTiming) (offset : Nat) := t.origin + offset
def release (t : CallTiming) := max t.completion t.peripheral
def tail (t : CallTiming) := ((t.release : Int) - t.effect t.duration).toNat

def rearm (t : CallTiming) (reentry : Nat) := max (t.completion + reentry) t.peripheral

def occupied (t : CallTiming) (reentry := 0) : ResourceWindow :=
  {firstNeed := some 0, lastRelease := some (t.rearm reentry)}

theorem release_le_rearm (t : CallTiming) (reentry : Nat) : t.release ≤ t.rearm reentry := by
  unfold release rearm
  omega

theorem rearm_iff (t : CallTiming) (reentry next : Nat) :
    t.rearm reentry ≤ next ↔ t.completion + reentry ≤ next ∧ t.peripheral ≤ next :=
  by unfold rearm; omega

theorem tail_minimal (t : CallTiming) (n : Nat) :
    t.tail ≤ n ↔ (t.release : Int) ≤ t.effect t.duration + n := by
  unfold tail
  omega

theorem earliest (t : CallTiming) (kind : TimeBoundary) (elastic : kind ≠ .deadline)
    (delay : Nat) :
    kind.plan t.duration t.release 0 = some delay ↔
      t.release + delay = max t.duration t.release := by
  simpa using drain_earliest elastic t.duration t.release 0 delay

theorem too_early (t : CallTiming) (n : Nat) (miss : n < t.release) :
    TimeBoundary.deadline.plan n t.release 0 = none := by
  simp [TimeBoundary.plan, miss]

end CallTiming
end Scheduling
