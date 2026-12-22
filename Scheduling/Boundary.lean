import Scheduling.Dialect.Boundary
import Scheduling.Verification
import Scheduling.Dialect.Time

namespace Scheduling.Boundary

/-- Opaque regions expose offsets relative to their own origins. No work
can be inserted into an unadvertised hole inside either region. -/
def handoff (release distance need : Nat) : Bool :=
  decide (release ≤ distance + need)

theorem handoff_window (release distance need : Nat) :
    handoff release distance need =
      ResourceWindow.fits {lastRelease := some release} {firstNeed := some need} distance := by
  rw [Bool.eq_iff_iff, ResourceWindow.fits_iff]
  simp [handoff]
  omega

/-- The constant-time boundary test is exactly the two-anchor dependency
of the static problem. There is no need to expand either region. -/
theorem handoff_iff (release distance need : Nat) :
    handoff release distance need = true ↔
      Times ⟨#[0,distance]⟩ ⟨0,release⟩ ⟨1,need⟩ (fun a b => 0 ≤ a ∧ a ≤ b) := by
  simp [handoff, Times, Solution.time?]
  omega

/-- A checked dependency implies the opaque window contract at the two
actual origins. Coverage is explicit because validation cannot infer a
missing dependency from a candidate solution. -/
theorem scheduled_handoff {p : Problem ρ} {s : Solution} (valid : Valid p s)
    (left right : ResourceWindow) {i j x y : Nat}
    (hx : s.starts[i]? = some x) (hy : s.starts[j]? = some y)
    (a b : Int)
    (covered : ∀ r ∈ left.lastRelease, ∀ n ∈ right.firstNeed,
      Dependency.mk ⟨i,a+r⟩ ⟨j,b+n⟩ ∈ p.dependencies) :
    left.fits right ((y + b) - (x + a)) := by
  rw [ResourceWindow.sequence]
  intro r hr n hn
  have edge := valid.dependencies _ (covered r hr n hn)
  simp [Times, Solution.time?, hx, hy] at edge
  omega

def recurrence (release period distance need : Nat) :=
  handoff release (distance * period) need

theorem recurrence_sound (ok : recurrence release period distance need)
    (origin iteration : Nat) :
    origin + iteration * period + release ≤
      origin + (iteration + distance) * period + need := by
  simp [recurrence, handoff] at ok
  rw [Nat.add_mul]
  omega

/-- The last iteration has no successor to absorb outstanding work. -/
def drained (release budget : Nat) := handoff release budget 0

theorem padding_minimal (release body tail n : Nat) :
    drained release (body + n + tail) = true ↔ padding release body tail ≤ n := by
  simp [drained, handoff, padding]
  omega

theorem final_release (ok : drained release budget)
    (origin last period : Nat) :
    origin + last * period + release ≤ origin + last * period + budget := by
  simp [drained, handoff] at ok
  omega

/-- Physical head offset shared by first entry, recurrence and final drain.
The chosen offset is the smallest one accommodating the measured tail. -/
def carry (period observed tail : Nat) := observed + tail - period

theorem carry_minimal (p t tail k : Nat) :
    carry p t tail ≤ k ↔ t + tail ≤ p + k := by unfold carry; omega

/-- Split the only flexible gap around a terminal commitment. The head
moves inside the period, the requested observation stays at its offset. -/
structure Split (period observed setup tail : Nat) where
  before : Nat
  after : Nat
  exactEdge : carry period observed tail + setup + before = observed
  exactBack : observed + tail + after = period + carry period observed tail

def splitTerminal (period observed setup tail : Nat) :
    Option (Split period observed setup tail) := do
  let shift := carry period observed tail
  if h : shift + setup ≤ observed then
    return ⟨observed - (shift + setup), period + shift - (observed + tail),
      by unfold shift at *; omega,by unfold shift carry at *; omega⟩
  none

theorem terminal_iff (p t setup tail : Nat) :
    (splitTerminal p t setup tail).isSome ↔ setup ≤ t ∧ setup + tail ≤ p := by
  by_cases h : carry p t tail + setup ≤ t <;> simp [splitTerminal,h] <;> unfold carry at h <;> omega

theorem first_observation (setup p t tail preparation delay : Nat)
    (ok : carry p t tail + preparation + delay = t) :
    setup + carry p t tail + preparation + delay = setup + t := by omega

theorem steady_observation (p t tail setup j : Nat) (late : p ≤ t + tail) :
    setup + j*p + t + tail = setup + (j+1)*p + carry p t tail := by
  rw [Nat.add_mul]
  unfold carry
  omega

def loopRelease (n setup period tail : Nat) :=
  if n == 0 then 0 else setup + n*period + tail

theorem loop_zero (setup p tail : Nat) : loopRelease 0 setup p tail = 0 := rfl

theorem loop_exit (j setup p t tail : Nat) (late : p ≤ t + tail) :
    loopRelease (j+1) setup p (carry p t tail) = setup + j*p + t + tail := by
  simpa [loopRelease] using (steady_observation p t tail setup j late).symm

end Scheduling.Boundary
