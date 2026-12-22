import Scheduling.Verification

namespace Scheduling

inductive Direction where
  | early
  | late
  deriving DecidableEq, Repr

/-- An indivisible group in a free interval [lo, stop). The caller
intersects release, deadline and neighboring reservations before placement. -/
structure Atomic where
  lo : Nat
  stop : Nat
  width : Nat
  deriving Repr

namespace Atomic

def Fits (a : Atomic) (t : Nat) : Prop :=
  0 < a.width ∧ a.lo ≤ t ∧ t + a.width ≤ a.stop

def problem (a : Atomic) : Problem Unit :=
  { operations := #[⟨a.lo,a.stop⟩]
    bounds := [⟨⟨0,a.width⟩,⟨a.lo,a.stop⟩⟩]
    claims := [⟨(),⟨0,0⟩,⟨0,a.width⟩⟩] }

theorem valid_iff (a : Atomic) (t : Nat) :
    Valid a.problem ⟨#[t]⟩ ↔ a.Fits t := by
  constructor
  · intro h
    have lo := h.anchors 0 (by simp [problem])
    have hi := h.bounds
    have pos := h.lifetimes
    simp [problem, Times, Solution.time?] at lo hi pos
    unfold Fits
    omega
  · intro h
    unfold Fits at h
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp [problem] at hi
      obtain rfl : i = 0 := by omega
      simp [problem]
      omega
    · simp [problem, Solution.time?]
      omega
    · simp [problem]
    · simp [problem, Times, Solution.time?]
      omega
    · simp [problem]

/-- The only executable test is whether the group fits. -/
def place (a : Atomic) (dir : Direction) : Option {t // a.Fits t} :=
  if h : 0 < a.width ∧ a.lo + a.width ≤ a.stop then
    match dir with
    | .early => some ⟨a.lo, h.1, Nat.le_refl _, h.2⟩
    | .late => some ⟨a.stop - a.width, h.1, by omega, by omega⟩
  else none

def solve (a : Atomic) (dir : Direction) : Option (Certified a.problem) :=
  (a.place dir).map fun t => ⟨⟨#[t.val]⟩, (a.valid_iff _).mpr t.property⟩

/-- Exhaustiveness is local to this one free interval. -/
theorem no_fit {a : Atomic} {dir : Direction} (h : a.place dir = none) :
    ¬ ∃ t, a.Fits t := by
  unfold place at h
  split at h
  · cases dir <;> contradiction
  · unfold Fits
    omega

end Atomic
end Scheduling
