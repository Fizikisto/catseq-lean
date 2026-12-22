namespace Scheduling

structure CycleExpr where
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def CycleExpr.eval (e : CycleExpr) (t : Nat) := e.a*t + e.b
def CycleExpr.fixed (n : Nat) : CycleExpr := ⟨0,n⟩
def CycleExpr.plus (e f : CycleExpr) : CycleExpr := ⟨e.a+f.a,e.b+f.b⟩

@[simp] theorem CycleExpr.eval_plus (e f : CycleExpr) (t : Nat) :
    (e.plus f).eval t = e.eval t + f.eval t := by simp [plus,eval,Nat.add_mul]; omega

/-- First demand and last release in cycles from the local machine origin.
    Absent releases propagate the incoming deadline unchanged. -/
structure ResourceWindow where
  firstNeed : Option Nat := none
  lastRelease : Option Nat := none
  deriving DecidableEq

def ResourceWindow.exitReady (w : ResourceWindow) (issue incoming : Nat) :=
  w.lastRelease.elim incoming (fun r => max incoming (issue+r))

def ResourceWindow.exitCooldown (w : ResourceWindow) (roundtrip : Nat) :=
  w.lastRelease.getD 0 - roundtrip

/-- Combine obligations for either fixed alternative or both admitted parallel arms. -/
def ResourceWindow.join (a b : ResourceWindow) : ResourceWindow :=
  let combine (f : Nat → Nat → Nat) : Option Nat → Option Nat → Option Nat
    | some x, some y => some (f x y)
    | x, none | none, x => x
  ⟨combine min a.firstNeed b.firstNeed, combine max a.lastRelease b.lastRelease⟩

def ResourceWindow.Covers (outer inner : ResourceWindow) : Prop :=
  (∀ n ∈ inner.firstNeed, ∃ cut ∈ outer.firstNeed, cut ≤ n) ∧
  (∀ issue entry, inner.exitReady issue entry ≤ outer.exitReady issue entry)

theorem ResourceWindow.join_covers (a b : ResourceWindow) :
    ResourceWindow.Covers (ResourceWindow.join a b) a ∧ ResourceWindow.Covers (ResourceWindow.join a b) b := by
  obtain ⟨a1,a2⟩ := a
  obtain ⟨b1,b2⟩ := b
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp [ResourceWindow.Covers,ResourceWindow.join,ResourceWindow.exitReady] <;> grind

namespace ResourceWindow

/-- A shared resource requires an ordered handoff. The distance between
calibrated origins is signed. An untouched resource imposes no constraint. -/
def fits (prev next : ResourceWindow) (distance : Int) :=
  prev.lastRelease.all fun release =>
    next.firstNeed.all fun need => (release : Int) ≤ distance + need

theorem fits_iff (a b : ResourceWindow) (distance : Int) :
    a.fits b distance ↔ ∀ r ∈ a.lastRelease, ∀ n ∈ b.firstNeed, (r : Int) ≤ distance + n := by
  cases a with | mk x y =>
    cases b with | mk w z =>
      cases y <;> cases w <;> simp [fits]

theorem parallel (a b : ResourceWindow) (issue incoming : Nat) :
    (a.join b).exitReady issue incoming =
      max (a.exitReady issue incoming) (b.exitReady issue incoming) := by
  obtain ⟨_,x⟩ := a
  obtain ⟨_,y⟩ := b
  cases x <;> cases y <;> simp [join,exitReady] <;> omega

theorem sequence (a b : ResourceWindow) (x y : Int) :
    a.fits b (y-x) ↔ ∀ r ∈ a.lastRelease, ∀ n ∈ b.firstNeed, x+r ≤ y+n := by
  rw [fits_iff]
  apply forall_congr'; intro r
  apply forall_congr'; intro _
  apply forall_congr'; intro n
  apply forall_congr'; intro _
  omega

end ResourceWindow

namespace Placement

def later (x : CycleExpr) (n : Nat) : CycleExpr := ⟨x.a,x.b+n⟩
def earlier (x : CycleExpr) (n : Nat) : Option CycleExpr := do
  guard (n ≤ x.b)
  return ⟨x.a,x.b-n⟩

def before (span : Nat) (x y : CycleExpr) :=
  x.b ≤ y.b && x.eval span ≤ y.eval span

theorem before_sound (ok : before span x y) (hi : i ≤ span) : x.eval i ≤ y.eval i := by
  have bounds : x.b ≤ y.b ∧ x.eval span ≤ y.eval span := by simpa [before] using ok
  unfold CycleExpr.eval at bounds ⊢
  by_cases slope : x.a ≤ y.a
  · have := Nat.mul_le_mul_right i slope
    omega
  · have extra := Nat.mul_le_mul_right (span-i) (Nat.le_of_lt (Nat.lt_of_not_ge slope))
    have split (a : Nat) : a*span = a*i+a*(span-i) := by rw [← Nat.mul_add]; congr 1; omega
    rw [split x.a,split y.a] at bounds
    omega

/-- A fixed event must keep its time at every scan point. A singleton
scan only observes the intercept. -/
def coincides (span : Nat) (x y : CycleExpr) :=
  x.b == y.b && (span == 0 || x.a == y.a)

theorem coincides_iff : coincides span x y ↔ ∀ j ≤ span, x.eval j = y.eval j := by
  simp only [coincides, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨intercept,zero | slope⟩ j hj
    · have : j = 0 := by omega
      simp [CycleExpr.eval,this,intercept]
    · simp [CycleExpr.eval,slope,intercept]
  · intro h
    have intercept : x.b = y.b := by simpa [CycleExpr.eval] using h 0 (Nat.zero_le _)
    refine ⟨intercept, ?_⟩
    by_cases zero : span = 0
    · exact Or.inl zero
    right
    simpa [CycleExpr.eval,intercept] using h 1 (by omega)

/-- Conservative common release if two affine releases cross. -/
def frontier (span : Nat) (lo hi : CycleExpr) :=
  if before span lo hi then hi else if before span hi lo then lo
  else ⟨max lo.a hi.a,max lo.b hi.b⟩

theorem frontier_sound (lo hi : CycleExpr) (hj : j ≤ span) :
    max (lo.eval j) (hi.eval j) ≤ (frontier span lo hi).eval j := by
  unfold frontier
  split
  · exact Nat.max_le.mpr ⟨before_sound (by assumption) hj, Nat.le_refl _⟩
  split
  · exact Nat.max_le.mpr ⟨Nat.le_refl _, before_sound (by assumption) hj⟩
  exact Nat.max_le.mpr
    ⟨Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) (Nat.le_max_left _ _),
     Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) (Nat.le_max_right _ _)⟩

end Placement
end Scheduling
