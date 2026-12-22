import Scheduling.Dialect.Problem

namespace Scheduling
variable {ρ : Type}

/-- Both named points must exist. The two times belong to one epoch. -/
def Times (s : Solution) (a b : Point) (r : Int → Int → Prop) : Prop :=
  ∃ t u, s.time? a = some t ∧ s.time? b = some u ∧ r t u

def Separated (s : Solution) (a b : Claim ρ) : Prop :=
  a.resource = b.resource →
    Times s a.release b.acquire (· ≤ ·) ∨ Times s b.release a.acquire (· ≤ ·)

/-- Every obligation is quantified over the input, including claims on
the same resource within one operation. Adjacent intervals are legal. -/
structure Valid (p : Problem ρ) (s : Solution) : Prop where
  coverage : s.starts.size = p.operations.size
  anchors : ∀ i (h : i < p.operations.size), ∃ t, s.starts[i]? = some t ∧
    p.operations[i].earliest ≤ t ∧ t ≤ p.operations[i].latest
  bounds : ∀ b ∈ p.bounds, ∃ t, s.time? b.point = some t ∧
    b.window.earliest ≤ t ∧ t ≤ b.window.latest
  dependencies : ∀ d ∈ p.dependencies, Times s d.src d.dst (fun x y => 0 ≤ x ∧ x ≤ y)
  lifetimes : ∀ c ∈ p.claims, Times s c.acquire c.release (fun x y => 0 ≤ x ∧ x < y)
  exclusive : p.claims.Pairwise (Separated s)

/-- A schedule is usable only for the exact problem that justified it.
The proof is erased, including when a constructor proves it directly. -/
abbrev Certified (p : Problem ρ) := {s : Solution // Valid p s}

private def pair (s : Solution) (a b : Point) (r : Int → Int → Bool) : Bool :=
  match s.time? a, s.time? b with
  | some t, some u => r t u
  | _, _ => false

private theorem pair_spec (s : Solution) (a b : Point)
    (r : Int → Int → Prop) [∀ x y, Decidable (r x y)] :
    pair s a b (fun x y => decide (r x y)) = true ↔ Times s a b r := by
  cases ha : s.time? a <;> cases hb : s.time? b <;> simp [pair, Times, ha, hb]

variable [DecidableEq ρ]

private def disjoint (s : Solution) : List (Claim ρ) → Bool
  | [] => true
  | a :: rest =>
    rest.all (fun b => decide (a.resource ≠ b.resource) ||
      pair s a.release b.acquire (fun x y => decide (x ≤ y)) ||
      pair s b.release a.acquire (fun x y => decide (x ≤ y))) && disjoint s rest

private theorem disjoint_spec (s : Solution) (cs : List (Claim ρ)) :
    disjoint s cs = true ↔ cs.Pairwise (Separated s) := by
  induction cs with
  | nil => simp [disjoint]
  | cons a cs ih =>
    simp only [disjoint, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, pair_spec s _ _ (· ≤ ·), ih, List.pairwise_cons, Separated]
    grind

def feasible (p : Problem ρ) (s : Solution) : Bool :=
  s.starts.size == p.operations.size &&
  (List.range p.operations.size).all (fun i =>
    match p.operations[i]?, s.starts[i]? with
    | some w, some t => decide (w.earliest ≤ t ∧ t ≤ w.latest)
    | _, _ => false) &&
  p.bounds.all (fun b => match s.time? b.point with
    | some t => decide (b.window.earliest ≤ t ∧ t ≤ b.window.latest)
    | none => false) &&
  p.dependencies.all (fun d => pair s d.src d.dst (fun x y => decide (0 ≤ x ∧ x ≤ y))) &&
  p.claims.all (fun c => pair s c.acquire c.release (fun x y => decide (0 ≤ x ∧ x < y))) &&
  disjoint s p.claims

theorem feasible_sound {p : Problem ρ} {s : Solution} (h : feasible p s = true) : Valid p s := by
  simp only [feasible, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    pair_spec s _ _ (fun x y => 0 ≤ x ∧ x ≤ y), pair_spec s _ _ (fun x y => 0 ≤ x ∧ x < y),
    disjoint_spec] at h
  obtain ⟨⟨⟨⟨⟨size,anchors⟩,bounds⟩,deps⟩,life⟩,exclusive⟩ := h
  refine ⟨size, ?_, ?_, deps, life, exclusive⟩
  · intro i hi
    specialize anchors i hi
    rw [Array.getElem?_eq_getElem hi] at anchors
    cases ht : s.starts[i]? <;> simp [ht] at anchors ⊢
    exact anchors
  · intro b hb
    specialize bounds b hb
    cases ht : s.time? b.point <;> simp [ht] at bounds ⊢
    exact bounds

def verify (p : Problem ρ) (s : Solution) : Bool :=
  p.wellFormed && feasible p s

theorem verify_sound {p : Problem ρ} {s : Solution} (h : verify p s = true) : Valid p s :=
  feasible_sound (Bool.and_eq_true_iff.mp h).2

end Scheduling
