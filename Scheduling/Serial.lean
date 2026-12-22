namespace Scheduling.Serial

/-- The first legal issue time given a cursor and prior releases. -/
def earliest (cursor : Nat) (needs : List Nat) := needs.foldl max cursor

theorem earliest_le (cursor limit : Nat) (needs : List Nat) :
    earliest cursor needs ≤ limit ↔ cursor ≤ limit ∧ ∀ r ∈ needs, r ≤ limit := by
  induction needs generalizing cursor with
  | nil => simp [earliest]
  | cons r rs ih =>
    change earliest (max cursor r) rs ≤ limit ↔ _
    rw [ih]
    simp [Nat.max_le, and_assoc]

/-- Asynchronous work starts with the last issue tick. A lane is held
from the start of setup through completion, including across operations. -/
structure Release (previous start stop latency horizon : Nat) where
  due : Nat
  drain : Nat
  available : previous ≤ start
  launch : start < stop
  completion : due = stop - 1 + latency
  active : start < due
  exit : drain = max horizon due

def reserve (previous start stop latency horizon : Nat) (positive : 0 < latency) :
    Option (Release previous start stop latency horizon) :=
  if h : previous ≤ start ∧ start < stop then
    let due := stop - 1 + latency
    some ⟨due,max horizon due,h.1,h.2,rfl,by unfold due; omega,rfl⟩
  else none

variable {σ α : Type} (clock : σ → Nat) (emit : σ → α → Option σ) (width : σ → σ → Nat)

/-- Each operation consumes its measured width before the next can issue.
This includes data readiness padding and conservatively orders aliases. -/
inductive Ordered : σ → List α → σ → Prop where
  | nil (s) : Ordered s [] s
  | cons {s u v op rest} : emit s op = some u → clock u = clock s + width s u →
      Ordered u rest v → Ordered s (op :: rest) v

/-- The target selects a subset with a proved issue cost. Remaining statements
are measured at allocation. The proof is erased and the guard short-circuits. -/
def Direct (covered : α → Bool) : Prop :=
  ∀ {s op u}, covered op → emit s op = some u → clock u = clock s + width s u

def place (covered : α → Bool) (_ : Direct clock emit width covered) (s : σ) (ops : List α) : Option σ :=
  ops.foldlM (init := s) fun state op => do
    let next ← emit state op
    guard (covered op || clock state + width state next == clock next)
    return next

theorem place_sound (covered : α → Bool) (law : Direct clock emit width covered)
    {s u : σ} {ops : List α}
    (ok : place clock emit width covered law s ops = some u) :
    Ordered clock emit width s ops u := by
  induction ops generalizing s with
  | nil =>
    change some s = some u at ok
    cases ok
    exact .nil _
  | cons op rest ih =>
    simp [place, List.foldlM_cons, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨next,⟨issued,_,h⟩,tail⟩ := ok
    refine .cons issued ?_ (ih (by simpa [place, bind] using tail))
    by_cases fast : covered op
    · exact law fast issued
    by_cases eq : clock s + width s next = clock next
    · exact eq.symm
    simp [guard,fast,eq,failure] at h

end Scheduling.Serial
