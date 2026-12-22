namespace Scheduling.Periodic

variable {α β : Type} (start stop : α → Nat) (tag : α → β) (xs : Array α)

def inWindow (lo hi : Nat) :=
  xs.filter fun x => lo ≤ start x && stop x ≤ hi

def pattern (base period gap : Nat) :=
  (inWindow start stop xs base (base + period - gap)).map fun x =>
    (start x - base, stop x - base, tag x)

def Free (gap t : Nat) : Prop :=
  ∀ i (h : i < xs.size), stop xs[i] ≤ t - gap ∨ t ≤ start xs[i]

/-- The entry, backedge and exit have room for control. The two interior
samples agree in relative timing and in the target's operation identity. -/
structure Safe (lo period gap a : Nat) : Prop where
  inside : lo ≤ a ∧ a < lo + period
  room : gap ≤ a ∧ gap ≤ period
  entry : Free start stop xs gap a
  backedge : Free start stop xs gap (a + period)
  exit : Free start stop xs gap (a + period + period)
  stationary : pattern start stop tag xs a period gap =
    pattern start stop tag xs (a + period) period gap

/-- Test only possible starts of holes. Evidence is collected at the
decision points and erased in the compiler executable. -/
def find [DecidableEq β] (lo period gap : Nat) :
    Option {a // Safe start stop tag xs lo period gap a} :=
  let cuts := #[lo] ++ (inWindow start stop xs lo (lo + period)).map (fun x => stop x + gap)
  let quiet (t : Nat) := xs.all fun x => stop x ≤ t - gap || t ≤ start x
  cuts.findSome? fun a =>
    if room : lo ≤ a ∧ a < lo + period ∧ gap ≤ a ∧ gap ≤ period then
      if free : quiet a && quiet (a + period) && quiet (a + period + period) then
        if same : pattern start stop tag xs a period gap =
            pattern start stop tag xs (a + period) period gap then
          some ⟨a,by
            simp [quiet, Array.all_eq_true] at free
            exact ⟨⟨room.1,room.2.1⟩,room.2.2,free.1.1,free.1.2,free.2,same⟩⟩
        else none
      else none
    else none

end Scheduling.Periodic
