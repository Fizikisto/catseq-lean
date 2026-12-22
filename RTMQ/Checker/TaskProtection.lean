import RTMQ.Checker.BoardState
import RTMQ.Machine.SpecLemmas

namespace RTMQ.IR.RwgProtection
open RTMQ.Spec RTMQ.Lowering

def throughout (p : RwgProtection) (im : Array Word) :
    Nat → NodeState (RwgExt caps) → Bool
  | 0, s => p.holds s.ext.board
  | n+1, s => p.holds s.ext.board &&
    match fetchStep im s with
    | none => false
    | some u => throughout p im n u

theorem prefix_holds {p : RwgProtection} {s : NodeState (RwgExt caps)}
    (ok : p.throughout im n s) (le : m ≤ n) (run : runImage im m s = some u) :
    p.holds u.ext.board := by
  rw [runImage_eq_iter] at run
  induction n generalizing s m with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    change some s = some u at run
    cases run
    exact ok
  | succ n ih =>
    rw [throughout, Bool.and_eq_true_iff] at ok
    cases m with
    | zero =>
      change some s = some u at run
      cases run
      exact ok.1
    | succ m =>
      rw [Iter] at run
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp run
      exact ih (by simpa [hv] using ok.2) (Nat.le_of_succ_le_succ le) h

def check (p : RwgProtection) (im : Array Word) (n : Nat) :
    (k : BoardKind) → NodeState (CohExt k.State) → Bool
  | .rwg _, s => p.empty || p.throughout im n s
  | _, _ => p.empty

def valid (p : RwgProtection) : (k : BoardKind) → NodeState (CohExt k.State) → Bool
  | .rwg _, s => p.holds s.ext.board
  | _, _ => p.empty

theorem checked_prefix {p : RwgProtection} {k : BoardKind} {im : Array Word} {n m : Nat}
    {s u : NodeState (CohExt k.State)} (ok : p.check im n k s)
    (le : m ≤ n) (run : runImage im m s = some u) :
    p.valid k u := by
  cases k <;> try exact ok
  simp only [check,Bool.or_eq_true] at ok
  rcases ok with h|h
  · simp [empty] at h
    simp [valid,holds,h]
  exact prefix_holds h le run
end RTMQ.IR.RwgProtection
