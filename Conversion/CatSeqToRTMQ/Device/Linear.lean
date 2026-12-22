import CatSeq.Units

namespace CatSeq.Linear
open RTMQ.Spec RTMQ.IR

/-- The numerator uses physical units until the last signed rounding.
Prefer the largest representable scale. Scale zero is the final candidate. -/
def select (bits mul den : Nat) (delta : Int) (ticks : Nat) : Option (Word × BitVec bits) :=
  if delta == 0 then some (RwgControl.control 0,0) else
  let attempt (s : Fin 8) := do
    let w ← signedRounded? bits (delta * (mul * rampScale s : Nat)) (den*ticks)
    return (RwgControl.control 1 s,w)
  ((List.finRange 8).reverse.dropLast.findSome? attempt).or (attempt 0)

theorem valid (bits mul den : Nat) (delta : Int) (ticks : Nat)
    (pos : 0 < bits) (live : 0 < den*ticks)
    (safe : delta.natAbs * (mul * rampScale 0) ≤ (2^(bits-1)-1) * (den*ticks)) :
    (select bits mul den delta ticks).isSome := by
  have ok := signedRounded_valid bits (delta * (mul * rampScale 0 : Nat)) (den*ticks)
    pos live (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact safe)
  unfold select
  split
  · rfl
  · obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp ok
    simp only [Option.isSome_or,hw]
    exact Bool.or_eq_true_iff.mpr (.inr rfl)

end CatSeq.Linear
