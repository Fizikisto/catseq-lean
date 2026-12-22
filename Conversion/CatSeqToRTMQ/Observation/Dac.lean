import CatSeq.Semantics.Dac

namespace CatSeq.Observation
open RTMQ.IR RTMQ.Spec
variable {r : Rig}

/-- Keep every latch in hardware order. A latch outside the modeled DA8
is an error, not an observation to be silently discarded. -/
def dacProjection (board : BoardId r) :
    List (Nat × Flex.Event) → Option (List (DacWrite r))
  | [] => some []
  | (t,.latch i v) :: rest => do
    if h : i < 16 then
      return ⟨board,⟨i,h⟩,t,v⟩ :: (← dacProjection board rest)
    else none
  | _ :: rest => dacProjection board rest

theorem dac_projection_append (board : BoardId r) (xs ys : List (Nat × Flex.Event)) :
    dacProjection board (xs ++ ys) = (do
      let l ← dacProjection board xs
      let r ← dacProjection board ys
      return l ++ r) := by
  induction xs with
  | nil => simp [dacProjection]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    cases e <;> simp only [List.cons_append,dacProjection,ih]
    split <;> cases dacProjection board xs <;> cases dacProjection board ys <;> rfl

end CatSeq.Observation
