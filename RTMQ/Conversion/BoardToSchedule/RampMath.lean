import RTMQ.Dialect.Board.RwgControl

namespace RTMQ.RampMath
open RTMQ.IR

/-- The full input word range determines a single representable scale for either direction.
    Register frequencies have already been quantized and include the channel pass factor. -/
inductive RampAxis | frequency | amplitude
  deriving DecidableEq

def RampAxis.width : RampAxis → Nat | .frequency => RwgControl.freqBits | .amplitude => RwgControl.ampBits

def RampAxis.scale? (axis : RampAxis) (n : Nat) : Option (Fin 8) := do
  guard (n > 0)
  (List.finRange 8).reverse.find? fun s =>
    ((2^axis.width-1) * RwgControl.scaleFactor s + n/2)/n < 2^(axis.width-1)

private theorem estimateBounds (m a d w : Nat) (hm : m < w) (hd : 0 < d) :
    let r := w*a/d
    let q := (2*m*r+w)/(2*w)
    q*(2*d) ≤ 2*m*a+d ∧ 2*m*a+d < (q+2)*(2*d) := by
  dsimp only
  let r := w*a/d
  let q := (2*m*r+w)/(2*w)
  change q*(2*d) ≤ 2*m*a+d ∧ 2*m*a+d < (q+2)*(2*d)
  have hw : 0 < w := by omega
  have hw2 : 0 < 2*w := by omega
  have rlo : r*d ≤ w*a := Nat.div_mul_le_self ..
  have rhi : w*a < (r+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self r)
  have qlo : q*(2*w) ≤ 2*m*r+w := Nat.div_mul_le_self ..
  have qhi : 2*m*r+w < (q+1)*(2*w) := (Nat.div_lt_iff_lt_mul hw2).mp (Nat.lt_succ_self q)
  have a1 := Nat.mul_le_mul_left (2*m) rlo
  have a2 := Nat.mul_le_mul_left (2*m) (Nat.le_of_lt rhi)
  have b1 := Nat.mul_le_mul_right d qlo
  have b2 := Nat.mul_lt_mul_of_pos_right qhi hd
  have small := Nat.mul_lt_mul_of_pos_right hm hd
  constructor
  · refine Nat.le_of_mul_le_mul_right (c := w) ?_ hw
    rw [show 2 = 1+1 by rfl] at *
    simp only [Nat.mul_one, Nat.add_mul,Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm] at *
    omega
  · apply Nat.lt_of_mul_lt_mul_right (a := w)
    rw [show 2 = 1+1 by rfl] at *
    simp only [Nat.mul_one, Nat.add_mul,Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm] at *
    omega

/-- A single unsigned residual comparison recovers the exact nearest integer,
    including ties. The input magnitude occupies strictly less than one radix. -/
theorem roundedReciprocal_exact (m a d w : Nat) (hm : m < w) (hd : 0 < d) :
    let q := (2*m*(w*a/d)+w)/(2*w)
    q + (if q*d + (d+1)/2 ≤ m*a then 1 else 0) = (2*m*a+d)/(2*d) := by
  let q := (2*m*(w*a/d)+w)/(2*w)
  change q + _ = _
  obtain ⟨lo,hi⟩ := estimateBounds m a d w hm hd
  change q*(2*d) ≤ 2*m*a+d at lo
  change 2*m*a+d < (q+2)*(2*d) at hi
  have hpos : 0 < 2*d := by omega
  have hlo := (Nat.le_div_iff_mul_le hpos).mpr lo
  have hhi := (Nat.div_lt_iff_lt_mul hpos).mpr hi
  have next : q+1 ≤ (2*m*a+d)/(2*d) ↔ (q+1)*(2*d) ≤ 2*m*a+d := Nat.le_div_iff_mul_le hpos
  simp only [Nat.add_mul,Nat.mul_left_comm q 2,Nat.one_mul] at next
  rw [Nat.mul_assoc 2 m a] at next hlo hhi ⊢
  change q + (if q*d + (d+1)/2 ≤ m*a then 1 else 0) = _
  split <;> omega

end RTMQ.RampMath
