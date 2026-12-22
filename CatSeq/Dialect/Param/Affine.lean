import Init

/-! Signed affine forms over independent integer intervals. The template schema
assigns each input one column. Combining columns before taking bounds retains
correlations such as (width + delay) - width, even for negative coefficients. -/
namespace CatSeq.Template

structure Interval where
  lo : Int
  hi : Int
  ordered : lo ≤ hi

structure Affine (n : Nat) where
  bias : Int
  coeff : Vector Int n
  deriving DecidableEq

namespace Affine

variable {n : Nat}

def constant (k : Int) : Affine n := ⟨k, .replicate n 0⟩
def input (j : Fin n) : Affine n := ⟨0, .ofFn fun i => if i = j then 1 else 0⟩

instance : Add (Affine n) := ⟨fun x y =>
  ⟨x.bias + y.bias, .ofFn fun i => x.coeff[i] + y.coeff[i]⟩⟩

instance : HMul Int (Affine n) (Affine n) := ⟨fun k x =>
  ⟨k * x.bias, .ofFn fun i => k * x.coeff[i]⟩⟩

instance : Sub (Affine n) := ⟨fun x y => x + (-1 : Int) * y⟩

private def total : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + total (fun i => f i.succ)

def eval (x : Affine n) (p : Fin n → Int) : Int :=
  x.bias + total (fun i => x.coeff[i] * p i)

private theorem total_list (f : Fin n → Int) : total f = ((List.finRange n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih, List.finRange_succ, Function.comp_def]

theorem eval_list (x : Affine n) (p : Fin n → Int) :
    x.eval p = x.bias + ((List.finRange n).map fun i => x.coeff[i] * p i).sum := by
  rw [eval, total_list]

private theorem total_zero : total (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [total, ih, Int.add_zero]

private theorem total_input (j : Fin n) (p : Fin n → Int) :
    total (fun i => if i = j then p i else 0) = p j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero => simp [total, Fin.succ_ne_zero, total_zero]
    | succ j => simpa [total, Ne.symm (Fin.succ_ne_zero j)] using ih j (fun i => p i.succ)

@[simp] theorem eval_constant (k : Int) (p : Fin n → Int) :
    (constant k).eval p = k := by simp [eval, constant, total_zero]

@[simp] theorem eval_input (j : Fin n) (p : Fin n → Int) :
    (input j).eval p = p j := by
  simp [eval, input]
  rw [← total_input j p]
  congr 1
  funext i
  split <;> simp

private theorem total_add (f g : Fin n → Int) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, total,
      ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

private theorem total_mul (k : Int) (f : Fin n → Int) :
    total (fun i => k * f i) = k * total f := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, total, ih (fun i => f i.succ), Int.mul_add]

@[simp] theorem eval_add (x y : Affine n) (p : Fin n → Int) :
    (x + y).eval p = x.eval p + y.eval p := by
  change x.bias + y.bias + total (fun i => (Vector.ofFn fun j : Fin n => x.coeff[j] + y.coeff[j])[i] * p i) = _
  simp only [eval, Fin.getElem_fin, Vector.getElem_ofFn, Int.add_mul]
  rw [total_add (fun i => x.coeff[i.val] * p i) (fun i => y.coeff[i.val] * p i)]
  omega

@[simp] theorem eval_scale (k : Int) (x : Affine n) (p : Fin n → Int) :
    (k * x).eval p = k * x.eval p := by
  change k * x.bias + total (fun i => (Vector.ofFn fun j : Fin n => k * x.coeff[j])[i] * p i) = _
  simp only [eval, Fin.getElem_fin, Vector.getElem_ofFn, Int.mul_assoc]
  rw [total_mul k (fun i => x.coeff[i.val] * p i), Int.mul_add]

@[simp] theorem eval_sub (x y : Affine n) (p : Fin n → Int) :
    (x - y).eval p = x.eval p - y.eval p := by
  change (x + (-1 : Int) * y).eval p = _
  rw [eval_add, eval_scale]
  omega

variable (box : Fin n → Interval)

def Contains (p : Fin n → Int) : Prop := ∀ i, (box i).lo ≤ p i ∧ p i ≤ (box i).hi

def minimizer (x : Affine n) (i : Fin n) := if 0 ≤ x.coeff[i] then (box i).lo else (box i).hi
def maximizer (x : Affine n) (i : Fin n) := if 0 ≤ x.coeff[i] then (box i).hi else (box i).lo

theorem minimizer_valid (x : Affine n) : Contains box (x.minimizer box) := by
  intro i
  unfold minimizer
  split <;> simp [(box i).ordered]

theorem maximizer_valid (x : Affine n) : Contains box (x.maximizer box) := by
  intro i
  unfold maximizer
  split <;> simp [(box i).ordered]

private theorem total_mono {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    total f ≤ total g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [total, total]
    exact Int.add_le_add (h 0) (ih (fun i => h i.succ))

theorem eval_bounds (x : Affine n) {p : Fin n → Int} (h : Contains box p) :
    x.eval (x.minimizer box) ≤ x.eval p ∧ x.eval p ≤ x.eval (x.maximizer box) := by
  constructor
  · apply Int.add_le_add (Int.le_refl _)
    apply total_mono
    intro i
    unfold minimizer
    split
    · exact Int.mul_le_mul_of_nonneg_left (h i).1 ‹_›
    · exact Int.mul_le_mul_of_nonpos_left (Int.le_of_not_le ‹_›) (h i).2
  · apply Int.add_le_add (Int.le_refl _)
    apply total_mono
    intro i
    unfold maximizer
    split
    · exact Int.mul_le_mul_of_nonneg_left (h i).2 ‹_›
    · exact Int.mul_le_mul_of_nonpos_left (Int.le_of_not_le ‹_›) (h i).1

/-- Non-strict order throughout the box, decided at one attainable corner. -/
def before (x y : Affine n) : Bool :=
  let gap := y - x
  decide (0 ≤ gap.eval (gap.minimizer box))

theorem before_iff (x y : Affine n) :
    before box x y = true ↔ ∀ p, Contains box p → x.eval p ≤ y.eval p := by
  simp only [before, decide_eq_true_eq]
  constructor
  · intro h p hp
    have := Int.le_trans h ((y - x).eval_bounds box hp).1
    rw [eval_sub] at this
    omega
  · intro h
    rw [eval_sub]
    exact Int.sub_nonneg_of_le (h _ ((y - x).minimizer_valid box))

end Affine
end CatSeq.Template
