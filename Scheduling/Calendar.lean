import Scheduling.Timeline
import Std.Data.DTreeMap.Internal.WF.Lemmas

namespace Scheduling.Placement.Timeline
open Std

-- The library currently exposes the lookup/list correspondence on Impl.
-- Confine that dependency to the two lookup lemmas.
open DTreeMap.Internal in
private theorem leftList (m : TreeMap Nat α) (k : Nat) :
    m.getEntryLE? k = m.toList.reverse.find? (fun e => decide (e.1 ≤ k)) := by
  unfold TreeMap.getEntryLE? DTreeMap.Const.getEntryLE? TreeMap.toList DTreeMap.Const.toList
  simp only [Impl.Const.getEntryLE?_eq_map, Impl.getEntryLE?_eq_findRev? m.inner.wf.ordered,
    List.findRev?_eq_find?_reverse, Impl.Const.toList_eq_toListModel_map, ← List.map_reverse,
    List.find?_map]
  congr 2
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, decide_eq_true_eq]
  rcases Nat.lt_trichotomy e.1 k with h | h | h
  · simp [Nat.compare_eq_lt.mpr h,show e.1 ≤ k by omega]
  · simp [h]
  · simp [Nat.compare_eq_gt.mpr h,show ¬ e.1 ≤ k by omega]

open DTreeMap.Internal in
private theorem rightList (m : TreeMap Nat α) (k : Nat) :
    m.getEntryGE? k = m.toList.find? (fun e => decide (k ≤ e.1)) := by
  unfold TreeMap.getEntryGE? DTreeMap.Const.getEntryGE? TreeMap.toList DTreeMap.Const.toList
  simp only [Impl.Const.getEntryGE?_eq_map, Impl.getEntryGE?_eq_find? m.inner.wf.ordered,
    Impl.Const.toList_eq_toListModel_map, List.find?_map]
  congr 2
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, decide_eq_true_eq]
  rcases Nat.lt_trichotomy e.1 k with h | h | h
  · simp [Nat.compare_eq_lt.mpr h,show ¬ k ≤ e.1 by omega]
  · simp [h]
  · simp [Nat.compare_eq_gt.mpr h,show k ≤ e.1 by omega]

private theorem nearest {xs : List β} {r : β → β → Prop} {p : β → Bool}
    (order : xs.Pairwise r) (mem : x ∈ xs) (ok : p x) :
    ∃ y, xs.find? p = some y ∧ y ∈ xs ∧ (x = y ∨ r y x) := by
  induction xs with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp mem with eq | rest
    · subst a
      exact ⟨x,by simp [ok],by simp,Or.inl rfl⟩
    by_cases head : p a
    · exact ⟨a,by simp [head],by simp,Or.inr (before _ rest)⟩
    obtain ⟨y,h,hy,rel⟩ := ih tail rest
    exact ⟨y,by simp [head,h], List.mem_cons_of_mem _ hy, rel⟩

variable {c : Timeline α}

structure Valid (c : Timeline α) : Prop where
  key : ∀ {k : Nat} {x : α}, c.entries[k]? = some x → (c.start x).b = k
  positive : ∀ {k : Nat} {x : α}, c.entries[k]? = some x → ∀ j ≤ c.span, (c.start x).eval j < (c.stop x).eval j
  ordered : ∀ {k l : Nat} {x y : α}, c.entries[k]? = some x → c.entries[l]? = some y →
    k < l → ∀ j ≤ c.span, (c.stop x).eval j ≤ (c.start y).eval j

theorem valid_empty (start stop : α → CycleExpr) (span : Nat) :
    Valid ⟨{}, start, stop, span⟩ := by
  constructor <;> simp

private theorem sorted (m : TreeMap Nat α) :
    m.toList.Pairwise (fun a b => a.1 < b.1) := by
  simpa only [Nat.compare_eq_lt] using (TreeMap.ordered_keys_toList (t := m))

variable {x y : α} {k : Nat}

theorem Valid.left (v : c.Valid) (clear : c.Clear x) (hy : c.entries[k]? = some y)
    (le : k ≤ (c.start x).b) (j : Nat) (hj : j ≤ c.span) :
    (c.stop y).eval j ≤ (c.start x).eval j := by
  have mem := TreeMap.mem_toList_iff_getElem?_eq_some.mpr hy
  obtain ⟨⟨l,z⟩,look,hz,rel⟩ := nearest
    (p := fun e => decide (e.1 ≤ (c.start x).b))
    (List.pairwise_reverse.mpr (sorted c.entries)) (List.mem_reverse.mpr mem) (decide_eq_true le)
  have edge := clear.1 (l,z) (by rw [leftList]; exact look) j hj
  rcases rel with eq | lt
  · cases eq; exact edge
  have atZ := TreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_reverse.mp hz)
  exact Nat.le_trans (v.ordered hy atZ lt j hj) (Nat.le_trans (Nat.le_of_lt (v.positive atZ j hj)) edge)

theorem Valid.right (v : c.Valid) (clear : c.Clear x) (hy : c.entries[k]? = some y)
    (le : (c.start x).b ≤ k) (j : Nat) (hj : j ≤ c.span) :
    (c.stop x).eval j ≤ (c.start y).eval j := by
  have mem := TreeMap.mem_toList_iff_getElem?_eq_some.mpr hy
  obtain ⟨⟨l,z⟩,look,hz,rel⟩ := nearest
    (p := fun e => decide ((c.start x).b ≤ e.1))
    (sorted c.entries) mem (decide_eq_true le)
  have edge := clear.2 (l,z) (by rw [rightList]; exact look) j hj
  rcases rel with eq | lt
  · cases eq; exact edge
  have atZ := TreeMap.mem_toList_iff_getElem?_eq_some.mp hz
  exact Nat.le_trans edge (Nat.le_trans (Nat.le_of_lt (v.positive atZ j hj)) (v.ordered atZ hy lt j hj))

theorem Valid.fresh (v : c.Valid) (clear : c.Clear x) :
    c.entries[(c.start x).b]? = none := by
  cases h : c.entries[(c.start x).b]? with
  | none => rfl
  | some y =>
    have lt := Nat.lt_of_lt_of_le (v.positive h 0 (Nat.zero_le _))
      (v.left clear h (Nat.le_refl _) 0 (Nat.zero_le _))
    simp [CycleExpr.eval, v.key h] at lt

theorem Valid.insert (v : c.Valid) (clear : c.Clear x)
    (pos : ∀ j ≤ c.span, (c.start x).eval j < (c.stop x).eval j) :
    Valid {c with entries := c.entries.insert (c.start x).b x} := by
  constructor
  · intro k a ha
    simp only [TreeMap.getElem?_insert,Nat.compare_eq_eq] at ha
    split at ha
    · cases ha; assumption
    exact v.key ha
  · intro k a ha
    simp only [TreeMap.getElem?_insert,Nat.compare_eq_eq] at ha
    split at ha
    · cases ha; exact pos
    exact v.positive ha
  · intro k l a b ha hb h
    simp only [TreeMap.getElem?_insert,Nat.compare_eq_eq] at ha hb
    split at ha <;> split at hb
    · omega
    · cases ha; exact v.right clear hb (by omega)
    · cases hb; exact v.left clear ha (by omega)
    exact v.ordered ha hb h

theorem Valid.reserve (v : c.Valid)
    (pos : ∀ j ≤ c.span, (c.start x).eval j < (c.stop x).eval j)
    (placed : {m // m = c.entries.insert (c.start x).b x ∧ c.Clear x}) :
    Valid {c with entries := placed.val} ∧
      ∀ (k : Nat) (y : α), c.entries[k]? = some y → placed.val[k]? = some y := by
  rw [placed.property.1]
  refine ⟨v.insert placed.property.2 pos, ?_⟩
  intro k y hy
  have ne : (c.start x).b ≠ k := by
    intro eq
    subst k
    rw [v.fresh placed.property.2] at hy
    contradiction
  simpa [TreeMap.getElem?_insert,Nat.compare_eq_eq,ne] using hy

end Scheduling.Placement.Timeline
