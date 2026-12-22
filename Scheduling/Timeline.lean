import Std.Data.TreeMap
import Scheduling.Dialect.Time
import Scheduling.Atomic

namespace Scheduling.Placement

/-- Preserve source order within each deadline. -/
def byDeadline [Ord β] (issue : α → β) (xs : List α) : List α :=
  let buckets := xs.foldr (init := ({} : Std.TreeMap β (List α))) fun x acc =>
    let key := issue x
    acc.insert key (x :: acc[key]?.getD [])
  buckets.toList.flatMap Prod.snd

section Deadline
variable {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] [BEq κ] [LawfulBEq κ]

private theorem cons_bucket (b : Std.TreeMap κ (List α)) (k : κ) (x : α) :
    ((b.insert k (x :: b[k]?.getD [])).toList.flatMap Prod.snd).Perm
      (x :: b.toList.flatMap Prod.snd) := by
  apply (Std.TreeMap.toList_insert_perm.flatMap_right Prod.snd).trans
  simp only [List.flatMap_cons,List.cons_append]
  apply List.Perm.cons
  cases h : b[k]? with
  | none =>
    rw [List.filter_eq_self.mpr]
    · exact List.Perm.refl _
    rintro ⟨a,v⟩ hv
    have ha := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hv
    simp; intro same; subst a; simp [h] at ha
  | some v =>
    have eq : (b.insert k v).Equiv b := by
      apply Std.TreeMap.Equiv.of_forall_constGet?_eq
      intro t
      simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq]
      split
      · rename_i eq
        obtain rfl := Std.LawfulEqOrd.compare_eq_iff_eq.mp eq
        exact h.symm
      · rfl
    have p := Std.TreeMap.toList_insert_perm (t := b) (k := k) (v := v)
    rw [eq.toList_eq] at p
    exact p.symm.flatMap_right Prod.snd

/-- Multiplicity and deadline order of the production bucket sort. -/
theorem byDeadline_order [LE κ] [Std.LawfulOrderOrd κ] (time : α → κ) (xs : List α) :
    (byDeadline time xs).Perm xs ∧
    (byDeadline time xs).Pairwise (fun a b => time a ≤ time b) := by
  let add (x : α) (b : Std.TreeMap κ (List α)) :=
    b.insert (time x) (x :: b[time x]?.getD [])
  let buckets (ys : List α) := ys.foldr add ({} : Std.TreeMap κ (List α))
  have key (ys : List α) (k : κ) (v : List α) (hv : (buckets ys)[k]? = some v) :
      ∀ x ∈ v, time x = k := by
    induction ys generalizing v with
    | nil => simp [buckets] at hv
    | cons a ys ih =>
      change (add a (buckets ys))[k]? = some v at hv
      simp only [add,Std.TreeMap.getElem?_insert,Std.LawfulEqOrd.compare_eq_iff_eq] at hv
      split at hv
      · rename_i he
        have e := Std.LawfulEqOrd.compare_eq_iff_eq.mp he
        cases hv
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact e
        cases h : (buckets ys)[time a]? with
        | none => simp [h] at hx
        | some z =>
          rw [e] at h
          rw [e,h] at hx
          exact ih z h x hx
      · exact ih v hv
  constructor
  · induction xs with
    | nil => simp [byDeadline]
    | cons x xs ih => exact (cons_bucket (buckets xs) (time x) x).trans (.cons _ ih)
  · have entry (a : κ × List α) (ha : a ∈ (buckets xs).toList) :=
      key xs a.1 a.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp ha)
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a ha
      apply List.pairwise_iff_getElem.mpr
      intro x y hx hy _
      rw [entry a ha _ (List.getElem_mem hx),entry a ha _ (List.getElem_mem hy)]
      exact (Std.LawfulOrderOrd.isLE_compare _ _).mp (by simp)
    · have sorted := Std.TreeMap.ordered_keys (t := buckets xs)
      rw [← Std.TreeMap.map_fst_toList_eq_keys,List.pairwise_map] at sorted
      apply sorted.imp_of_mem
      intro a b ha hb lt x hx y hy
      rw [entry a ha x hx,entry b hb y hy]
      exact (Std.LawfulOrderOrd.isLE_compare _ _).mp (by rw [lt];rfl)

end Deadline

theorem byDeadline_strict {xs : List α} (time : α → Nat)
    (h : xs.Pairwise (fun x y => time x < time y)) : byDeadline time xs = xs := by
  obtain ⟨perm,le⟩ := byDeadline_order time xs
  have ne := h.imp (fun p => Nat.ne_of_lt p)
  have dist := (perm.pairwise_iff (fun {_ _} => Ne.symm)).mpr ne
  have lt := (le.and dist).imp (fun p => Nat.lt_of_le_of_ne p.1 p.2)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ p q => False.elim (Nat.lt_asymm p q)) lt h perm

/-- Interval reservations in a common order across a single affine scan.
The target owns payloads and defines which reservations preserve a setup. -/
structure Timeline (α : Type) where
  entries : Std.TreeMap Nat α
  start : α → CycleExpr
  stop : α → CycleExpr
  span : Nat

namespace Timeline
variable (c : Timeline α)

/-- In a concrete gap the solver returns the proved leftmost fit.
For an affine gap the same ordering must hold at the opposite end. -/
private def earlyFits (span : Nat) (lo hi : CycleExpr) (width : Nat) : Bool :=
  -- An empty operand (e.g. waitCycles 0) consumes no atomic reservation.
  if width == 0 then before span lo hi
  else ((Atomic.mk lo.b hi.b width).place .early).isSome &&
    (span == 0 || lo.eval span + width ≤ hi.eval span)

/-- Arrival and completion of a late slot relative to both affine fences. -/
def Within (span : Nat) (lo hi : CycleExpr) (width : Nat) (start : CycleExpr) :=
  ∀ j ≤ span, lo.eval j ≤ start.eval j ∧ start.eval j + width ≤ hi.eval j

private theorem earlyFits_sound {span : Nat} {lo hi : CycleExpr} {width j : Nat}
    (ok : earlyFits span lo hi width) (hj : j ≤ span) :
    lo.eval j + width ≤ hi.eval j := by
  unfold earlyFits at ok
  split at ok
  · have eq : width = 0 := eq_of_beq (by assumption)
    rw [eq,Nat.add_zero]
    exact before_sound ok hj
  obtain ⟨found,bound⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨⟨t,_,left,right⟩,_⟩ := Option.isSome_iff_exists.mp found
  have low : lo.b + width ≤ hi.b := Nat.le_trans (Nat.add_le_add_right left _) right
  have high : lo.eval span + width ≤ hi.eval span := by
    rcases Bool.or_eq_true_iff.mp bound with h|h
    · simpa [eq_of_beq h,CycleExpr.eval] using low
    exact of_decide_eq_true h
  have good : before span (later lo width) hi := by
    simp [before,later,CycleExpr.eval,low,← Nat.add_assoc]
    exact high
  simpa only [later,CycleExpr.eval,Nat.add_assoc] using before_sound good hj

private def earlySlot (lo hi : CycleExpr) (width : Nat) :
    Option {start // Within c.span lo hi width start} := Id.run do
  let mut t : {x : CycleExpr // ∀ j ≤ c.span, lo.eval j ≤ x.eval j} :=
    ⟨lo,fun _ _ => Nat.le_refl _⟩
  if let some (_,prev) := c.entries.getEntryLE? lo.b then
    if !before c.span (c.stop prev) lo then
      if h : before c.span lo (c.stop prev) then
        t := ⟨c.stop prev,fun _ hj => before_sound h hj⟩
      else return none
  for _ in [:c.entries.size+1] do
    let some (_,row) := c.entries.getEntryGE? t.val.b | break
    if earlyFits c.span t.val (c.start row) width then break
    if h : before c.span t.val (c.stop row) then
      t := ⟨c.stop row,fun j hj => Nat.le_trans (t.property j hj) (before_sound h hj)⟩
    else return none
  return if h : earlyFits c.span t.val hi width then
    some ⟨t.val,fun j hj => ⟨t.property j hj,earlyFits_sound h hj⟩⟩ else none

def earliest (lo hi : CycleExpr) (width : Nat) : Option CycleExpr :=
  (c.earlySlot lo hi width).map Subtype.val

theorem earliest_sound {lo hi start : CycleExpr} {width : Nat} (ok : c.earliest lo hi width = some start) :
    Within c.span lo hi width start := by
  unfold earliest at ok
  obtain ⟨t,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact t.property

/-- A new fixed reservation must fit between its neighbors throughout
the scan. The map is keyed by start at the first scan coordinate. -/
def Clear (x : α) : Prop :=
  (∀ pair ∈ c.entries.getEntryLE? (c.start x).b, ∀ j ≤ c.span,
    (c.stop pair.2).eval j ≤ (c.start x).eval j) ∧
  (∀ pair ∈ c.entries.getEntryGE? (c.start x).b, ∀ j ≤ c.span,
    (c.stop x).eval j ≤ (c.start pair.2).eval j)

def reserve (x : α) : Option {m : Std.TreeMap Nat α //
    m = c.entries.insert (c.start x).b x ∧ c.Clear x} :=
  if left : (c.entries.getEntryLE? (c.start x).b).all (fun e => before c.span (c.stop e.2) (c.start x)) then
    if right : (c.entries.getEntryGE? (c.start x).b).all (fun e => before c.span (c.stop x) (c.start e.2)) then
      some ⟨_,rfl,by
        constructor
        · intro e he j hj
          change c.entries.getEntryLE? (c.start x).b = some e at he
          exact before_sound (by simpa [he] using left) hj
        · intro e he j hj
          change c.entries.getEntryGE? (c.start x).b = some e at he
          exact before_sound (by simpa [he] using right) hj⟩
    else none
  else none

def latest (lo hi : CycleExpr) (width : Nat) :
    Option {start // Within c.span lo hi width start} :=
  go (c.entries.size+1) hi (fun _ _ => Nat.le_refl _)
where
  go (fuel : Nat) (stop : CycleExpr) (bound : ∀ j ≤ c.span, stop.eval j ≤ hi.eval j) :
      Option {start // Within c.span lo hi width start} := do
    match fuel with
    | 0 => none
    | n+1 =>
      let t ← (Atomic.mk lo.b stop.b width).place .late
      let start : CycleExpr := ⟨stop.a,t.val⟩
      if h : c.span ≠ 0 ∧ lo.eval c.span > start.eval c.span then none
      else
        have fits : Within c.span lo hi width start := by
          intro j hj
          have low : before c.span lo start := by
            have first : lo.b ≤ start.b := t.property.2.1
            by_cases zero : c.span = 0
            · simp [before,zero,CycleExpr.eval,first]
            simp only [before,Bool.and_eq_true,decide_eq_true_eq]
            exact ⟨first,Nat.le_of_not_gt (fun gt => h ⟨zero,gt⟩)⟩
          refine ⟨before_sound low hj,Nat.le_trans ?_ (bound j hj)⟩
          simp only [start,CycleExpr.eval,Nat.add_assoc]
          exact Nat.add_le_add_left t.property.2.2 _
        let some (_,entry) := c.entries.getEntryLT? stop.b | return ⟨start,fits⟩
        if before c.span (c.stop entry) start then return ⟨start,fits⟩
        if next : before c.span (c.start entry) stop then
          go n (c.start entry) (fun j hj => Nat.le_trans (before_sound next hj) (bound j hj))
        else none

def capacity (lo hi : CycleExpr) : Nat := Id.run do
  let free (j : Nat) :=
    let a := lo.eval j
    let b := hi.eval j
    b-a - c.entries.foldl (fun sum _ row =>
      sum + (min b ((c.stop row).eval j) - max a ((c.start row).eval j))) 0
  return min (free 0) (free c.span)

/-- Every intervening tick belongs to a contiguous chain of reservations
that leave the target selector untouched. -/
inductive Retained (c : Timeline α) (neutral : α → Bool) (hi : CycleExpr) : CycleExpr → Prop
  | done : Retained c neutral hi hi
  | step {lo : CycleExpr} {row : α} : c.entries[lo.b]? = some row →
      c.start row = lo → neutral row → Retained c neutral hi (c.stop row) →
      Retained c neutral hi lo

private def liveThrough (neutral : α → Bool) (hi : CycleExpr) : Nat → CycleExpr → Bool
  | 0, _ => false
  | n+1, lo =>
    lo == hi || (c.entries[lo.b]?).any fun e =>
      c.start e == lo && neutral e && liveThrough neutral hi n (c.stop e)

theorem liveThrough_sound (neutral : α → Bool) (hi : CycleExpr)
    (ok : c.liveThrough neutral hi fuel lo) : c.Retained neutral hi lo := by
  induction fuel generalizing lo with
  | zero => simp [liveThrough] at ok
  | succ n ih =>
    simp only [liveThrough,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with eq | found
    · subst lo; exact .done
    cases h : c.entries[lo.b]? with
    | none => simp [h] at found
    | some row =>
      simp [h] at found
      exact .step h found.1.1 found.1.2 (ih found.2)

/-- One ordered data operation can establish the shared setup itself,
use an earlier setup or require a one-tick prefix. -/
structure Prepared (β : Type) where
  data : β
  width : Nat
  selfContained : Bool

structure Positioned (ops : List (Prepared β)) where
  start : CycleExpr
  width : Nat
  data : β
  inlineSetup : Bool
  separateSetup : Option CycleExpr
  source : ∃ op ∈ ops, data = op.data ∧ width = op.width + (if inlineSetup then 1 else 0) ∧
    (inlineSetup → op.selfContained = false)

/-- A selector may be reused only across an occupied, neutral interval.
A separately scheduled selector must itself lie after the preceding row. -/
inductive Setup (neutral : α → Bool) (lo : CycleExpr) (prior : Bool)
    (op : Prepared β) (p : Positioned ops) : Prop where
  | inline (alone : p.separateSetup = none) (establishes : op.selfContained ∨ p.inlineSetup) :
      Setup neutral lo prior op p
  | retained (alone : p.separateSetup = none) (prev : prior)
      (through : c.Retained neutral p.start lo) : Setup neutral lo prior op p
  | separate {x} (atTick : p.separateSetup = some x)
      (room : ∀ j ≤ c.span, lo.eval j ≤ x.eval j)
      (through : c.Retained neutral p.start (later x 1)) : Setup neutral lo prior op p

inductive Chain (neutral : α → Bool) (hi : CycleExpr) {ops : List (Prepared β)} :
    CycleExpr → Bool → List (Prepared β) → List (Positioned ops) → Prop where
  | nil {lo prev} : Chain neutral hi lo prev [] []
  | cons {lo prev op more} {p : Positioned ops} {ps}
      (data : p.data = op.data)
      (width : p.width = op.width + if p.inlineSetup then 1 else 0)
      (slot : Within c.span lo hi p.width p.start)
      (setup : c.Setup neutral lo prev op p)
      (tail : Chain neutral hi (later p.start p.width) true more ps) :
      Chain neutral hi lo prev (op :: more) (p :: ps)

private def position (neutral : α → Bool) (hi : CycleExpr)
    {ops : List (Prepared β)} (op : Prepared β) (hop : op ∈ ops)
    (cursor : CycleExpr) (prior : Bool) : Option (Positioned ops) := do
  let first ← c.earliest cursor hi 1
  let pair ← c.earliest first hi op.width
  let retained := prior && c.liveThrough neutral pair (c.entries.size+1) cursor
  let setup := !op.selfContained && !retained
  let split := setup && first != pair && c.liveThrough neutral pair (c.entries.size+1) (later first 1)
  let inlineSetup := setup && !split
  let width := op.width + (if inlineSetup then 1 else 0)
  let start ← (if inlineSetup then c.earliest pair hi width else some pair)
  return ⟨start,width,op.data,inlineSetup,(if split then some first else none),
    op,hop,rfl,rfl,by simp [inlineSetup,setup]; grind⟩

/-- Keep the setup across occupied neutral intervals only. Free holes
may be used by later scheduling decisions and cannot preserve state. -/
def ordered (neutral : α → Bool) (lo hi : CycleExpr) (ops : List (Prepared β)) :
    Option (List (Positioned ops)) := do
  let mut cursor := lo
  let mut out := []
  for hop : op in ops do
    let step ← c.position neutral hi op hop cursor (!out.isEmpty)
    out := step :: out
    cursor := later step.start step.width
  return out.reverse
private theorem positioned {ops : List (Prepared β)} {op : Prepared β} {hop : op ∈ ops}
    {neutral : α → Bool} {lo hi : CycleExpr} {prior : Bool} {p : Positioned ops}
    (ok : c.position neutral hi op hop lo prior = some p) :
    p.data = op.data ∧ p.width = op.width + (if p.inlineSetup then 1 else 0) ∧
    Within c.span lo hi p.width p.start ∧ c.Setup neutral lo prior op p := by
  unfold position at ok
  obtain ⟨first,hf,k⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨pair,hp,k⟩ := Option.bind_eq_some_iff.mp k
  dsimp only at k
  obtain ⟨x,hx,k⟩ := Option.bind_eq_some_iff.mp k
  cases k
  refine ⟨rfl,rfl,?_⟩
  have af := c.earliest_sound hf
  have ap := c.earliest_sound hp
  split at hx
  · rename_i inline
    have fit := c.earliest_sound hx
    refine ⟨fun j hj => ⟨Nat.le_trans (af j hj).1 (Nat.le_trans (ap j hj).1 (fit j hj).1),
      by simpa only [inline,↓reduceIte] using (fit j hj).2⟩,.inline ?_ (.inr inline)⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at inline
    simp only [inline.2, Bool.false_eq_true,↓reduceIte]
  · rename_i ext
    cases hx
    constructor
    · intro j hj
      simp only [ext]
      exact ⟨Nat.le_trans (af j hj).1 (ap j hj).1,(ap j hj).2⟩
    by_cases self : op.selfContained
    · exact .inline (by simp [self]) (.inl self)
    by_cases live : prior && c.liveThrough neutral pair (c.entries.size+1) lo
    · exact .retained (by simp [live]) (Bool.and_eq_true_iff.mp live).1
        (c.liveThrough_sound _ _ (Bool.and_eq_true_iff.mp live).2)
    simp only [Bool.not_eq_true] at self live
    simp [self,live] at ext
    refine .separate (x := first) (by simp [self,live,ext]) ?_ (c.liveThrough_sound _ _ ext.2)
    exact fun j hj => (af j hj).1
theorem ordered_sound {ops : List (Prepared β)} {neutral : α → Bool} {lo hi : CycleExpr}
    {ps : List (Positioned ops)} (ok : c.ordered neutral lo hi ops = some ps) :
    c.Chain neutral hi lo false ops ps := by
  unfold ordered at ok
  simp only [bind_pure_comp,List.forIn'_yield_eq_foldlM] at ok
  let step := fun (b : CycleExpr × List (Positioned ops)) (x : {x // x ∈ ops}) =>
    (fun p : Positioned ops => (later p.start p.width,p :: b.2)) <$>
      c.position neutral hi x.val x.property b.1 (!b.2.isEmpty)
  have aux (xs : List {x // x ∈ ops}) (start : CycleExpr) (acc : List (Positioned ops))
      (res) (run : xs.foldlM step (start,acc) = some res) :
      ∃ ys, c.Chain neutral hi start (!acc.isEmpty) (xs.map Subtype.val) ys ∧
        res.2.reverse = acc.reverse ++ ys := by
    induction xs generalizing start acc with
    | nil => cases run; exact ⟨[],.nil,(List.append_nil _).symm⟩
    | cons x xs ih =>
      rw [List.foldlM_cons] at run
      obtain ⟨state,one,tail⟩ := Option.bind_eq_some_iff.mp run
      unfold step at one
      obtain ⟨p,placed,rfl⟩ := Option.map_eq_some_iff.mp one
      obtain ⟨ys,chain,eq⟩ := ih _ _ tail
      obtain ⟨data,width,slot,sel⟩ := c.positioned placed
      exact ⟨p :: ys,.cons data width slot sel chain,by simpa using eq⟩
  obtain ⟨res,run,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨ys,chain,eq⟩ := aux ops.attach lo [] res run
  rw [eq]
  simpa using chain
end Timeline
end Scheduling.Placement
