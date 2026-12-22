import RTMQ.Conversion.ScheduleToMachine.RwgProtection

namespace RTMQ.Lowering.IslandScheduler
open RTMQ.Spec RTMQ.IR Scheduling.Placement.Timeline
open Scheduling.Placement (frontier frontier_sound)

def Allocation.onLane (lane : Fin 128) (a : Allocation) : Bool :=
  match a.payload with
  | .tone [r] => r.lane == lane
  | _ => false

theorem Allocation.onLane_iff (lane : Fin 128) (a : Allocation) :
    onLane lane a ↔ ∃ t, a.payload = .tone [t] ∧ t.lane = lane := by
  unfold onLane
  split <;> simp_all

def laneFloor (b : Booking) (lane : Fin 128) := (b.laneRelease[lane.val]?.getD (.fixed 0)).b

def OrderedLane (b d : Booking) (lane : Fin 128) (xs : List Allocation) : Prop :=
  let relevant := xs.filter (Allocation.onLane lane)
  laneFloor b lane ≤ laneFloor d lane ∧
  (∀ a ∈ relevant, laneFloor b lane ≤ a.start.b ∧ a.start.b < laneFloor d lane) ∧
  relevant.Pairwise (fun x y => x.start.b < y.start.b)


variable {span : Nat} {caps : RwgCaps} {idx : Fin 128} {tone : ToneSpec} {known : KnownRows}

theorem OrderedLane.append {b d e lane xs ys}
    (l : OrderedLane b d lane xs) (r : OrderedLane d e lane ys) :
    OrderedLane b e lane (xs ++ ys) := by
  unfold OrderedLane at *
  rw [List.filter_append]
  refine ⟨Nat.le_trans l.1 r.1,?_,List.pairwise_append.mpr ⟨l.2.2,r.2.2,?_⟩⟩
  · intro a ha
    rcases List.mem_append.mp ha with left|right
    · exact ⟨(l.2.1 a left).1,Nat.lt_of_lt_of_le (l.2.1 a left).2 r.1⟩
    exact ⟨Nat.le_trans l.1 (r.2.1 a right).1,(r.2.1 a right).2⟩
  · intro x hx y hy
    exact Nat.lt_of_lt_of_le (l.2.1 x hx).2 (r.2.1 y hy).1

private theorem filterLane {ctx : Deadline} {select : Work} (lane : Fin 128)
    (literal : ∃ w, select = .words w)
    (ps : List (Positioned ((tone.dirtyRows idx caps known).map prepareRow))) :
    ((ps.flatMap (uploadRows ctx select)).map CalendarEntry.allocation).filter (Allocation.onLane lane) =
      if idx = lane then ps.map (fun step =>
        ⟨step.start,step.width,ctx.calibratedIssueCycle,Work.tone [placedRow step]⟩) else [] := by
  obtain ⟨w,rfl⟩ := literal
  induction ps with
  | nil => simp
  | cons step ps ih =>
    rw [List.flatMap_cons,List.map_append,List.filter_append,ih]
    have laneEq := (placedRow_exact step).2.1
    unfold uploadRows
    split <;> by_cases eq : idx = lane <;>
      simp [CalendarEntry.allocation,Allocation.onLane,laneEq,eq]


private theorem orderedPositions {c : Calendar Work} {lo hi prev more}
    {ps : List (Positioned ((tone.dirtyRows idx caps known).map prepareRow))}
    (chain : (c.timeline span).Chain (·.preservesSelector) hi lo prev more ps)
    (base : CycleExpr) (bound : base.b ≤ lo.b) :
    let done := ps.foldl (fun _ p => later p.start p.width) base
    base.b ≤ done.b ∧ (∀ p ∈ ps, base.b ≤ p.start.b ∧ p.start.b < done.b) ∧
      ps.Pairwise (fun x y => x.start.b < y.start.b) := by
  induction chain generalizing base with
  | nil => simp
  | @cons lo prev op more p ps _ _ slot _ _ ih =>
    have lower : base.b ≤ p.start.b := Nat.le_trans bound
      (by simpa [Scheduling.CycleExpr.eval] using (slot 0 (Nat.zero_le _)).1)
    have width : p.start.b < (later p.start p.width).b := by
      rw [← (placedRow_exact p).2.2]
      unfold later ToneRow.words
      simp only
      split <;> try split
      all_goals simp [writeWord]
    obtain ⟨limit,range,sorted⟩ := ih (later p.start p.width) (Nat.le_refl _)
    have last := Nat.lt_of_lt_of_le width limit
    refine ⟨Nat.le_trans lower (Nat.le_of_lt last),List.forall_mem_cons.mpr ⟨⟨lower,last⟩,?_⟩,
      List.pairwise_cons.mpr ⟨?_,sorted⟩⟩
    · intro y hy
      exact ⟨Nat.le_trans lower (Nat.le_trans (Nat.le_of_lt width) (range y hy).1),(range y hy).2⟩
    · intro y hy
      exact Nat.lt_of_lt_of_le width (range y hy).1

theorem Upload.ordered {cal varying due b d rows} (lane : Fin 128)
    (h : Upload span cal caps idx tone varying due b d rows) :
    OrderedLane b d lane rows := by
  obtain ⟨_,_,_,_,lo,ps,_,_,lower,chain,rfl,next⟩ := h
  unfold OrderedLane
  rw [filterLane lane ⟨_,rfl⟩]
  split
  · rename_i same
    subst lane
    have bound := lower 0 (Nat.zero_le _)
    simp [Scheduling.CycleExpr.eval] at bound
    obtain ⟨higher,range,sorted⟩ := orderedPositions chain _ bound
    have front : ∀ a q : CycleExpr, laneFloor b idx ≤
        (frontier span a (frontier span q (b.laneRelease[idx.val]?.getD (.fixed 0)))).b := by
      intro a q
      have inner := frontier_sound q (b.laneRelease[idx.val]?.getD (.fixed 0)) (Nat.zero_le span)
      have outer := frontier_sound a (frontier span q (b.laneRelease[idx.val]?.getD (.fixed 0))) (Nat.zero_le span)
      simp [Scheduling.CycleExpr.eval] at inner outer
      exact Nat.le_trans (Nat.max_le.mp inner).2 (Nat.max_le.mp outer).2
    rw [next]
    simp only [laneFloor,Std.TreeMap.getElem?_insert_self,Option.getD_some]
    refine ⟨Nat.le_trans (front _ _) higher,?_,List.pairwise_map.mpr sorted⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨Nat.le_trans (front _ _) (range _ hy).1,(range _ hy).2⟩
  · rename_i ne
    rw [next]
    simp [laneFloor,Std.TreeMap.getElem?_insert,ne]


theorem Peripheral.ordered {k due plan b d leases after rows} (lane : Fin 128)
    (h : Peripheral span k due plan b d leases after rows) :
    OrderedLane b d lane rows := by
  have empty : rows.filter (Allocation.onLane lane) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨xs,pay⟩ := h.words hx
    simp [Allocation.onLane,pay]
  obtain ⟨_,_,_,_,_,charged,rfl,_⟩ := h
  simp [OrderedLane,empty,laneFloor,charged.lane]

theorem Allocated.ordered {cal varying b d sites leases rows} (lane : Fin 128)
    (h : Allocated span cal caps varying b leases sites rows d) :
    OrderedLane b d lane rows := by
  induction h with
  | done => simp [OrderedLane]
  | stage upload _ ih => exact (upload.ordered lane).append ih
  | issue _ _ setup _ ih => exact (setup.ordered lane).append ih

/-- Sorting the actual allocations cannot permute any lane's staging
writes. No ordering is imposed on unrelated lanes. -/
theorem Allocated.lane_order {cal varying b d sites leases rows xs}
    (h : Allocated span cal caps varying b leases sites rows d)
    (perm : List.Perm xs rows)
    (sorted : xs.Pairwise fun a b => a.start.b < b.start.b) (lane : Fin 128) :
    xs.filter (Allocation.onLane lane) = rows.filter (Allocation.onLane lane) :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ lt gt => False.elim (Nat.lt_asymm lt gt))
    (sorted.filter _) (h.ordered lane).2.2 (perm.filter _)


private theorem chainUpper {c : Calendar Work} {lo hi prev more}
    {ps : List (Positioned ((tone.dirtyRows idx caps known).map prepareRow))}
    (chain : (c.timeline span).Chain (·.preservesSelector) (later hi 1) lo prev more ps) :
    ∀ p ∈ ps, p.start.b < hi.b := by
  induction chain with
  | nil => simp
  | @cons _ _ _ _ p _ _ _ slot _ _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih⟩
    have upper := (slot 0 (Nat.zero_le _)).2
    simp [Scheduling.CycleExpr.eval,later] at upper
    have width : 2 ≤ p.width := by
      rw [← (placedRow_exact p).2.2]
      unfold ToneRow.words
      split <;> try split
      all_goals simp [writeWord]
    omega

theorem Upload.before_due {cal varying due b d rows}
    (h : Upload span cal caps idx tone varying due b d rows) (lane : Fin 128)
    (a : Allocation) (mem : a ∈ rows.filter (Allocation.onLane lane)) :
    a.start.b < due.b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,chain,rfl,_⟩ := h
  rw [filterLane lane ⟨_,rfl⟩] at mem
  split at mem <;> try contradiction
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  exact chainUpper chain p hp

theorem Allocated.before_due {cal varying b d sites leases rows}
    (h : Allocated span cal caps varying b leases sites rows d)
    (key : Nat) (order : ∀ i ∈ sites, i.1.b ≤ key) (lane : Fin 128) :
    ∀ a ∈ rows.filter (Allocation.onLane lane), a.start.b < key := by
  induction h with
  | done => simp
  | stage upload _ ih =>
    rw [List.filter_append]
    intro a ha
    rcases List.mem_append.mp ha with first|tail
    · exact Nat.lt_of_lt_of_le (upload.before_due lane a first) (order _ (.head _))
    exact ih (fun z hz => order z (.tail _ hz)) _ tail
  | issue _ _ prep _ ih =>
    rw [List.filter_append]
    intro a ha
    rcases List.mem_append.mp ha with first|tail
    · obtain ⟨mem,same⟩ := List.mem_filter.mp first
      obtain ⟨_,pay⟩ := prep.words mem
      simp [Allocation.onLane,pay] at same
    exact ih (fun z hz => order z (.tail _ hz)) _ tail

theorem Allocated.at_strobe {cal varying b mid d sites before after leases ls rows xs}
    (h : Allocated span cal caps varying b leases sites rows d)
    (cut : rows = before ++ after)
    (left : Allocated span cal caps varying b leases earlierSites before mid)
    (right : Allocated span cal caps varying mid ls laterSites after d)
    (key : Nat) (past : ∀ i ∈ earlierSites, i.1.b ≤ key)
    (future : ∀ i ∈ laterSites, key ≤ i.1.b)
    (perm : List.Perm xs rows)
    (sorted : xs.Pairwise fun a b => a.start.b < b.start.b)
    (lane : Fin 128) (fence : key + parUpdCycles ≤ mid.toneReady[lane.val/32].b) :
    (xs.filter (Allocation.onLane lane)).filter (fun a => a.start.b < key) =
      before.filter (Allocation.onLane lane) := by
  rw [h.lane_order perm sorted lane,cut,List.filter_append,List.filter_append]
  rw [List.filter_eq_self.mpr (fun a ha => decide_eq_true (left.before_due key past lane a ha))]
  suffices r : (after.filter (Allocation.onLane lane)).filter (fun a => a.start.b < key) = [] by
    rw [r,List.append_nil]
  apply List.filter_eq_nil_iff.mpr
  intro a ha
  obtain ⟨mem,same⟩ := List.mem_filter.mp ha
  obtain ⟨t,pay,eq⟩ := (Allocation.onLane_iff _ _).mp same
  have late := right.protected ⟨lane.val/32,by omega⟩ key fence future mem pay (by rw [eq])
  simp; omega


end RTMQ.Lowering.IslandScheduler
