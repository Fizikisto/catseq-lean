import Pipeline.RTMQ.Host.Actions

open CatSeq
namespace Pipeline.RTMQ.Host.Coherent
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source IslandScheduler

variable {s : Schema} {b : Binding s} {zero : Int} {past future : List (Item s)} {x : Item s}

/-- Only the latest effective selector and the last load to each register
are live. These obligations survive a TIM gap unchanged. -/
def held (b : Binding s) (zero : Int) (past : List (Item s)) : Live := fun c mem ready =>
  (∀ z ∈ past, ∀ lane : Fin 128, z.1.allocation.selects lane →
    (∀ y ∈ past, z.1.start.b < y.1.start.b → y.1.allocation.passive) → retains lane c) ∧
  (∀ z ∈ past, ∀ j v, z.1.payload = .words (loadImm j v) →
    (∀ y ∈ past, z.1.start.b < y.1.start.b → ¬ y.1.allocation.writes j) →
    Rwg.Loaded j v ((zero + begins b z).toNat + immWidth v + 1) mem ready)

theorem held_nil : held b zero [] = free := by
  funext c m r
  simp [held,free]

private theorem old {α : Type} {p : α → Prop} {xs : List α} {x : α}
    (h : ∀ y ∈ xs ++ [x], p y) : ∀ y ∈ xs, p y :=
  fun y hy => h y (List.mem_append_left _ hy)

theorem held.selected {lane : Fin 128}
    (next : ∀ y ∈ past, y.1.start.b < x.1.start.b)
    (select : x.1.allocation.selects lane) :
    AfterSelect lane (held b zero past) (held b zero (past ++ [x])) := by
  have notPassive : ¬x.1.allocation.passive := by
    rcases select with h|⟨_,h,_⟩ <;> simp [Allocation.passive,h,selectBank,selectorNeutral]
  have noReg (j v) : x.1.payload ≠ .words (loadImm j v) := by
    change x.1.allocation.payload ≠ _
    unfold loadImm;split <;> rcases select with h|⟨_,h,_⟩ <;> simp [h,loadWord,selectBank]
  intro c m r live d cursor
  constructor
  · intro z hz i selected last
    rcases List.mem_append.mp hz with earlier|same
    · exact False.elim (notPassive (last x (by simp) (next _ earlier)))
    obtain rfl := List.mem_singleton.mp same
    suffices i = lane from this.symm ▸ cursor
    rcases select with h|⟨t,h,eq⟩
    · rcases selected with g|⟨u,g,_⟩ <;> rw [h] at g <;> try contradiction
      simp [selectBank,BitVec.ofNat_eq_ofNat] at g
      have n := congrArg BitVec.toNat g
      simp only [BitVec.toNat_ofNat] at n
      omega
    rcases selected with g|⟨u,g,other⟩ <;> rw [h] at g <;> try contradiction
    cases g
    exact other.symm.trans eq
  intro z hz j v write last
  rcases List.mem_append.mp hz with earlier|same
  · exact live.2 _ earlier _ _ write (old last)
  obtain rfl := List.mem_singleton.mp same
  exact False.elim (noReg _ _ write)

theorem held.load {j : Reg} {v}
    (next : ∀ y ∈ past, y.1.start.b < x.1.start.b)
    (write : x.1.payload = .words (loadImm j v)) :
    ∀ c m r, held b zero past c m r →
      held b zero (past ++ [x]) c (m.set! j.toNat v)
        (r.set! j.toNat ((zero + begins b x).toNat+immWidth v+1)) := by
  intro c m r live
  constructor
  · intro z hz i selected last
    rcases List.mem_append.mp hz with earlier|same
    · exact live.1 _ earlier _ selected (old last)
    obtain rfl := List.mem_singleton.mp same
    unfold loadImm at write;split at write <;> simp [Allocation.selects,CalendarEntry.allocation,write,loadWord,selectBank] at selected
  intro z hz k w pay last
  rcases List.mem_append.mp hz with earlier|same
  · apply (live.2 _ earlier _ _ pay (old last)).keep
    intro eq
    exact last x (by simp) (next z earlier) ⟨v,by rw [← eq];exact write⟩
  obtain rfl := List.mem_singleton.mp same
  rw [write] at pay
  obtain ⟨rfl,rfl⟩ := loadImm_inj (Work.words.inj pay)
  exact Rwg.Loaded.write (Nat.le_refl _)

theorem held.silent (sel : ∀ lane, ¬ x.1.allocation.selects lane)
    (write : ∀ j, ¬ x.1.allocation.writes j) :
    ∀ c m r, held b zero past c m r → held b zero (past ++ [x]) c m r := by
  intro c m r live
  constructor
  · intro z hz i selected last
    rcases List.mem_append.mp hz with earlier|same
    · exact live.1 _ earlier _ selected (old last)
    obtain rfl := List.mem_singleton.mp same
    exact False.elim (sel i selected)
  intro z hz j v pay last
  rcases List.mem_append.mp hz with earlier|same
  · exact live.2 _ earlier _ _ pay (old last)
  obtain rfl := List.mem_singleton.mp same
  exact False.elim (write j ⟨v,pay⟩)

/-- Projection of the validated affine calendar into bound Host times. -/
structure Clock (b : Binding s) (zero : Int) (cal : Calendar Work) (items : List (Item s)) : Prop where
  valid : (cal.timeline 0).Valid
  rows : items.map Prod.fst = cal.toList.map Prod.snd
  sorted : items.Pairwise (fun x y => x.1.start.b < y.1.start.b)
  shift : items.Pairwise (fun x y => (x.2.eval b).cycles ≤ (y.2.eval b).cycles)
  base : ∀ x ∈ items, 0 ≤ zero + (x.2.eval b).cycles

variable {cal : Calendar Work} {items : List (Item s)}

theorem clock_of_view (valid : (cal.timeline 0).Valid)
    (view : items.map Prod.fst = cal.toList.map Prod.snd)
    (shift : items.Pairwise (fun x y => (x.2.eval b).cycles ≤ (y.2.eval b).cycles))
    (base : ∀ x ∈ items, 0 ≤ zero + (x.2.eval b).cycles) : Clock b zero cal items := by
  have sorted : cal.toList.Pairwise (fun a b => a.1 < b.1) := by
    simpa only [Nat.compare_eq_lt] using (Std.TreeMap.ordered_keys_toList (t := cal))
  refine ⟨valid,view,?_,shift,base⟩
  suffices h : (items.map Prod.fst).Pairwise (fun x y => x.start.b < y.start.b) from
    (List.pairwise_map (f := Prod.fst)).mp h
  rw [view,List.pairwise_map]
  apply sorted.imp_of_mem
  intro x y a d lt
  have first : x.2.start.b = x.1 := valid.key (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp a)
  have last : y.2.start.b = y.1 := valid.key (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp d)
  exact first.symm ▸ last.symm ▸ lt

theorem Clock.view (h : Clock b zero cal items) :
    items.map (fun z => z.1.allocation) = cal.allocations := by
  simpa only [List.map_map,Function.comp_def,Calendar.allocations] using
    congrArg (List.map CalendarEntry.allocation) h.rows

theorem Clock.find (h : Clock b zero cal items) {a : Allocation} (mem : a ∈ cal.allocations) :
    ∃ y ∈ items, y.1.allocation = a := by
  rw [← h.view] at mem
  exact List.mem_map.mp mem

theorem Clock.member (h : Clock b zero cal items) (mem : x ∈ items) :
    x.1.allocation ∈ cal.allocations := h.view ▸ List.mem_map_of_mem (f := fun z : Item s => z.1.allocation) mem



theorem Clock.lookup (h : Clock b zero cal items) (mem : x ∈ items) :
    cal[x.1.start.b]? = some x.1 := by
  have e : x.1 ∈ items.map Prod.fst := List.mem_map_of_mem mem
  rw [h.rows] at e
  obtain ⟨⟨k,y⟩,hy,eq⟩ := List.mem_map.mp e
  have got := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hy
  have key : y.start.b = k := h.valid.key got
  change y = x.1 at eq
  rw [← eq,key]
  exact got

theorem Clock.stop (h : Clock b zero cal items) {y : Item s} (hx : x ∈ items) (hy : y ∈ items)
    (lt : x.1.start.b < y.1.start.b) : x.1.start.b + x.1.length ≤ y.1.start.b := by
  have t := h.valid.ordered (h.lookup hx) (h.lookup hy) lt 0 (Nat.le_refl _)
  simpa [Calendar.timeline,CalendarEntry.stop,later,Scheduling.CycleExpr.eval] using t

theorem Clock.prior (h : Clock b zero cal (past ++ x::future)) :
    ∀ y ∈ past, y.1.start.b < x.1.start.b :=
  fun y hy => (List.pairwise_append.mp h.sorted).2.2 y hy x (.head _)

theorem Clock.left (h : Clock b zero cal (past ++ x::future)) {z : Item s}
    (mem : z ∈ past ++ x::future) (lt : z.1.start.b < x.1.start.b) : z ∈ past := by
  rcases List.mem_append.mp mem with done|later
  · exact done
  rcases List.mem_cons.mp later with rfl|hy
  · omega
  have after := (List.pairwise_cons.mp (List.pairwise_append.mp h.sorted).2.1).1 z hy
  omega


variable {caps : RwgCaps} {rows : List Allocation} {varying book leases sites last}

theorem Clock.cursor (h : Clock b zero cal (past ++ x::future))
    (alloc : Allocated 0 cal caps varying book leases sites rows last)
    (perm : cal.allocations.Perm rows)
    {t : ToneRow} (payload : x.1.payload = .tone [t]) (omitted : t.select = false)
    {c m r} (live : held b zero past c m r) : retains t.lane c := by
  have here : x ∈ past ++ x::future := List.mem_append_right _ (.head _)
  obtain ⟨a,ha,sel,lt,through⟩ := alloc.selector h.valid (fun _ hz => perm.mem_iff.mpr hz)
    (perm.mem_iff.mp (h.member here)) payload omitted
  obtain ⟨z,hz,rfl⟩ := h.find ha
  refine live.1 z (h.left hz lt) _ sel ?_
  intro y hy early
  have mem : y ∈ past ++ x::future := List.mem_append_left _ hy
  exact through _ (h.member mem) (h.stop hz mem early) (h.prior _ hy)

theorem Clock.read (h : Clock b zero cal (past ++ x::future))
    (alloc : Allocated 0 cal caps varying book leases sites rows last)
    (perm : cal.allocations.Perm rows)
    {a : Allocation} (mem : a ∈ rows) {j v} (payload : a.payload = .words (loadImm j v))
    (due : a.due.b = x.1.start.b)
    {c m r} (live : held b zero past c m r) :
    Rwg.Loaded j v (zero + begins b x).toNat m r := by
  obtain ⟨mature,safe⟩ := alloc.leases mem (j := j) ⟨v,payload⟩
  obtain ⟨z,hz,rfl⟩ := h.find (perm.mem_iff.mpr mem)
  rw [due] at mature
  unfold Allocation.readyAt at mature
  rw [payload] at mature
  simp only [loadImm_length, CalendarEntry.allocation] at mature
  have old := h.left hz (by omega)
  have good := live.2 z old j v payload (by
    intro y hy later
    apply safe _ (perm.mem_iff.mp (h.member (List.mem_append_left _ hy))) later
    rw [due]; exact Nat.le_of_lt (h.prior _ hy))
  have delay := (List.pairwise_append.mp h.shift).2.2 z old x (.head _)
  have base := h.base z hz
  refine ⟨good.1,Nat.le_trans good.2 ?_⟩
  unfold begins
  omega

end Pipeline.RTMQ.Host.Coherent
