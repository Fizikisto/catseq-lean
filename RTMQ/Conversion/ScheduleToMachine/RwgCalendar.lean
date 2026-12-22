import RTMQ.Conversion.ScheduleToMachine.IslandScheduler

namespace RTMQ.Lowering.IslandScheduler
open RTMQ.Spec RTMQ.IR

namespace Calendar
variable {c d e : Calendar Work} {span : Nat}

def neutral (x : CalendarEntry Work) : Bool :=
  match x.payload with
  | .words [w] => selectorNeutral w
  | _ => false

def Tagged (c : Calendar Work) : Prop :=
  ∀ {k : Nat} {x}, c[k]? = some x → x.preservesSelector → neutral x

theorem records.tagged {fixed : List (RigidIssue Work)} (h : c.records fixed)
    (ok : ∀ i ∈ fixed, ∃ w, i.payload = .words [w] ∧ selectorNeutral w) : Tagged c := by
  intro k row atKey _
  have same := h k
  rw [atKey] at same
  cases eq : fixed.find? (fun i => i.start.b == k) with
  | none => simp [eq] at same
  | some i =>
    obtain ⟨w,hw,safe⟩ := ok i (List.mem_of_find?_eq_some eq)
    simp [eq] at same
    simpa [neutral,same.2.2.2,hw] using safe

/-- Every interval already usable as a selector bridge stays at its key,
with the same endpoints and a selector-neutral instruction. -/
structure Preserves (c d : Calendar Work) : Prop where
  tags : Tagged c → Tagged d
  keep : ∀ {k : Nat} {x}, c[k]? = some x → neutral x →
    ∃ y, d[k]? = some y ∧ y.start = x.start ∧ y.stop = x.stop ∧ neutral y

theorem Preserves.refl (c : Calendar Work) : Preserves c c :=
  ⟨id,fun h x => ⟨_,h,rfl,rfl,x⟩⟩

theorem Preserves.trans (a : Preserves c d) (b : Preserves d e) : Preserves c e := by
  refine ⟨b.tags ∘ a.tags,?_⟩
  intro k x h nx
  obtain ⟨y,hy,l,r,ny⟩ := a.keep h nx
  obtain ⟨z,hz,ll,rr,nz⟩ := b.keep hy ny
  exact ⟨z,hz,ll.trans l,rr.trans r,nz⟩

theorem Preserves.retained {lo hi : CycleExpr} (p : Preserves c d) (tags : Tagged c)
    (live : (timeline c span).Retained (·.preservesSelector) hi lo) :
    (timeline d span).Retained neutral hi lo := by
  induction live with
  | done => exact .done
  | @step lo x key start kept _ ih =>
    obtain ⟨y,hy,l,r,ny⟩ := p.keep key (tags key kept)
    exact .step hy (l.trans start) ny (by change (timeline d span).Retained Calendar.neutral hi y.stop; rw [r]; exact ih)

end Calendar
namespace Plan
variable {fixed : List (RigidIssue Work)} {fits : Work → Nat → Bool} {span : Nat}
  {c out : Plan span fixed fits}

theorem prepare_preserves {ctx at_ width v}
    (ok : c.prepare ctx at_ width v = .ok out) :
    Calendar.Preserves c.rows out.rows := by
  by_cases zero : width = 0
  · subst width
    cases ok
    exact .refl _
  obtain ⟨new,rfl'⟩ := prepare_insert zero ok
  rw [rfl']
  constructor
  · intro prior k x h tag
    simp only [Std.TreeMap.getElem?_insert,Nat.compare_eq_eq] at h
    split at h
    · cases h; contradiction
    exact prior h tag
  · intro k x h neutral
    have ne : at_.b ≠ k := by
      intro e
      rw [← e,new] at h
      contradiction
    exact ⟨x,by simpa [Std.TreeMap.getElem?_insert,ne] using h,rfl,rfl,neutral⟩

theorem refine_preserves {ctx reg} {p : PeripheralPlan} {tag : Bool} (legal : tag → selectorNeutral p.issue)
    (ok : c.refine ctx .machine p reg tag = .ok out) :
    Calendar.Preserves c.rows out.rows := by
  obtain ⟨⟨x,w,hx,_,_,_,issued,hw⟩,others⟩ := Calendar.refine_spec (refine_effect ok)
  have neutral (safe : selectorNeutral p.issue) :
      Calendar.neutral {x with payload := w, preservesSelector := tag} := by
    cases e : p.splitMask with
    | none =>
      rw [literal_encoding e issued,(Encoding.machine_issue issued).1]
      exact safe
    | some pair =>
      obtain ⟨m,v,a⟩ := pair
      rw [(mask_encoding e issued).1]
      cases v <;> rfl
  constructor
  · intro prior k row found marked
    by_cases key : k = ctx.calibratedIssueCycle.b
    · subst k
      rw [hw] at found
      cases found
      exact neutral (legal marked)
    rw [others k key] at found
    exact prior found marked
  · intro k row found safe
    by_cases key : k = ctx.calibratedIssueCycle.b
    · subst k
      rw [hx] at found
      cases found
      refine ⟨_,hw,rfl,rfl,neutral ?_⟩
      simpa [Calendar.neutral,(Encoding.machine_issue issued).1] using safe
    exact ⟨row,by rw [others k key,found],rfl,rfl,safe⟩

end Plan

/-- No later row in a retained interval can change the cursor, even if
it was inserted after the original selector choice. -/
theorem Calendar.Preserves.between {c d : Calendar Work} {span : Nat}
    {lo hi : CycleExpr} (p : Calendar.Preserves c d) (tags : Calendar.Tagged c)
    (valid : (timeline d span).Valid)
    (live : (timeline c span).Retained (·.preservesSelector) hi lo)
    {key : Nat} {row} (found : d[key]? = some row) (left : lo.b ≤ key) (right : key < hi.b) :
    Calendar.neutral row := by
  have path := p.retained tags live
  clear live
  induction path with
  | done => omega
  | @step a x hit start kept _ ih =>
    by_cases eq : a.b = key
    · subst key
      change d[a.b]? = some x at hit
      rw [hit] at found
      cases found
      exact kept
    apply ih
    have order := valid.ordered hit found (by omega) 0 (Nat.zero_le _)
    have index := valid.key found
    simpa [Scheduling.CycleExpr.eval,index] using order

namespace Calendar
variable {c d e : Calendar Work}

structure Added (c d : Calendar Work) (rows : List (CalendarEntry Work)) : Prop
    extends Preserves c d where
  exactRows : (d.toList.map Prod.snd).Perm (rows ++ c.toList.map Prod.snd)

theorem Added.refl (c : Calendar Work) : Added c c [] :=
  ⟨.refl _,.refl _⟩

theorem Added.trans {xs ys} (a : Added c d xs) (b : Added d e ys) : Added c e (xs ++ ys) := by
  refine ⟨a.toPreserves.trans b.toPreserves,?_⟩
  apply b.exactRows.trans
  apply (a.exactRows.append_left ys).trans
  rw [← List.append_assoc]
  exact List.perm_append_comm.append_right _

end Calendar

theorem Plan.prepared {fixed : List (RigidIssue Work)} {fits : Work → Nat → Bool} {span : Nat}
    {c out : Plan span fixed fits} {ctx at_ width v}
    (pos : width ≠ 0) (ok : c.prepare ctx at_ width v = .ok out) :
    Calendar.Added c.rows out.rows [⟨at_,width,v,ctx,false⟩] := by
  refine ⟨prepare_preserves ok,?_⟩
  obtain ⟨fresh,eq⟩ := prepare_insert pos ok
  rw [eq]
  apply (Std.TreeMap.toList_insert_perm.map Prod.snd).trans
  rw [List.filter_eq_self.mpr]
  · exact .refl _
  rintro ⟨k,x⟩ hx
  have old := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hx
  simp
  intro e; subst k
  rw [fresh] at old
  contradiction

open Scheduling.Placement.Timeline (Prepared Positioned)
open Scheduling.Placement (frontier)

variable {fixed : List (RigidIssue Work)} {fits : Work → Nat → Bool} {span : Nat}

def uploadRows {ops : List (Prepared ToneRow)} (ctx : Deadline) (select : Work)
    (p : Positioned ops) : List (CalendarEntry Work) :=
  let row : CalendarEntry Work := ⟨p.start,p.width,.tone [placedRow p],ctx,false⟩
  match p.separateSetup with
  | none => [row]
  | some x => [⟨x,1,select,ctx,false⟩,row]

private theorem bind_ok {x : Except ScheduleError α} {f : α → Except ScheduleError β}
    (ok : (x >>= f) = Except.ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

private theorem uploaded {ctx : Deadline} {port : Fin 4} {select : Work}
    {caps idx known} {tone : ToneSpec}
    {ps : List (Positioned ((tone.dirtyRows idx caps known).map prepareRow))}
    {acc res : CycleExpr × Plan span fixed fits × Booking}
    (ok : ps.foldlM (upload ctx Work.tone select port) acc = .ok res) :
    Calendar.Added acc.2.1.rows res.2.1.rows (ps.flatMap (uploadRows ctx select)) ∧
    res.2.2 = {acc.2.2 with firstTone := res.2.2.firstTone} ∧
    res.1 = ps.foldl (fun _ p => later p.start p.width) acc.1 := by
  induction ps generalizing acc with
  | nil => cases ok; exact ⟨.refl _,rfl,rfl⟩
  | cons p ps ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next,step,tail⟩ := bind_ok ok
    obtain ⟨mid,chosen,made,stop,book⟩ := upload_effect step
    obtain ⟨added,unchanged,clock⟩ := ih tail
    have pos : p.width ≠ 0 := by
      rw [← (placedRow_exact p).2.2]
      unfold ToneRow.words
      split <;> simp [writeWord]
      split <;> simp
    refine ⟨?_,?_,by rw [List.foldl_cons,← stop,clock]⟩
    · rw [List.flatMap_cons]
      apply Calendar.Added.trans _ added
      have row := Plan.prepared pos made
      unfold uploadRows
      cases e : p.separateSetup <;> rw [e] at chosen
      · subst mid; exact row
      · exact (Plan.prepared (by decide) chosen).trans row
    · rw [unchanged,book]


theorem scheduleTone_result {c : Plan span fixed fits} {ctx : Deadline} {book : Booking}
    {caps idx tone varying out} {selectLane : Fin 128 → Work}
    (ok : scheduleTone Work.tone selectLane span ctx book caps idx tone c varying = .ok out) :
    let invalidate := fun bank : StagingBank => if varying.isEmpty then bank else bank.forget idx varying
    let rows := tone.dirtyRows idx caps ((invalidate book.staging).known idx)
    let port : Fin 4 := ⟨idx.val/32, by omega⟩
    let release := frontier span book.callFence (frontier span book.toneReady[port]
      (book.laneRelease[idx.val]?.getD (.fixed 0)))
    idx.val % 32 < caps.tonesPerPort ∧ tone.fitsCaps caps ∧
    ∃ (lo : CycleExpr) (ps : List (Positioned (rows.map prepareRow))),
      (∀ j ≤ span, release.eval j ≤ lo.eval j) ∧
      (c.rows.timeline span).Chain (·.preservesSelector) (later ctx.calibratedIssueCycle 1)
        lo false (rows.map prepareRow) ps ∧
      Calendar.Added c.rows out.2.rows (ps.flatMap (uploadRows ctx (selectLane idx))) ∧
      out.1 = {book with
        firstTone := out.1.firstTone
        staging := invalidate (book.staging.record idx caps tone)
        laneRelease := book.laneRelease.insert idx.val
          (ps.foldl (fun _ p => later p.start p.width) release)} := by
  intro invalidate rows port release
  by_cases safe : (decide (idx.val % 32 < caps.tonesPerPort) && tone.fitsCaps caps) = true
  · have good := Bool.and_eq_true_iff.mp safe
    refine ⟨of_decide_eq_true good.1,good.2,?_⟩
    simp only [scheduleTone,safe,↓reduceIte] at ok
    split at ok <;> try contradiction
    rename_i placed ordered
    have low {x : {x : CycleExpr // ∀ j ≤ span, release.eval j ≤ x.eval j}}
        (_h : (c.rows.timeline span).ordered (·.preservesSelector) x.val
          (later ctx.calibratedIssueCycle 1) (rows.map prepareRow) = some placed) :
        ∀ j ≤ span, release.eval j ≤ x.val.eval j := x.property
    obtain ⟨⟨t,cal,b⟩,packed,done⟩ := bind_ok ok
    cases done
    obtain ⟨added,keep,last⟩ := uploaded packed
    refine ⟨_,placed,low ordered,?_,added,?_⟩
    · exact (c.rows.timeline span).ordered_sound ordered
    · change b = {book with firstTone := b.firstTone} at keep
      change t = _ at last
      rw [keep,last]
  · simp only [scheduleTone,safe] at ok
    contradiction


theorem schedulePeripheral_preserves {c : Plan span fixed fits} {ctx k book leases out}
    {plan : PeripheralPlan} (simple : plan.servoWrites = []) (neutral : selectorNeutral plan.issue)
    (ok : schedulePeripheral span ctx k book plan .machine c leases = .ok out) :
    Calendar.Preserves c.rows out.2.1.rows := by
  obtain ⟨_,_,_,_,_,step⟩ := schedulePeripheral_direct simple ok
  generalize (if pdmIssue plan then knownLiteral plan book.pdmKnown else plan) = p at step
  rcases out with ⟨b,calendar,l⟩
  cases step with
  | direct _ prepare issue =>
    exact (Plan.prepare_preserves prepare).trans (Plan.refine_preserves (fun _ => neutral) issue)
  | split _ _ _ low high issue =>
    exact (Plan.prepare_preserves low).trans ((Plan.prepare_preserves high).trans
      (Plan.refine_preserves (fun _ => neutral) issue))


theorem Packing.Steps.preserves {p q : Packing span fixed fits}
    (steps : Packing.Steps p jobs q)
    (support : ∀ j ∈ jobs, (∃ caps lane tone varying selector,
        j.2 = .tone caps lane tone varying Work.tone selector) ∨
      ∃ k plan, j.2 = .peripheral k plan .machine ∧ plan.servoWrites = [] ∧ selectorNeutral plan.issue) :
    Calendar.Preserves p.calendar.rows q.calendar.rows := by
  induction jobs generalizing p with
  | nil => cases steps; exact .refl _
  | cons j rest ih =>
    have tail := fun z hz => support z (List.mem_cons_of_mem j hz)
    rcases j with ⟨ctx,op⟩
    rcases support (ctx,op) (by simp) with ⟨caps,lane,tone,varying,selector,h⟩ | ⟨k,plan,h,simple,neutral⟩
    · change op = _ at h
      subst op
      obtain ⟨lab,b,cal,_,ok,more⟩ := steps.tone
      obtain ⟨_,_,_,_,_,_,added,_⟩ := scheduleTone_result ok
      exact added.toPreserves.trans (ih more tail)
    · change op = _ at h
      subst op
      obtain ⟨b,cal,leases,ok,more⟩ := steps.issue
      exact (schedulePeripheral_preserves simple neutral ok).trans (ih more tail)

theorem RwgSites.support {caps varying sites fs jobs}
    (h : RwgSites caps varying sites fs jobs) :
    (∀ i ∈ fs, ∃ w, i.payload = .words [w] ∧ selectorNeutral w) ∧
    (∀ j ∈ jobs, (∃ caps lane tone varying selector,
        j.2 = .tone caps lane tone varying Work.tone selector) ∨
      ∃ k plan, j.2 = .peripheral k plan .machine ∧ plan.servoWrites = [] ∧ selectorNeutral plan.issue) := by
  induction h with
  | nil => simp
  | stage _ _ ih =>
    refine ⟨ih.1,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact .inl ⟨_,_,_,_,_,rfl⟩
    exact ih.2 j mem
  | issue _ _ _ simple passive _ ih =>
    constructor
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|mem
      · exact ⟨_,rfl,passive⟩
      exact ih.1 i mem
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact .inr ⟨_,_,rfl,simple,passive⟩
    exact ih.2 j mem

/-- Every use of an earlier selector crosses only selector-neutral issue
words in the final calendar. In particular no later single-lane upload
can insert a selector into any such interval. -/
def SelectorSafe (span : Nat) (c d : Calendar Work) :=
  Calendar.Tagged c ∧ Calendar.Preserves c d ∧
  ∀ {lo hi : CycleExpr}, (c.timeline span).Retained (·.preservesSelector) hi lo →
    ∀ {key : Nat} {row}, d[key]? = some row → lo.b ≤ key → key < hi.b → Calendar.neutral row

structure Allocation where
  start : CycleExpr
  width : Nat
  due : CycleExpr
  payload : Work

def CalendarEntry.allocation (row : CalendarEntry Work) : Allocation :=
  ⟨row.start,row.length,row.context.calibratedIssueCycle,row.payload⟩

def RigidIssue.allocation (i : RigidIssue Work) : Allocation :=
  ⟨i.start,i.width,i.context.calibratedIssueCycle,i.payload⟩

def Calendar.allocations (c : Calendar Work) :=
  c.toList.map fun kv => kv.2.allocation


variable {c d : Plan span fixed fits}

private theorem uniqueAlloc {xs : List Allocation}
    (h : (xs.map (·.start.b)).Nodup) : xs.Nodup :=
  (List.pairwise_map.mp h).imp fun ne eq => ne (by rw [eq])

theorem Plan.uniqueStarts (c : Plan span fixed fits) :
    (c.rows.allocations.map (·.start.b)).Nodup := by
  have keys : c.rows.allocations.map (·.start.b) = c.rows.toList.map Prod.fst := by
    rw [Calendar.allocations,List.map_map]
    apply List.map_congr_left
    rintro ⟨k,x⟩ hx
    exact c.valid.key (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hx)
  rw [keys]
  apply List.pairwise_map.mpr
  exact Std.TreeMap.distinct_keys_toList.imp (fun h e => h (by simp [e]))

private theorem findIssue {i : RigidIssue Work} (nd : (fixed.map (·.start.b)).Nodup)
    (m : i ∈ fixed) : fixed.find? (·.start.b == i.start.b) = some i := by
  induction fixed with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl|mem
    · simp
    have ne : a.start.b ≠ i.start.b := fun eq => no (List.mem_map.mpr ⟨i,mem,eq.symm⟩)
    simp [ne,ih nd mem]

theorem Plan.allocated (h : c.rows.records fixed) :
    c.rows.allocations.Perm (fixed.map RigidIssue.allocation) := by
  refine (List.perm_ext_iff_of_nodup (uniqueAlloc c.uniqueStarts)
    (uniqueAlloc (by rw [List.map_map]; exact c.unique))).mpr ?_
  intro a
  constructor
  · intro ha
    obtain ⟨⟨k,row⟩,mem,rfl⟩ := List.mem_map.mp ha
    have eq := h k
    rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem] at eq
    cases hx : fixed.find? (·.start.b == k) <;> rw [hx] at eq <;> try contradiction
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
    exact List.mem_map.mpr ⟨_,List.mem_of_find?_eq_some hx,by
      simp [RigidIssue.allocation,CalendarEntry.allocation,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]⟩
  · intro ha
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp ha
    have eq := h i.start.b
    rw [findIssue c.unique mem] at eq
    obtain ⟨x,hx,_⟩ := c.cover i mem
    rw [hx] at eq
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
    exact List.mem_map.mpr ⟨_,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hx,by
      simp [RigidIssue.allocation,CalendarEntry.allocation,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]⟩


theorem Plan.findAllocation {x : Allocation} :
    x ∈ c.rows.allocations ↔ ∃ row, c.rows[x.start.b]? = some row ∧ row.allocation = x := by
  constructor
  · intro m
    obtain ⟨⟨k,r⟩,mem,rfl⟩ := List.mem_map.mp m
    have lookup := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    exact ⟨r,by change c.rows[r.start.b]? = _; rw [show r.start.b = k from c.valid.key lookup]; exact lookup,rfl⟩
  · rintro ⟨row,h,e⟩
    exact List.mem_map.mpr ⟨_,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h,e⟩

def issued (ctx : Deadline) (w : Instr) : Allocation :=
  ⟨ctx.calibratedIssueCycle,1,ctx.calibratedIssueCycle,.words [w]⟩

/-- Refinement only consumes the reserved issue. In particular it
cannot overwrite an earlier preload or manufacture extra instructions. -/
theorem Plan.replaced {ctx reg tag} {p : PeripheralPlan} {rest : List Allocation}
    (h : c.refine ctx .machine p reg tag = .ok d)
    (before : c.rows.allocations.Perm (issued ctx p.issue :: rest)) :
    d.rows.allocations.Perm (issued ctx (p.withScratch reg).issue :: rest) := by
  have unique := (before.map (·.start.b)).nodup c.uniqueStarts
  obtain ⟨ne,tail⟩ := List.nodup_cons.mp unique
  have absent (x : Allocation) (key : x.start.b = ctx.calibratedIssueCycle.b) : x ∉ rest :=
    fun mem => ne (List.mem_map.mpr ⟨x,mem,key⟩)
  refine (List.perm_ext_iff_of_nodup (uniqueAlloc d.uniqueStarts)
    (uniqueAlloc (xs := issued ctx (p.withScratch reg).issue :: rest) unique)).mpr ?_
  obtain ⟨⟨x,w,_,st,len,stamp,ok,hx⟩,other⟩ := Calendar.refine_spec (refine_effect h)
  intro a
  by_cases key : a.start.b = ctx.calibratedIssueCycle.b
  · rw [findAllocation,key,hx,List.mem_cons,or_iff_left (absent _ key)]
    simp [CalendarEntry.allocation,issued,(Encoding.machine_issue ok).2,st,len,stamp,eq_comm]
  · have ne' (w : Instr) : a ≠ issued ctx w := fun e => key (by rw [e];rfl)
    rw [findAllocation,other _ key,← findAllocation,before.mem_iff,List.mem_cons,List.mem_cons,
      or_iff_right (ne' _),or_iff_right (ne' _)]


theorem Calendar.Added.allocations {a b : Calendar Work} {xs}
    (h : Calendar.Added a b xs) :
    b.allocations.Perm (xs.map CalendarEntry.allocation ++ a.allocations) := by
  simpa [Calendar.allocations,List.map_map,Function.comp_def] using h.exactRows.map CalendarEntry.allocation

def preload (ctx : Deadline) (t : CycleExpr) (words : List Instr) : Allocation :=
  ⟨t,words.length,ctx.calibratedIssueCycle,.words words⟩

inductive Placement (span : Nat) (ctx : Deadline) (fence nominal : CycleExpr) (plan p : PeripheralPlan)
    (leases : MaskLeases) : List Allocation → MaskLeases → Prop where
  | direct (plain : p.splitMask = none) :
      Placement span ctx fence nominal plan p leases
        ((if p.prepare.isEmpty then [] else [preload ctx nominal p.prepare]) ++
          [issued ctx (plan.withScratch 6).issue]) leases
  | split (mask : p.splitMask = some (m,v,a)) (reg : r ∈ CallABI.maskPairs)
      (slots : MaskSlots span fence (leases[r.toNat]?.getD (.fixed 0)) ctx.calibratedIssueCycle (immWidth m) v.width) :
      Placement span ctx fence nominal plan p leases
        (preload ctx slots.first (loadImm r m) ::
          ((if v.width == 0 then [] else [preload ctx slots.last (v.tailWords r)]) ++
          [issued ctx (plan.withScratch r).issue]))
        (leases.insert r.toNat (later ctx.calibratedIssueCycle 1))

theorem SetupIssue.placed {ctx leases fence nominal plan p after} {rest : List Allocation}
    (h : SetupIssue ctx c leases fence nominal plan p d after)
    (before : c.rows.allocations.Perm (issued ctx plan.issue :: rest)) :
    ∃ rows, Placement span ctx fence nominal plan p leases rows after ∧
      d.rows.allocations.Perm (rows ++ rest) := by
  cases h with
  | @direct mid _ plain setup issue =>
    refine ⟨_,.direct plain,?_⟩
    by_cases none : p.prepare.isEmpty
    · have z : p.prepare.length = 0 := by simpa using none
      simp only [none,↓reduceIte,List.nil_append,List.cons_append,List.nil_append]
      rw [z] at setup
      have eq : c = mid := by cases setup; rfl
      subst mid
      exact Plan.replaced issue before
    · have pos : p.prepare.length ≠ 0 := by simpa using none
      have first := (Plan.prepared pos setup).allocations.trans (before.cons _)
      have out := Plan.replaced issue (first.trans (.swap _ _ _))
      simp only [none]
      exact out.trans (.swap _ _ _)
  | split mask pool slots low high issue =>
    refine ⟨_,.split mask pool slots,?_⟩
    have a := (Plan.prepared (immWidth_pos _) low).allocations.trans (before.cons _)
    have width (r : Reg) (u : MaskUse) : (u.tailWords r).length = u.width := by
      cases u <;> simp [MaskUse.tailWords,MaskUse.width]
    simp only [preload,loadImm_length,width]
    split
    · rename_i eq
      simp only [Plan.prepare,eq,↓reduceIte] at high
      cases high
      exact (Plan.replaced issue (a.trans (.swap _ _ _))).trans (.swap _ _ _)
    rename_i ne
    have b := (Plan.prepared (mt beq_iff_eq.mpr ne) high).allocations.trans (a.cons _)
    have out := Plan.replaced issue (b.trans ((List.Perm.swap _ _ _).cons _ |>.trans (.swap _ _ _)))
    exact out.trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _ |>.trans (.swap _ _ _)))


open Scheduling.Placement.Timeline (Positioned)
open Scheduling.Placement (frontier)

/-- Coordinates in this relation come from the successful upload and
mask allocators. No search or replay is needed to use them. -/
def Upload (span : Nat) (final : Calendar Work) (caps : RwgCaps) (lane : Fin 128)
    (tone : ToneSpec) (varying : List CsrAddr) (due : CycleExpr)
    (book next : Booking) (xs : List Allocation) : Prop :=
  let invalidate := fun bank : StagingBank => if varying.isEmpty then bank else bank.forget lane varying
  let rows := tone.dirtyRows lane caps ((invalidate book.staging).known lane)
  let port : Fin 4 := ⟨lane.val/32, by omega⟩
  let release := frontier span book.callFence (frontier span book.toneReady[port]
    (book.laneRelease[lane.val]?.getD (.fixed 0)))
  lane.val % 32 < caps.tonesPerPort ∧ tone.fitsCaps caps ∧
  ∃ (c : Calendar Work) (ctx : Deadline) (lo : CycleExpr) (ps : List (Positioned (rows.map prepareRow))),
    SelectorSafe span c final ∧ ctx.calibratedIssueCycle = due ∧
    (∀ j ≤ span, release.eval j ≤ lo.eval j) ∧
    (c.timeline span).Chain (·.preservesSelector) (later due 1) lo false (rows.map prepareRow) ps ∧
    xs = (ps.flatMap (uploadRows ctx (.words [selectBank fteAddr lane.val]))).map CalendarEntry.allocation ∧
    next = {book with
      firstTone := next.firstTone
      staging := invalidate (book.staging.record lane caps tone)
      laneRelease := book.laneRelease.insert lane.val (ps.foldl (fun _ p => later p.start p.width) release)}

def Peripheral (span : Nat) (k : BoardKind) (due : CycleExpr) (plan : PeripheralPlan)
    (book next : Booking) (leases after : MaskLeases) (xs : List Allocation) : Prop :=
  let isPdm := pdmIssue plan
  let p := if isPdm then knownLiteral plan book.pdmKnown else plan
  ∃ (ctx : Deadline) (t : CycleExpr) (b : Booking), ctx.calibratedIssueCycle = due ∧ earlier due p.prepare.length = some t ∧
    Charged book b k t p ∧ next = {b with pdmKnown := b.pdmKnown || isPdm} ∧
    Placement span ctx b.callFence t plan p leases xs after

inductive Allocated (span : Nat) (final : Calendar Work) (caps : RwgCaps)
    (varying : CycleExpr → Fin 128 → List CsrAddr) :
    Booking → MaskLeases → List (CycleExpr × Site (.rwg caps)) → List Allocation → Booking → Prop where
  | done : Allocated span final caps varying b leases [] [] b
  | stage (upload : Upload span final caps lane tone (varying due lane) due b mid xs)
      (tail : Allocated span final caps varying mid leases sites ys last) :
      Allocated span final caps varying b leases
        ((due,⟨desired,ch,.peripheral (.rwgStage lane tone)⟩)::sites) (xs ++ ys) last
  | issue (rf : RFWrite op) (lower : RwgOp.lower caps op 19 = some p)
      (placed : Peripheral span (.rwg caps) due p b mid leases after xs)
      (tail : Allocated span final caps varying mid after sites ys last) :
      Allocated span final caps varying b leases ((due,⟨desired,ch,.peripheral op⟩)::sites) (xs ++ ys) last


theorem permPrepend {α : Type} {as bs xs ys zs : List α}
    (perm : as.Perm (xs ++ bs)) (prior : bs.Perm (ys ++ zs)) :
    as.Perm (ys ++ (xs ++ zs)) := by
  apply perm.trans
  apply (prior.append_left _).trans
  rw [← List.append_assoc,← List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem permFinish {α : Type} {as xs ys zs : List α}
    (perm : as.Perm (ys ++ (xs ++ zs))) :
    as.Perm ((xs ++ ys) ++ zs) := by
  rw [← List.append_assoc] at perm
  exact perm.trans (List.perm_append_comm.append_right _)

theorem RwgSites.allocated {caps varying sites fs jobs} {p q : Packing span fixed fits}
    {rest : List Allocation} (h : RwgSites caps varying sites fs jobs)
    (steps : Packing.Steps p jobs q) (tags : Calendar.Tagged p.calendar.rows)
    (before : p.calendar.rows.allocations.Perm (fs.map RigidIssue.allocation ++ rest)) :
    ∃ xs, Allocated span q.calendar.rows caps varying p.book p.leases sites xs q.book ∧
      q.calendar.rows.allocations.Perm (xs ++ rest) := by
  induction h generalizing p rest with
  | nil => cases steps; exact ⟨[],.done,before⟩
  | @stage due desired ch idx tone sites fs jobs ctx stamp tail ih =>
    obtain ⟨lab,b,cal,eq,ok,more⟩ := steps.tone
    obtain ⟨enabled,allowed,lo,ps,front,ordered,added,next⟩ := scheduleTone_result ok
    have before' := permPrepend added.allocations before
    obtain ⟨ys,done,out⟩ := ih more (added.tags tags) before'
    have keep := added.toPreserves.trans (more.preserves tail.support.2)
    have safe : SelectorSafe span p.calendar.rows q.calendar.rows :=
      ⟨tags,keep,fun live => keep.between tags q.calendar.valid live⟩
    rw [eq,stamp] at ordered
    exact ⟨_,.stage ⟨enabled,allowed,_,lab,lo,ps,safe,eq.trans stamp,front,ordered,rfl,next⟩ done,
      permFinish out⟩
  | @issue due desired ch op sites fs jobs ctx plan stamp rf lower simple neutral tail ih =>
    obtain ⟨b,cal,after,ok,more⟩ := steps.issue
    obtain ⟨t,paid,time,cost,next,setup⟩ := schedulePeripheral_direct simple ok
    have first : p.calendar.rows.allocations.Perm
        (issued ctx plan.issue :: (fs.map RigidIssue.allocation ++ rest)) := by
      rw [← stamp] at before
      exact before
    obtain ⟨xs,placed,perm⟩ := setup.placed first
    have before' := permPrepend perm (List.Perm.refl (fs.map RigidIssue.allocation ++ rest))
    have active : Calendar.Tagged cal.rows := (schedulePeripheral_preserves simple neutral ok).tags tags
    obtain ⟨ys,done,out⟩ := ih more active before'
    rw [stamp] at time
    exact ⟨_,.issue rf lower ⟨ctx,t,paid,stamp,time,cost,next,placed⟩ done,permFinish out⟩


theorem packBoard_allocated {caps sites rows boundary} (supported : RwgOnly caps sites)
    (ok : packBoard lookup span board sites servo varying #[] = .ok (rows,boundary)) :
    ∃ (xs : List Allocation) (last : Booking),
      Allocated span rows caps varying {servo} {} sites xs last ∧
      rows.allocations.Perm xs ∧ last.toIslandBoundary = boundary := by
  obtain ⟨fs,jobs,fits,start,last,h,run,rfl,exit⟩ := packBoard_rwg supported ok
  have tags : Calendar.Tagged start.plan.rows := start.records.tagged (by simpa using h.support.1)
  have init : start.plan.rows.allocations.Perm (fs.map RigidIssue.allocation ++ []) := by
    rw [List.append_nil]
    apply (Plan.allocated start.records).trans
    rw [List.map_reverse]
    exact List.reverse_perm _
  obtain ⟨xs,assigned,perm⟩ := h.allocated run tags init
  exact ⟨xs,last.book,assigned,by simpa using perm,exit⟩
end RTMQ.Lowering.IslandScheduler
