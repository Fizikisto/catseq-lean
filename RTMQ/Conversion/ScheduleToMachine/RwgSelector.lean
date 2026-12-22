import RTMQ.Conversion.ScheduleToMachine.RwgLease

namespace RTMQ.Lowering.IslandScheduler
open RTMQ.Spec RTMQ.IR Scheduling.Placement.Timeline

def Allocation.selects (a : Allocation) (lane : Fin 128) :=
  a.payload = .words [selectBank fteAddr lane.val] ∨
    ∃ t, a.payload = .tone [t] ∧ t.lane = lane

def Allocation.passive (a : Allocation) :=
  ∃ i, a.payload = .words [i] ∧ selectorNeutral i

private def Selected (xs : List Allocation) (a : Allocation) (lane : Fin 128) :=
  ∃ z ∈ xs, z.selects lane ∧ z.start.b < a.start.b ∧
    ∀ y ∈ xs, z.start.b + z.width ≤ y.start.b → y.start.b < a.start.b → y.passive

variable {span : Nat} {c cal : Calendar Work} {lo hi : CycleExpr}

private theorem endpoints
    (through : (c.timeline span).Retained (·.preservesSelector) hi lo) :
    lo.b ≤ hi.b := by
  induction through with
  | done => exact Nat.le_refl _
  | @step x row _ eq _ _ ih =>
    change row.start = x at eq
    change row.start.b + row.length ≤ hi.b at ih
    rw [← eq]; omega

private theorem SelectorSafe.interval
    (safe : SelectorSafe span c cal) (valid : (cal.timeline span).Valid)
    (through : (c.timeline span).Retained (·.preservesSelector) hi lo) :
    ∀ y ∈ cal.allocations, lo.b ≤ y.start.b → y.start.b < hi.b → y.passive := by
  intro y hy
  obtain ⟨⟨k,r⟩,mem,rfl⟩ := List.mem_map.mp hy
  have lookup := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem

  intro low high
  have hk : r.start.b = k := valid.key lookup
  have keep := safe.2.2 through lookup (hk ▸ (show lo.b ≤ r.start.b from low)) (hk ▸ (show r.start.b < hi.b from high))
  unfold Calendar.neutral at keep
  split at keep <;> try contradiction
  rename_i i pay
  exact ⟨i,pay,keep⟩

variable {caps : RwgCaps} {idx : Fin 128} {tone : ToneSpec} {known : KnownRows}

private def inputs (ctx : Deadline) (ps : List (Positioned ((tone.dirtyRows idx caps known).map prepareRow))) :=
  (ps.flatMap (uploadRows ctx (.words [selectBank fteAddr idx.val]))).map CalendarEntry.allocation

private def tracked (xs : List Allocation) (idx : Fin 128) (lo : CycleExpr) :=
  ∃ a ∈ xs, a.selects idx ∧ a.start.b < lo.b ∧ a.start.b + a.width = lo.b

private theorem typed {op : Prepared ToneRow}
    (mem : op ∈ (tone.dirtyRows idx caps known).map prepareRow) :
    op.selfContained = op.data.narrowLiteral := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
  rfl

private theorem chain_select {ctx : Deadline} {prev more}
    {ps : List (Positioned ((tone.dirtyRows idx caps known).map prepareRow))}
    (safe : SelectorSafe span c cal) (valid : (cal.timeline span).Valid)
    (chain : (c.timeline span).Chain (·.preservesSelector) hi lo prev more ps)
    (well : ∀ op ∈ more, op.selfContained = op.data.narrowLiteral)
    (source : inputs ctx ps ⊆ cal.allocations)
    (incoming : prev → tracked cal.allocations idx lo) :
    ∀ a ∈ inputs ctx ps, ∀ t, a.payload = .tone [t] → t.select = false →
      Selected cal.allocations a t.lane := by
  induction chain with
  | nil => simp [inputs]
  | @cons lo prev op more p ps data width slot setup tail ih =>
    let head : Allocation := ⟨p.start,p.width,ctx.calibratedIssueCycle,.tone [placedRow p]⟩
    have eq : inputs ctx (p::ps) =
        (uploadRows ctx (.words [selectBank fteAddr idx.val]) p).map CalendarEntry.allocation ++
          inputs ctx ps := by simp [inputs]
    rw [eq] at source ⊢
    have root : (uploadRows ctx (.words [selectBank fteAddr idx.val]) p).map
        CalendarEntry.allocation ⊆ cal.allocations ∧ inputs ctx ps ⊆ cal.allocations :=
      ⟨fun _ h => source (List.mem_append_left _ h),fun _ h => source (List.mem_append_right _ h)⟩
    have member : head ∈ cal.allocations := by
      apply root.1
      unfold uploadRows
      split <;> simp [CalendarEntry.allocation,head]
    have lane := (placedRow_exact p).2.1
    have prior : tracked cal.allocations idx (later p.start p.width) := by
      refine ⟨head,member,.inr ⟨placedRow p,rfl,lane⟩,?_,rfl⟩
      change p.start.b < p.start.b + p.width
      rw [← (placedRow_exact p).2.2]
      simp only [ToneRow.words]
      split <;> try split
      all_goals simp [writeWord]
    intro a ha t pay omitted
    rcases List.mem_append.mp ha with here|later
    · have same : a = head := by
        unfold uploadRows at here
        split at here <;> simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at here
        · exact here
        rcases here with rfl|h
        · contradiction
        exact h
      subst a
      obtain rfl : placedRow p = t := List.cons.inj (Work.tone.inj pay) |>.1
      rw [lane]
      cases setup with
      | inline _ embedded =>
        have self := well op (.head _)
        simp only [placedRow,Bool.or_eq_false_iff] at omitted
        rw [self,← data] at embedded
        simp [omitted] at embedded
      | retained _ prev through =>
        obtain ⟨a,m,sel,small,tick⟩ := incoming prev
        refine ⟨a,m,sel,Nat.lt_of_lt_of_le small (endpoints through),?_⟩
        rw [tick]
        exact safe.interval valid through
      | @separate x atTick _ through =>
        refine ⟨⟨x,1,ctx.calibratedIssueCycle,.words [selectBank fteAddr idx.val]⟩,?_,.inl rfl,?_,
          safe.interval valid through⟩
        · apply root.1
          simp [uploadRows,atTick,CalendarEntry.allocation]
        exact endpoints through
    exact ih (fun y hy => well y (.tail _ hy)) root.2 (fun _ => prior) _ later _ pay omitted

/-- An omitted selector has a concrete earlier writer. Any allocation
inserted after that writer and before the read leaves the cursor alone. -/
theorem Allocated.selector {varying b l sites rows last}
    (h : Allocated span cal caps varying b l sites rows last)
    (valid : (cal.timeline span).Valid) (source : rows ⊆ cal.allocations)
    {a : Allocation} (mem : a ∈ rows) {t}
    (payload : a.payload = .tone [t]) (omitted : t.select = false) :
    ∃ z ∈ cal.allocations, z.selects t.lane ∧ z.start.b < a.start.b ∧
      ∀ y ∈ cal.allocations, z.start.b + z.width ≤ y.start.b → y.start.b < a.start.b → y.passive := by
  induction h with
  | done => contradiction
  | stage upload _ ih =>
    rcases List.mem_append.mp mem with first|later
    · obtain ⟨_,_,_,ctx,_,_,safe,_,_,chain,rfl,_⟩ := upload
      exact chain_select (ctx := ctx) safe valid chain (fun _ h => typed h)
        (fun _ h => source (List.mem_append_left _ h)) (by simp) a first _ payload omitted
    exact ih (fun _ h => source (List.mem_append_right _ h)) later
  | issue _ _ prep _ ih =>
    rcases List.mem_append.mp mem with first|later
    · obtain ⟨_,pay⟩ := prep.words first
      rw [pay] at payload
      contradiction
    exact ih (fun _ h => source (List.mem_append_right _ h)) later

end RTMQ.Lowering.IslandScheduler
