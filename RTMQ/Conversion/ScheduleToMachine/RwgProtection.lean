import RTMQ.Conversion.ScheduleToMachine.RwgCalendar
namespace RTMQ.Lowering.IslandScheduler
open RTMQ.Spec RTMQ.IR

private theorem collected {α β : Type} (P : β → Prop) (F : α → Prop)
    {xs : List α} {init out : β} {f : α → β → Id (ForInStep β)}
    (ok : forIn xs init f = out)
    (step : ∀ a z, ∃ y, f a z = .yield y ∧ (P y ↔ F a ∨ P z)) :
    P out ↔ (∃ x ∈ xs, F x) ∨ P init := by
  induction xs generalizing init with
  | nil => cases ok; simp; rfl
  | cons a xs ih =>
    obtain ⟨y,eq,h⟩ := step a init
    rw [List.forIn_cons,eq] at ok
    change forIn xs y f = out at ok
    rw [ih ok,h]
    simp only [List.mem_cons]
    grind

/-- Only update ports acquire a tone-bank fence. The other CSR and counter
accesses in the same plan cannot grant or revoke this release. -/
theorem protects_release (p : PeripheralPlan) (k : BoardKind)
    (i : Fin 4) (t : Nat) :
    (⟨.tonePort i,t⟩ : AccessTime) ∈ (p.timing k).releases ↔
      p.updatePorts.getLsbD i.val ∧ t = p.prepare.length+parUpdCycles := by
  simp only [PeripheralPlan.timing,bind]
  generalize hw : forIn (m := Id) p.words.zipIdx _ _ = words
  generalize hp : forIn (m := Id) (List.finRange 4) _ _ = ports
  let seen := fun q : List AccessTime => (⟨.tonePort i,t⟩ : AccessTime) ∈ q
  let test := fun q : List AccessTime × List AccessTime => seen q.2
  have early := collected test (fun _ => False) hw (by
    rintro ⟨a,n⟩ z
    cases a <;> dsimp only <;> repeat' first | (refine ⟨_,rfl,?_⟩; simp [test,seen]) | split)
  have mark := collected test (fun j => j = i ∧ p.updatePorts.getLsbD i.val ∧
      t = p.prepare.length+parUpdCycles) hp (by
    intro j z
    repeat' split
    all_goals refine ⟨_,rfl,?_⟩
    all_goals simp [test,seen] <;> grind)
  simp [test,seen] at early mark
  simp only [early,or_false] at mark
  generalize hc : forIn (m := Id) (List.finRange 32) _ _ = counts
  have counters := collected seen (fun _ => False) hc (by
    intro j z
    split <;> refine ⟨_,rfl,?_⟩ <;> simp [seen])
  simp [seen,mark] at counters
  split
  · exact counters
  · exact mark

theorem Charged.released {entry out k start p due}
    (charged : Charged entry out k start p)
    (nominal : earlier due p.prepare.length = some start)
    (i : Fin 4) :
    out.toneReady[i] = if p.updatePorts.getLsbD i.val then later due parUpdCycles
      else entry.toneReady[i] := by
  rw [charged.tones]
  have next : later start (p.prepare.length + parUpdCycles) = later due parUpdCycles := by
    simp [earlier,guard,Option.bind_eq_some_iff] at nominal
    obtain ⟨bound,rfl⟩ := nominal
    simp [later, Nat.sub_add_cancel, ← Nat.add_assoc, bound]
  have rule := protects_release p k i
  generalize (p.timing k).releases = xs at rule ⊢
  let target := if p.updatePorts.getLsbD i.val then later due parUpdCycles else entry.toneReady[i]
  conv => rhs; change target
  generalize hr : entry = init
  have set (n) (mem : (⟨.tonePort i,n⟩ : AccessTime) ∈ xs) : later start n = target := by
    obtain ⟨yes,rfl⟩ := (rule n).mp mem
    simpa only [target,yes,↓reduceIte] using next
  have pending : init.toneReady[i] = target ∨
      (⟨.tonePort i,p.prepare.length + parUpdCycles⟩ : AccessTime) ∈ xs := by
    by_cases h : p.updatePorts.getLsbD i.val
    · exact .inr ((rule _).mpr ⟨h,rfl⟩)
    · exact .inl (by rw [show target = entry.toneReady[i] from ite_eq_right h,hr])
  clear rule hr
  induction xs generalizing init with
  | nil => exact pending.resolve_right (by simp)
  | cons e xs ih =>
    rw [List.foldl_cons]
    apply ih _ (fun n h => set n (.tail _ h))
    by_cases eq : e.resource = .tonePort i
    · left
      cases e with | mk res n =>
        change res = _ at eq
        subst res
        change (init.toneReady.set i (later start n))[i] = _
        simpa using set n (.head _)
    rcases pending with h | m
    · left
      rw [← h]
      generalize he : e.resource = res at eq ⊢
      cases res <;> try rfl
      rename_i j
      change (init.toneReady.set j (later start e.cycle))[i] = _
      have ne : j.val ≠ i.val := fun e => eq (congrArg PeripheralResource.tonePort (Fin.ext e))
      simp [ne]
    right
    rcases List.mem_cons.mp m with m|m
    · exact False.elim (eq (congrArg AccessTime.resource m.symm))
    exact m


theorem Peripheral.updated {span k due plan book next leases after rows}
    (h : Peripheral span k due plan book next leases after rows)
    (i : Fin 4) :
    next.toneReady[i] = if plan.updatePorts.getLsbD i.val then later due parUpdCycles
      else book.toneReady[i] := by
  obtain ⟨ctx,start,b,_,nominal,charge,rfl,_⟩ := h
  have mask : (if pdmIssue plan then knownLiteral plan book.pdmKnown else plan).updatePorts =
      plan.updatePorts := by
    split
    · unfold knownLiteral
      split
      · split <;> rfl
      rfl
    · rfl
  have eq := charge.released nominal i
  rw [mask] at eq
  exact eq

theorem Upload.released {span cal caps idx tone varying due book next rows}
    (h : Upload span cal caps idx tone varying due book next rows) :
    next.toneReady = book.toneReady := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,eq⟩ := h
  rw [eq]


open Scheduling.Placement.Timeline (Prepared Positioned)
open Scheduling.Placement (frontier_sound)

private theorem chainLower {c : Calendar Work} {span : Nat} {ctx : Deadline} {selector : Work}
    {ops more : List (Prepared ToneRow)} {lo hi prev} {ps : List (Positioned ops)}
    (chain : (c.timeline span).Chain (·.preservesSelector) hi lo prev more ps) :
    ∀ x ∈ ps.flatMap (uploadRows ctx selector), lo.b ≤ x.start.b := by
  induction chain with
  | nil => simp
  | @cons lo prior op _ p _ data width slot setup tail ih =>
    have bound : lo.b ≤ p.start.b := by
      simpa [Scheduling.CycleExpr.eval] using (slot 0 (Nat.zero_le _)).1
    intro x hx
    rw [List.flatMap_cons] at hx
    rcases List.mem_append.mp hx with here|later
    · cases setup with
      | inline none _ | retained none _ _ =>
        simp [uploadRows,none] at here
        subst x
        exact bound
      | separate atTick room _ =>
        simp [uploadRows,atTick] at here
        rcases here with rfl|rfl
        · simpa [Scheduling.CycleExpr.eval] using room 0 (Nat.zero_le _)
        exact bound
    have t := ih x later
    simp only [IslandScheduler.later] at t
    omega

theorem Upload.after_release {span cal caps idx tone varying due book next rows}
    (h : Upload span cal caps idx tone varying due book next rows)
    (a : Allocation) (ha : a ∈ rows) :
    (book.toneReady[(⟨idx.val/32,by omega⟩ : Fin 4)]).b ≤ a.start.b := by
  obtain ⟨_,_,_,_,_,_,_,_,bound,chain,rfl,_⟩ := h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have rest := chainLower chain x hx
  have t := bound 0 (Nat.zero_le _)
  have front : ∀ l a b : CycleExpr, a.b ≤ (Scheduling.Placement.frontier span l
      (Scheduling.Placement.frontier span a b)).b := by
    intro l a b
    have one := frontier_sound a b (Nat.zero_le span)
    have two := frontier_sound l (Scheduling.Placement.frontier span a b) (Nat.zero_le span)
    simp [Scheduling.CycleExpr.eval] at one two
    exact Nat.le_trans (Nat.max_le.mp one).1 (Nat.max_le.mp two).2
  simp only [Scheduling.CycleExpr.eval,Nat.mul_zero,Nat.zero_add] at t
  exact Nat.le_trans (front _ _ _) (Nat.le_trans t rest)


private theorem uploadLane {span cal caps idx tone varying due book next rows}
    (h : Upload span cal caps idx tone varying due book next rows)
    {a : Allocation} (ha : a ∈ rows) {t} (data : a.payload = .tone [t]) :
    t.lane = idx := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨step,_,here⟩ := List.mem_flatMap.mp hx
  have lane := (placedRow_exact step).2.1
  unfold uploadRows at here
  split at here
  · cases List.mem_singleton.mp here; cases data; exact lane
  rcases List.mem_cons.mp here with rfl|m
  · contradiction
  cases List.mem_singleton.mp m
  cases data
  exact lane

theorem Peripheral.words {span k due plan book next leases after rows}
    (h : Peripheral span k due plan book next leases after rows)
    {a : Allocation} (ha : a ∈ rows) :
    ∃ xs, a.payload = .words xs := by
  obtain ⟨_,_,_,_,_,_,_,placed⟩ := h
  cases placed with
  | direct =>
    simp at ha
    rcases ha with ⟨_,rfl⟩|rfl <;> exact ⟨_,rfl⟩
  | split =>
    simp at ha
    rcases ha with rfl|⟨_,rfl⟩|rfl <;> exact ⟨_,rfl⟩

/-- An upload for a later site cannot overwrite a port before the previous
strobe samples it. This covers all earlier packets, including setup-only ones. -/
theorem Allocated.protected {span cal caps varying book leases sites rows last}
    (h : Allocated span cal caps varying book leases sites rows last)
    (port : Fin 4) (prev : Nat) (fence : prev + parUpdCycles ≤ book.toneReady[port].b)
    (order : ∀ s ∈ sites, prev ≤ s.1.b)
    {a : Allocation} (ha : a ∈ rows) {t} (data : a.payload = .tone [t])
    (same : t.lane.val/32 = port.val) :
    prev + parUpdCycles ≤ a.start.b := by
  induction h with
  | done => contradiction
  | stage upload _ ih =>
    rcases List.mem_append.mp ha with one|later
    · have bound := upload.after_release a one
      have lane := uploadLane upload one data
      rw [lane] at same
      rcases port with ⟨p,h⟩
      simp only at same
      subst p
      exact Nat.le_trans fence bound
    exact ih (by rw [upload.released]; exact fence) (fun z hz => order _ (.tail _ hz)) later
  | issue _ _ prep _ ih =>
    rcases List.mem_append.mp ha with one|later
    · obtain ⟨_,eq⟩ := prep.words one
      rw [eq] at data; contradiction
    apply ih _ (fun z hz => order _ (.tail _ hz)) later
    rw [prep.updated]
    split
    · exact Nat.add_le_add_right (order _ (.head _)) _
    exact fence

end RTMQ.Lowering.IslandScheduler
