import RTMQ.Conversion.ScheduleToMachine.RwgOrder
import RTMQ.Conversion.BoardToSchedule.RwgCommit

namespace RTMQ.Lowering.IslandScheduler
open RTMQ.Spec RTMQ.IR

def Allocation.writes (a : Allocation) (j : Reg) :=
  ∃ v, a.payload = .words (loadImm j v)

def Allocation.readyAt (a : Allocation) :=
  a.start.b + (match a.payload with | .words xs => xs.length | _ => 0) + 1

private def low (j : Reg) := j.toNat / 2 * 2
private def available (l : MaskLeases) (j : Reg) :=
  (l[low j]?.getD (.fixed 0)).b

private def Respects (l : MaskLeases) (xs : List Allocation) :=
  (∀ a ∈ xs, ∀ j, a.writes j → available l j ≤ a.start.b ∧ a.readyAt ≤ a.due.b) ∧
  xs.Pairwise (fun a b => ∀ j, a.writes j → b.writes j → a.due.b < b.start.b)

private def LeaseStep (l m : MaskLeases) (xs : List Allocation) :=
  Respects l xs ∧ (∀ j, available l j ≤ available m j) ∧
    (∀ a ∈ xs, ∀ j, a.writes j → a.due.b < available m j)

private theorem unchanged (l : MaskLeases) {xs : List Allocation}
    (silent : ∀ a ∈ xs, ∀ j, ¬a.writes j) : LeaseStep l l xs := by
  refine ⟨⟨fun a h j w => False.elim (silent a h j w),?_⟩,fun j => Nat.le_refl _,
    fun a h j w => False.elim (silent a h j w)⟩
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    exact .cons (fun _ _ j w => False.elim (silent a (.head _) j w))
      (ih (fun x h => silent x (.tail _ h)))

private theorem LeaseStep.then_respects {l m xs ys}
    (h : LeaseStep l m xs) (later : Respects m ys) : Respects l (xs ++ ys) := by
  refine ⟨?_,List.pairwise_append.mpr ⟨h.1.2,later.2,?_⟩⟩
  · intro a ha j w
    rcases List.mem_append.mp ha with inside|more
    · exact h.1.1 a inside j w
    obtain ⟨lo,hi⟩ := later.1 a more j w
    exact ⟨Nat.le_trans (h.2.1 j) lo,hi⟩
  intro a ha b hb j x y
  exact Nat.lt_of_lt_of_le (h.2.2 a ha j x) (later.1 b hb j y).1

private theorem splitLease {span fence due r l} (ctx : Deadline)
    (stamp : ctx.calibratedIssueCycle = due)
    (pool : r ∈ CallABI.maskPairs)
    {m : Word} {v : MaskUse}
    (slots : MaskSlots span fence ((l : MaskLeases)[r.toNat]?.getD (.fixed 0)) due (immWidth m) v.width)
    (i : Instr) (neutral : selectorNeutral i) :
    LeaseStep l (l.insert r.toNat (later due 1))
      (preload ctx slots.first (loadImm r m) ::
        ((if v.width == 0 then [] else [preload ctx slots.last (v.tailWords r)]) ++ [issued ctx i])) := by
  have tick := slots.ready 0 (Nat.zero_le _)
  simp [Scheduling.CycleExpr.eval] at tick
  have eq : low r = r.toNat ∧ low (r+1) = r.toNat ∧ r ≠ r+1 := by
    simp at pool
    rcases pool with rfl|rfl|rfl|rfl <;> decide
  have load (j k : Reg) (w : Word) (t) : (preload ctx t (loadImm k w)).writes j → k = j := by
    rintro ⟨v,h⟩
    exact (loadImm_inj (Work.words.inj h)).1
  have nil (j : Reg) : ¬(issued ctx i).writes j := by
    rintro ⟨v,h⟩
    have instr := Work.words.inj h
    unfold loadImm at instr
    split at instr
    · cases instr; contradiction
    simp [loadWord] at instr
  have tail (a : Allocation) (ha : a ∈ (if v.width == 0 then [] else [preload ctx slots.last (v.tailWords r)]))
      (j : Reg) (w : a.writes j) : r+1 = j ∧ a.start = slots.last ∧ a.due = due ∧
        a.readyAt = slots.last.b + v.width + 1 := by
    cases v <;> simp [MaskUse.width,immWidth_pos] at ha
    rename_i value
    subst a
    exact ⟨load _ _ value _ w,rfl,stamp,by simp [Allocation.readyAt,preload,MaskUse.tailWords,MaskUse.width]⟩
  have old : ∀ j, available l j ≤ available (l.insert r.toNat (later due 1)) j := by
    intro j
    simp only [available,Std.TreeMap.getElem?_insert]
    split
    · rename_i h
      simp at h
      simp [← h,later]
      omega
    exact Nat.le_refl _
  refine ⟨⟨?_,?_⟩,old,?_⟩
  · intro a ha j write
    rcases List.mem_cons.mp ha with rfl|ha
    · obtain rfl := load _ _ _ _ write
      simp [Allocation.readyAt,preload,stamp,available,eq.1]; omega
    rcases List.mem_append.mp ha with second|last
    · obtain ⟨rfl,t,d,w⟩ := tail a second j write
      simp only [available,eq.2.1,t,d,w]; omega
    obtain rfl := List.mem_singleton.mp last
    exact False.elim (nil j write)
  · refine .cons ?_ ?_
    · intro a ha j w y
      obtain rfl := load _ _ _ _ w
      rcases List.mem_append.mp ha with second|last
      · exact False.elim (eq.2.2 (tail a second _ y).1.symm)
      obtain rfl := List.mem_singleton.mp last
      exact False.elim (nil _ y)
    split
    · simp
    refine .cons ?_ (by simp)
    intro a ha j _ y
    obtain rfl := List.mem_singleton.mp ha
    exact False.elim (nil j y)
  · intro a ha j write
    rcases List.mem_cons.mp ha with rfl|ha
    · obtain rfl := load _ _ _ _ write
      simp [preload,stamp,available,eq.1,later]
    rcases List.mem_append.mp ha with second|last
    · obtain ⟨rfl,_,d,_⟩ := tail a second j write
      simp only [d,available,eq.2.1]; simp [later]
    obtain rfl := List.mem_singleton.mp last
    exact False.elim (nil j write)

private theorem directShape {k : RwgCaps} {op p}
    (rf : RFWrite op) (lower : RwgOp.lower k op 19 = some p) (known : Bool) :
    let t := if pdmIssue p then knownLiteral p known else p
    (∀ r, selectorNeutral (p.withScratch r).issue) ∧
      (t.splitMask = none → ∀ j v, t.prepare ≠ loadImm j v) := by
  cases rf with
  | pdm =>
    cases lower
    intro t
    refine ⟨fun _ => rfl,?_⟩
    intro _ j v
    unfold t
    unfold loadImm
    repeat' first | split | unfold knownLiteral | intro h; cases h
  | strobe =>
    obtain ⟨_,_,_,a,b,amk⟩ := commit_issue lower
    have no : pdmIssue p = false := by simp [pdmIssue,amk]
    simp only [no,Bool.false_eq_true,↓reduceIte]
    rcases commit_words lower with ⟨_,_,_,prep,_⟩|⟨w,u,eq,_⟩
    · have plain : p.splitMask = none := by cases h : p.scratch <;> simp [PeripheralPlan.splitMask,h,prep]
      refine ⟨?_,?_⟩
      · simp [PeripheralPlan.withScratch,plain,amk,selectorNeutral]
      · intro _ j v; simp [prep,loadImm];split <;> simp [loadWord]
    · simp [PeripheralPlan.withScratch,eq,PeripheralPlan.stageMask]
      cases u <;> exact fun _ => rfl

private theorem Peripheral.leased {k span op p due book next l m xs}
    (h : Peripheral span (.rwg k) due p book next l m xs)
    (rf : RFWrite op) (lower : RwgOp.lower k op 19 = some p) :
    LeaseStep l m xs := by
  obtain ⟨ctx,t,b,eq,_,_,_,shape⟩ := h
  obtain ⟨neutral,short⟩ := directShape rf lower book.pdmKnown
  cases shape with
  | split _ pool slots => exact splitLease ctx rfl pool slots _ (neutral _)
  | direct plain =>
    have small := short plain
    apply unchanged
    intro a ha j w
    obtain ⟨v,write⟩ := w
    rcases List.mem_append.mp ha with pre|last
    · generalize (if pdmIssue p then knownLiteral p book.pdmKnown else p) = plan at pre small
      split at pre <;> try contradiction
      obtain rfl := List.mem_singleton.mp pre
      exact small j v (Work.words.inj write)
    obtain rfl := List.mem_singleton.mp last
    have h := Work.words.inj write
    have safe := neutral 6
    unfold loadImm at h
    split at h
    · have e := (List.cons.inj h).1
      have g : selectorNeutral (Instr.glo j (v.extractLsb' 0 20)) := congrArg selectorNeutral e.symm |>.trans safe
      cases g
    simp [loadWord] at h

private theorem Allocated.respects {span cal caps varying b l sites rows last}
    (h : Allocated span cal caps varying b l sites rows last) : Respects l rows := by
  induction h with
  | done => simp [Respects]
  | issue rf lower alloc _ ih => exact (alloc.leased rf lower).then_respects ih
  | stage upload _ ih =>
    apply LeaseStep.then_respects _ ih
    apply unchanged
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := upload
    intro a ha j w
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p,_,mem⟩ := List.mem_flatMap.mp hz
    unfold uploadRows at mem
    split at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    all_goals repeat' first | subst z | rcases mem with rfl|rfl
    all_goals obtain ⟨v,w⟩ := w; unfold loadImm at w; split at w <;> simp [CalendarEntry.allocation,loadWord,selectBank] at w

theorem Allocated.leases {span cal caps varying b l sites rows last}
    (h : Allocated span cal caps varying b l sites rows last)
    {a : Allocation} (mem : a ∈ rows) {j : Reg} (write : a.writes j) :
    a.readyAt ≤ a.due.b ∧
    ∀ z ∈ rows, a.start.b < z.start.b → z.start.b ≤ a.due.b → ¬z.writes j := by
  have sound := h.respects
  refine ⟨(sound.1 _ mem _ write).2,?_⟩
  intro z hz early late other
  have next := (sound.1 _ hz _ other).2
  unfold Allocation.readyAt at next
  have order := sound.2
  clear h sound
  induction order with
  | nil => contradiction
  | @cons x xs first tail ih =>
    rcases List.mem_cons.mp mem with rfl|ma
    · rcases List.mem_cons.mp hz with rfl|mz
      · omega
      exact Nat.not_lt_of_le late (first z mz j write other)
    rcases List.mem_cons.mp hz with rfl|mz
    · have bound := first a ma j other write
      omega
    exact ih ma mz

end RTMQ.Lowering.IslandScheduler
