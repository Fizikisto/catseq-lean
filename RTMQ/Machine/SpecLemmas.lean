import RTMQ.Contracts.Relocation
import Lean

namespace RTMQ.Lowering
open RTMQ.Spec

-- Names for unfolding the frozen implementation in proofs.
open Lean in
run_cmd do
  for (modName, ids) in [(`RTMQ.Spec.RtCore, [`issue, `evalArg, `result, `readCsr, `writeCsr,
      `commit, `xpVal]), (`RTMQ.Spec.CohNode, [`cohPut, `cohGet, `codedEvent])] do
    for id in ids do
      modifyEnv fun e => addAlias e (`RTMQ.Lowering.CoreDefs ++ id)
        (mkPrivateNameCore modName (`RTMQ.Spec ++ id))
open Lean in
run_cmd
  modifyEnv fun e => addAlias e `RTMQ.Lowering.foldLoop
    (mkPrivateNameCore `Init.Data.Nat.Control `Nat.foldM.loop)
end RTMQ.Lowering

namespace RTMQ.Spec.Instr

def pcIndependent : Instr → Bool
  | i@(.amk a _ src f) => i == .nop f || (a != ptrAddr && src != .csr ptrAddr)
  | .clo a .. | .chi a .. | .sfs a .. | .csr _ a => a != ptrAddr
  | _ => true

def isLinearBody (i : Instr) := i.pcIndependent && i.flow != .hold
end RTMQ.Spec.Instr

namespace RTMQ.Lowering
open RTMQ.Spec
variable {r : Reg}

@[match_pattern] abbrev numericAssign : AmkMask := .xp 2 0
@[match_pattern] abbrev numericAdd : AmkMask := .xp 3 0

/-- Chassis 2 §9. Full assignment, including clearing unrelated upper
mask bits. Only use for ordinary timers with no pending request. -/
@[match_pattern] def timerHold : Instr := .amk rsmAddr (.reg 1) (.imm 4) .hold

def timerLoadReg (src : Reg) : Instr := .amk timAddr numericAssign (.reg src) .next

theorem timerHold_word : encode timerHold = 0x02e30104#32 := rfl

/-- The only open hold accepted inside a body is the last word of a timer idiom. -/
def bodyAllowed : List Instr → Bool
  | .chi a hi :: .clo b lo .next :: timerHold :: tail =>
    a == timAddr && b == timAddr && timMinLoad ≤ (hi ++ lo).toNat && bodyAllowed tail
  | i :: tail => i.isLinearBody && bodyAllowed tail
  | [] => true

/-- The only hold admitted in a body is the third word of a TIM group.
All three words are PC independent. -/
theorem body_independent {xs : List Instr} (h : bodyAllowed xs) :
    xs.all Instr.pcIndependent := by
  induction xs using bodyAllowed.induct with
  | case1 a hi b lo tail ih =>
    rw [bodyAllowed.eq_1] at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨rfl,rfl⟩,_⟩,ht⟩ := h
    exact ih ht
  | case2 i tail no ih =>
    rw [bodyAllowed.eq_2 _ _ no] at h
    simp only [Instr.isLinearBody,Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨h.1.1,ih h.2⟩
  | case3 => rfl

def rebase (d : Nat) (last : Nat → Nat) (s : NodeState E) : NodeState E :=
  {s with pc := d + s.pc, lastIchPc := last s.lastIchPc}

abbrev shiftPc (d : Nat) (s : NodeState E) := rebase d (d+·) s

theorem fixed_index (s : CoreState) (h : r.toNat < fixedGprLimit) (w : Bool) :
    tcsIndex s r w = some r.toNat := by simp [tcsIndex, h]

theorem fixed_read (s : CoreState) (lo : 2 ≤ r.toNat) (hi : r.toNat < fixedGprLimit)
    (ghi : Bool) : readTcs s r ghi = (do
      guard (s.wallClock ≥ s.tcsReady.getD r.toNat 0 || (ghi && s.gloStaged == some r))
      return s.tcsMem.getD r.toNat 0) := by
  have h0 : r ≠ 0#8 := by intro e; subst r; contradiction
  have h1 : r ≠ 1#8 := by intro e; subst r; contradiction
  simp [readTcs, fixed_index s hi, h0, h1]

theorem fixed_write (s : NodeState E) (lo : 2 ≤ r.toNat) (hi : r.toNat < fixedGprLimit)
    (v : Word) : writeTcs s r v = some {s with
      tcsMem := s.tcsMem.set! r.toNat v,
      tcsReady := s.tcsReady.set! r.toNat (s.wallClock + 1 + tcsGap)} := by
  simp [writeTcs, lo, fixed_index _ hi, guard]

theorem fixed_write_frame (s u : NodeState E) (v : Word) (lo : 2 ≤ r.toNat)
    (hi : r.toNat < fixedGprLimit) (hw : writeTcs s r v = some u)
    (j : Fin 4096) (hj : fixedGprLimit ≤ j.val) :
    u.tcsMem[j] = s.tcsMem[j] ∧ u.tcsReady[j] = s.tcsReady[j] := by
  rw [fixed_write s lo hi] at hw
  cases hw
  simp [Vector.getElem_set!_ne j.isLt (show r.toNat ≠ j.val by omega)]

def runBody [Peripherals E] (s : NodeState E) (xs : List Instr) := xs.foldlM stepInstr s

def Iter {S : Type} (f : S → Option S) : Nat → S → Option S
  | 0, s => some s
  | n+1, s => (f s).bind (Iter f n)

theorem runImage_eq_iter [Peripherals E] (im : Array Word) (n : Nat) (s : NodeState E) :
    runImage im n s = Iter (fetchStep im) n s := by
  unfold runImage Nat.foldM
  revert s
  suffices aux : ∀ (j : Nat) (hj : j ≤ n) (u : NodeState E),
      foldLoop n (fun _ _ => fetchStep im) j hj u = Iter (fetchStep im) j u from aux n (Nat.le_refl _)
  intro j
  induction j with
  | zero => intros; rfl
  | succ j ih =>
    intro hj u
    change ((fetchStep im u).bind _) = _
    cases e : fetchStep im u with
    | none => simp [Iter, e]
    | some v => exact (by simpa [Iter, e] using ih (by omega) v)

end RTMQ.Lowering

namespace RTMQ.Lowering
open RTMQ.Spec
namespace CoreDefs
end CoreDefs
open CoreDefs

/-- A ready EXC read returns the old flags and changes only the diagnostic
latch. In particular it cannot clear a pending wake or undo a timing fault. -/
theorem read_exc [Peripherals E] (s : NodeState E)
    (ready : s.wallClock ≥ max (s.selectorReady.getD (Peripherals.selector s.ext excAddr).toNat 0)
      (s.csrReady.getD excAddr.toNat 0)) :
    readCsr s excAddr = some (s.excFlags,{s with excFlags := 0}) := by
  simp [ge_iff_le] at ready
  simp [readCsr,csrValue,guard,ready]

private theorem move_get [BoardIO B] [PcBlindBoard B] (s : NodeState (CohExt B)) (d : Nat) (last : Nat → Nat) (a tr) :
    Peripherals.get (rebase d last s) a tr = Peripherals.get s a tr := by
  change cohGet _ _ _ = cohGet _ _ _
  unfold cohGet
  simp only [rebase, PcBlindBoard.get]
  rfl

/-- Mapping a successful machine operation commutes with all its guard and
    operand reads when those reads have identical results. -/
private theorem map_bind_same (x : Option α) (f : α → Option β) (g : α → Option γ)
    (T : β → γ) (h : ∀ a, g a = (f a).map T) : x.bind g = (x.bind f).map T := by
  cases x <;> simp [h]


private theorem map_ite_same (p : Prop) [Decidable p] (x y : Option α) (u v : Option β)
    (T : α → β) (h : p → u = x.map T) (k : ¬p → v = y.map T) :
    (if p then u else v) = (if p then x else y).map T := by split <;> simp_all

private theorem move_resume (s : NodeState E) (d : Nat) (last : Nat → Nat) (t rel) :
    resumeAt (rebase d last s) t rel = (resumeAt s t rel).map (rebase d last) := by
  unfold resumeAt
  apply map_bind_same; intro
  apply map_bind_same; intro
  rfl

private theorem move_timerEvent (s : NodeState (CohExt B)) (d : Nat) (last : Nat → Nat) :
    timerEvent (rebase d last s) = (timerEvent s).map (rebase d last) := by
  unfold timerEvent
  apply map_bind_same; intro
  dsimp only
  apply map_ite_same <;> intro
  · apply map_bind_same; intro; rfl
  · apply map_ite_same <;> intro
    · rfl
    exact move_resume {s with ext.deadline := none} d last _ 0

private theorem move_settle [BoardIO B] (s : NodeState (CohExt B)) (d : Nat) (last : Nat → Nat) (w) :
    Peripherals.settle (rebase d last s) w = (Peripherals.settle s w).map (rebase d last) := by
  change settleTimer _ _ = (settleTimer _ _).map _
  unfold settleTimer
  cases h : s.ext.deadline <;> simp only [rebase, h, Id.run] <;> try rfl
  apply map_ite_same <;> intro
  · exact move_timerEvent s d last
  · rfl

private theorem move_coded (s : NodeState (CohExt B)) (d : Nat) (last : Nat → Nat) (m v rel) :
    codedEvent (rebase d last s) m v rel = (codedEvent s m v rel).map (rebase d last) := by
  unfold codedEvent
  apply map_ite_same <;> intro
  ·
    change (resumeAt (rebase d last s) _ _ <|> _) = _
    rw [move_resume]
    dsimp only [rebase]
    cases resumeAt s s.wallClock rel <;> rfl
  · rfl

private theorem move_put [BoardIO B] [PcBlindBoard B] (s : NodeState (CohExt B)) (d : Nat) (last : Nat → Nat) (a m v rel) :
    Peripherals.put (rebase d last s) a m v rel = (Peripherals.put s a m v rel).map (rebase d last) := by
  change cohPut _ _ _ _ _ = (cohPut _ _ _ _ _).map _
  unfold cohPut
  dsimp only
  simp only [rebase, PcBlindBoard.put]
  repeat' first
    | rfl
    | (apply map_bind_same <;> intro)
    | (apply map_ite_same <;> intro)
  simp only [bind_pure]
  change _ = Option.map _ (codedEvent _ _ _ _)
  rw [← move_coded]
  rfl

end RTMQ.Lowering

namespace RTMQ.Lowering
open RTMQ.Spec CoreDefs
variable [BoardIO B] [PcBlindBoard B]

private theorem move_value (s : NodeState (CohExt B)) (d : Nat) (last : Nat → Nat) (a tr) (ha : a ≠ ptrAddr) :
    csrValue (rebase d last s) a tr = csrValue s a tr := by
  unfold csrValue
  simp only [beq_eq_false_iff_ne.mpr ha, Bool.false_eq_true, ↓reduceIte, move_get]
  rfl

private def moveRead (d : Nat) (last : Nat → Nat) (p : Word × NodeState E) := (p.1, rebase d last p.2)
private def moveIssue (d : Nat) (last : Nat → Nat) (p : NodeState E × Bool) := (rebase d last p.1, p.2)

private theorem move_read (s : NodeState (CohExt B)) (d : Nat) (last : Nat → Nat) (a) (ha : a ≠ ptrAddr) :
    readCsr (rebase d last s) a = (readCsr s a).map (moveRead d last) := by
  unfold readCsr
  rw [move_value _ _ _ _ _ ha]
  repeat' first | rfl | (apply map_bind_same <;> intro) | (apply map_ite_same <;> intro)

private theorem move_commit (s : NodeState (CohExt B)) (d : Nat) (last : Nat → Nat) (a m v k rel) (ha : a ≠ ptrAddr) :
    commit (rebase d last s) a m v k rel = (commit s a m v k rel).map (rebase d last) := by
  unfold commit
  simp only [beq_eq_false_iff_ne.mpr ha, Bool.false_eq_true, ↓reduceIte, bind_pure]
  repeat' first
    | rfl
    | (rw [← move_put]; rfl)
    | (rw [← move_resume]; rfl)
    | (apply map_ite_same <;> intro)
    | (simp only [bind_pure]; done)

private theorem map_bind_moved (x : Option α) (z : Option β) (T : α → β)
    (f : α → Option γ) (g : β → Option δ) (U : γ → δ)
    (h : z = x.map T) (k : ∀ a, g (T a) = (f a).map U) :
    z.bind g = (x.bind f).map U := by
  subst z; cases x <;> simp [k]

private theorem move_write (s : NodeState (CohExt B)) (d : Nat) (last : Nat → Nat) (a f mask v rel) (ha : a ≠ ptrAddr) :
    writeCsr (rebase d last s) a f mask v rel = (writeCsr s a f mask v rel).map (moveIssue d last) := by
  unfold writeCsr
  simp only [move_value _ _ _ _ _ ha]
  repeat' first | rfl | (apply map_ite_same <;> intro) | (apply map_bind_same <;> intro)
  all_goals apply map_bind_moved _ _ _ _ _ _ (move_commit _ _ _ _ _ _ _ _ ha)
  all_goals intro; rfl

private theorem move_tcs (s : NodeState E) (d : Nat) (last : Nat → Nat) (r v) :
    writeTcs (rebase d last s) r v = (writeTcs s r v).map (rebase d last) := by
  unfold writeTcs
  repeat' first | rfl | (apply map_bind_same <;> intro)

private theorem move_issue (s : NodeState (CohExt B)) (d : Nat) (last : Nat → Nat) (i) (ok : i.pcIndependent = true) :
    issue (rebase d last s) i = (issue s i).map (moveIssue d last) := by
  cases i with
  | amk a m src f =>
    by_cases hn : Instr.amk a m src f = .nop f
    · simp only [issue, beq_iff_eq.mpr hn, ↓reduceIte]; rfl
    · simp [Instr.pcIndependent, hn] at ok
      simp only [issue, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, ↓reduceIte]
      cases m <;> cases src <;> dsimp only
      all_goals repeat' first
        | (rw [← move_write (ha := ok.1)]; rfl)
        | (apply map_bind_same <;> intro)
      all_goals
        rename_i b
        apply map_bind_moved (T := moveRead d last)
        · first | rfl | apply move_read {s with gloStaged := none, chiStaged := none} d last
          all_goals intro e; subst_vars; exact ok.2 rfl
        · intro ⟨v,u⟩; exact move_write u d last _ _ _ _ _ ok.1
  | clo a v f =>
    exact move_write {s with gloStaged := none, chiStaged := none} d last _ _ _ _ _
      (by simpa [Instr.pcIndependent] using ok)
  | csr r a =>
    unfold issue
    apply map_bind_moved _ _ _ _ _ _ (move_read {s with gloStaged := none} d last a
      (by simpa [Instr.pcIndependent] using ok))
    intro ⟨v,u⟩
    apply map_bind_moved _ _ _ _ _ _ (move_tcs u d last r v)
    intro; rfl
  | sfs a t =>
    cases t <;> unfold issue <;> repeat' first | rfl | (apply map_bind_same <;> intro)
  | _ =>
    unfold issue
    repeat' first | rfl | (apply map_bind_same <;> intro)
    all_goals apply map_bind_moved (T := rebase d last)
    all_goals first | rw [← move_tcs]; rfl | intro; rfl

theorem stepInstr_rebase (s : NodeState (CohExt B)) (d : Nat) (last : Nat → Nat) (i) (ok : i.pcIndependent = true)
    (bound : d + s.pc < ichCapacity) :
    stepInstr (rebase d last s) i = (stepInstr s i).map (shiftPc d) := by
  unfold stepInstr stepLocal
  have localBound : s.pc < ichCapacity := by omega
  simp only [show (rebase d last s).pc = d + s.pc from rfl, bound, localBound, decide_true]
  apply map_bind_same; intro
  apply map_bind_moved _ _ _ _ _ _ (move_issue s d last i ok)
  intro ⟨u,j⟩
  change _ = Option.map (rebase d (d+·)) _
  rw [← move_settle]
  cases j <;> rfl

theorem stepInstr_shift_pc (s : NodeState (CohExt B)) (d i)
    (ok : i.pcIndependent = true) (bound : d + s.pc < ichCapacity) :
    stepInstr (shiftPc d s) i = (stepInstr s i).map (shiftPc d) :=
  stepInstr_rebase s d _ i ok bound

end RTMQ.Lowering

namespace RTMQ.Lowering
open RTMQ.Spec CoreDefs

def Post (x : Option α) (p : α → Prop) := ∀ v, x = some v → p v

theorem post_bind (x : Option α) (f : α → Option β) (p : β → Prop)
    (h : ∀ a, Post (f a) p) : Post (x.bind f) p := by
  intro v hv
  obtain ⟨a, _, ha⟩ := Option.bind_eq_some_iff.mp hv
  exact h a v ha

theorem post_pure (x : α) (p : α → Prop) (h : p x) : Post (some x) p := by
  intro v hv; cases hv; exact h

theorem post_ite (c : Prop) [Decidable c] (x y : Option α) (p : α → Prop)
    (h : c → Post x p) (k : ¬c → Post y p) : Post (if c then x else y) p := by
  split <;> simp_all

theorem post_resume (s : NodeState E) (t rel) (p : NodeState E → Prop)
    (h : p {s with holdAt := none, pendingResume := false, wallClock := t+rel, fetchAt := t+rel}) :
    Post (resumeAt s t rel) p := by
  unfold resumeAt
  apply post_bind; intro
  apply post_bind; intro
  exact post_pure _ _ h

private theorem post_coded_lnk (s : NodeState (CohExt B)) (m v rel) :
    Post (codedEvent s m v rel) (fun u => u.lnk = s.lnk) := by
  unfold codedEvent
  split
  · cases h : resumeAt s s.wallClock rel with
    | some u => exact post_pure _ _ (post_resume _ _ _ (fun x => x.lnk = s.lnk) rfl u h)
    | none => exact post_pure _ _ rfl
  · exact post_pure _ _ rfl

private theorem post_put_lnk [BoardIO B] (s : NodeState (CohExt B)) (a m v rel) :
    Post (Peripherals.put s a m v rel) (fun u => u.lnk = s.lnk) := by
  change Post (cohPut ..) _
  unfold cohPut
  simp only [bind_pure]
  repeat' first
    | exact post_pure _ _ rfl
    | apply post_coded_lnk
    | (apply post_ite <;> intro)
    | (apply post_bind <;> intro)

private theorem post_commit_lnk [BoardIO B] (s : NodeState (CohExt B)) (a m v k rel)
    (hn : a ≠ ptrAddr) : Post (commit s a m v k rel) (fun u => u.lnk = s.lnk) := by
  unfold commit
  simp only [beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, ↓reduceIte, bind_pure]
  repeat' first
    | exact post_pure _ _ rfl
    | apply post_put_lnk
    | (apply post_resume; rfl)
    | (apply post_ite <;> intro)

theorem post_bind_from (x : Option α) (f : α → Option β) (p : β → Prop) (q : α → Prop)
    (h : Post x q) (k : ∀ a, q a → Post (f a) p) : Post (x.bind f) p := by
  intro v hv
  obtain ⟨a,ha,hv⟩ := Option.bind_eq_some_iff.mp hv
  exact k a (h a ha) v hv

private theorem post_write_lnk [BoardIO B] (s : NodeState (CohExt B)) (a f mask v rel)
    (hn : a ≠ ptrAddr) :
    Post (writeCsr s a f mask v rel) (fun p => p.2 = false ∧ p.1.lnk = s.lnk) := by
  unfold writeCsr
  apply post_bind; intro k
  apply post_bind; intro
  apply post_ite <;> intro
  · exact post_pure _ _ ⟨rfl,rfl⟩
  · repeat' first
      | (apply post_bind_from (h := post_commit_lnk _ _ _ _ _ _ hn); intro u hu
         exact post_pure _ _ ⟨beq_eq_false_iff_ne.mpr hn,hu⟩)
      | (apply post_ite <;> intro)
      | (apply post_bind <;> intro)

theorem post_tcs (s : NodeState E) (r v) :
    Post (writeTcs s r v) (fun u => u.ext = s.ext ∧ u.rsm = s.rsm ∧ u.stk = s.stk ∧ u.lnk = s.lnk) := by
  unfold writeTcs
  apply post_bind; intro
  apply post_bind; intro
  exact post_pure _ _ ⟨rfl,rfl,rfl,rfl⟩

def InstrCoreOnly : Instr → Bool
  | .glo .. | .ghi .. | .alu .. | .opl .. | .mulDiv .. => true
  | _ => false

theorem core_issue_frame [Peripherals E] (s : NodeState E) (i) (pureCore : InstrCoreOnly i = true) :
    Post (issue s i) (fun p => p.2 = false ∧ p.1.ext = s.ext ∧ p.1.rsm = s.rsm ∧
      p.1.stk = s.stk ∧ p.1.lnk = s.lnk) := by
  cases i <;> try contradiction
  all_goals unfold issue
  all_goals repeat' first
    | exact post_pure _ _ ⟨rfl,rfl,rfl,rfl,rfl⟩
    | (apply post_bind_from (h := post_tcs _ _ _); intro u hu; exact post_pure _ _ ⟨rfl,hu⟩)
    | (apply post_bind <;> intro)

private theorem post_read_lnk [Peripherals E] (s : NodeState E) (a) :
    Post (readCsr s a) (fun p => p.2.lnk = s.lnk) := by
  unfold readCsr
  repeat' first | exact post_pure _ _ rfl | (apply post_bind <;> intro) | (apply post_ite <;> intro)

theorem body_issue_frame [BoardIO B] (s : NodeState (CohExt B)) (i) (ok : i.pcIndependent = true) :
    Post (issue s i) (fun p => p.2 = false ∧ p.1.lnk = s.lnk) := by
  by_cases core : InstrCoreOnly i = true
  · intro p hp
    have h := core_issue_frame s i core p hp
    exact ⟨h.1,h.2.2.2.2⟩
  cases i <;> try contradiction
  case chi => unfold issue; repeat' first | exact post_pure _ _ ⟨rfl,rfl⟩ | (apply post_bind <;> intro)
  case sfs t => cases t <;> unfold issue <;> repeat' first | exact post_pure _ _ ⟨rfl,rfl⟩ | (apply post_bind <;> intro)
  case clo => exact post_write_lnk _ _ _ _ _ _ (by simpa [Instr.pcIndependent] using ok)
  case csr r a =>
    intro p hp
    obtain ⟨⟨v,u⟩, hu, hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨w, hw, hp⟩ := Option.bind_eq_some_iff.mp hp
    cases hp
    exact ⟨rfl, (post_tcs u r v w hw).2.2.2.trans (post_read_lnk _ _ _ hu)⟩
  case amk a m src f =>
    by_cases hn : Instr.amk a m src f = .nop f
    · simp only [issue, beq_iff_eq.mpr hn, ↓reduceIte]; exact post_pure _ _ ⟨rfl,rfl⟩
    · simp [Instr.pcIndependent, hn] at ok
      simp only [issue, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, ↓reduceIte]
      cases m <;> cases src <;> apply post_bind <;> intro mask
      all_goals repeat' first
        | exact post_write_lnk _ _ _ _ _ _ ok.1
        | (intro p hp; obtain ⟨⟨v,u⟩, hu,hp⟩ := Option.bind_eq_some_iff.mp hp
           have h := post_write_lnk u _ _ _ _ _ ok.1 p hp
           exact ⟨h.1,h.2.trans (post_read_lnk _ _ _ hu)⟩)
        | (apply post_bind <;> intro)

end RTMQ.Lowering

namespace RTMQ.Lowering
open RTMQ.Spec CoreDefs

private theorem settle_frame [BoardIO B] (s : NodeState (CohExt B)) (w : Bool) :
    Post (Peripherals.settle s w) (fun u => u.pc = s.pc ∧ u.lastIchPc = s.lastIchPc ∧
      u.lnk = s.lnk ∧ (s.holdAt = none → u.holdAt = none)) := by
  change Post (settleTimer s w) _
  unfold settleTimer
  cases h : s.ext.deadline <;> dsimp only
  all_goals repeat' first
    | exact post_pure _ _ ⟨rfl,rfl,rfl,id⟩
    | (apply post_resume; exact ⟨rfl,rfl,rfl,fun _ => rfl⟩)
    | (apply post_bind <;> intro)
    | (apply post_ite <;> intro)

theorem body_step_pc [BoardIO B] (s u : NodeState (CohExt B)) (i)
    (hi : i.pcIndependent = true) (hs : stepInstr s i = some u) :
    u.pc = s.pc+1 ∧ u.lastIchPc = s.pc ∧ u.lnk = s.lnk ∧ (i.flow ≠ .hold → u.holdAt = none) := by
  unfold stepInstr stepLocal at hs
  obtain ⟨_,_,hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨⟨v,j⟩,hv,hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨rfl,hl⟩ := body_issue_frame s i hi _ hv
  have h := settle_frame _ true u hs
  exact ⟨h.1,h.2.1,h.2.2.1.trans hl,fun hn => h.2.2.2 (by simp [hn])⟩

theorem isLinearBody_no_jump_no_hold [BoardIO B] (s u : NodeState (CohExt B)) (i)
    (hi : i.isLinearBody = true) (hs : stepInstr s i = some u) :
    u.pc = s.pc+1 ∧ u.holdAt = none ∧ u.lnk = s.lnk := by
  simp [Instr.isLinearBody] at hi
  have h := body_step_pc s u i hi.1 hs
  exact ⟨h.1,h.2.2.2 hi.2,h.2.2.1⟩

theorem runBody_shift_pc [BoardIO B] [PcBlindBoard B] (xs : List Instr)
    (s u : NodeState (CohExt B)) (d) (ok : ∀ i ∈ xs, i.pcIndependent = true)
    (bound : d + s.pc + xs.length ≤ ichCapacity) (hr : runBody s xs = some u) :
    runBody (shiftPc d s) xs = some (shiftPc d u) ∧ u.pc = s.pc + xs.length := by
  induction xs generalizing s with
  | nil => cases hr; exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    change ((stepInstr s i).bind (fun v => runBody v xs)) = some u at hr
    obtain ⟨v,hv,hr⟩ := Option.bind_eq_some_iff.mp hr
    have hi := ok i (by simp)
    have hp := (body_step_pc s v i hi hv).1
    simp only [List.length_cons] at bound ⊢
    obtain ⟨h₁,h₂⟩ := ih v (fun j hj => ok j (by simp [hj])) (by omega) hr
    refine ⟨?_, by omega⟩
    change ((stepInstr _ i).bind _) = _
    rw [stepInstr_shift_pc _ _ _ hi (by omega), hv]
    exact h₁

def EncodedAt (im : Array Word) (pc : Nat) (xs : List Instr) :=
  ∀ (j : Nat) (hj : j < xs.length), im[pc+j]? = some (encode xs[j])

theorem runBody_fetch [BoardIO B] (xs : List Instr) (im : Array Word)
    (s u : NodeState (CohExt B)) (code : EncodedAt im s.pc xs)
    (ok : ∀ i ∈ xs, i.pcIndependent = true) (bound : s.pc + xs.length ≤ ichCapacity)
    (hr : runBody s xs = some u) : runImage im xs.length s = some u := by
  rw [runImage_eq_iter]
  induction xs generalizing s with
  | nil => exact hr
  | cons i xs ih =>
    change ((stepInstr s i).bind _) = some u at hr
    obtain ⟨v,hv,hr⟩ := Option.bind_eq_some_iff.mp hr
    have hp := (body_step_pc s v i (ok i (by simp)) hv).1
    have hword := code 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at hword
    simp only [List.length_cons] at bound ⊢
    have fetch : fetchStep im s = some v := by
      simpa [fetchStep, show s.pc < ichCapacity by omega, guard, hword, decode_encode] using hv
    simp only [Iter,fetch,Option.bind_some]
    apply ih v _ (fun j hj => ok j (by simp [hj])) (by omega) hr
    intro j hj
    have hc := code (j+1) (by simp [hj])
    change im[s.pc+(j+1)]? = some (encode xs[j]) at hc
    simpa [hp,Nat.add_assoc,Nat.add_comm 1 j] using hc

structure IssueReady (s : NodeState E) : Prop where
  free : s.holdAt = none
  aligned : s.resumeMisaligned = false
  clock : s.wallClock = s.fetchAt
  bound : s.pc < ichCapacity

def finish (s u : NodeState E) (i : Instr) (j : Bool) : NodeState E :=
  let t := s.wallClock + (if j then ptrJumpCycles else if i.flow == .pause then 1+pauseExtraCycles else 1)
  {u with
    pc := if j then u.pc else s.pc+1, lastIchPc := s.pc, wallClock := t, fetchAt := t,
    holdAt := if i.flow == .hold && !u.pendingResume then some (s.wallClock+holdArmCycles) else none}

theorem step_of_issue [Peripherals E] {s u : NodeState E} {i j} (ready : IssueReady s)
    (hi : issue s i = some (u,j))
    (safe : (i.flow == .hold && s.pendingResume) = false := by rfl) :
    stepInstr s i = Peripherals.settle (finish s u i j) true := by
  simp [stepInstr, stepLocal, ready.free, ready.aligned, ready.clock, ready.bound, guard, hi, finish, safe]

theorem settle_idle [BoardIO B] (s : NodeState (CohExt B)) (h : s.ext.deadline = none) (w) :
    Peripherals.settle s w = some s := by
  change settleTimer s w = _
  simp [settleTimer,h,Id.run]; rfl

theorem core_step_frame [BoardIO B] {s u : NodeState (CohExt B)} (i)
    (core : InstrCoreOnly i = true) (idle : s.ext.deadline = none)
    (hs : stepInstr s i = some u) :
    u.ext = s.ext ∧ u.rsm = s.rsm ∧ u.stk = s.stk ∧ u.lnk = s.lnk := by
  unfold stepInstr stepLocal at hs
  obtain ⟨_,_,hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨⟨v,j⟩,hv,hs⟩ := Option.bind_eq_some_iff.mp hs
  have h := core_issue_frame s i core _ hv
  change Peripherals.settle (finish s v i j) true = some u at hs
  rw [settle_idle _ (h.2.1 ▸ idle)] at hs
  cases hs
  exact h.2

end RTMQ.Lowering

namespace RTMQ.Lowering
open RTMQ.Spec CoreDefs

def timerWords (hi : BitVec 12) (lo : BitVec 20) : List Instr :=
  [.chi timAddr hi, .clo timAddr lo .next, timerHold]

private def timerLatch (u : NodeState (CohExt B)) (v : Word) :=
  let t := u.wallClock + v.toNat
  {u with
    chiStaged := none, gloStaged := none, csrReady := u.csrReady.set! timAddr.toNat (u.wallClock+1+csrGap),
    ext.tim := v, ext.deadline := some t, ext.bgnStamp := u.ext.clockOffset + BitVec.ofNat 64 (u.wallClock+1),
    ext.endStamp := u.ext.clockOffset + BitVec.ofNat 64 t}

/-- Programming TIM changes its latch, deadline and timestamps. All other
    peripheral fields, the TCS data and readiness, STK and LNK survive. -/
def waitView (s : NodeState (CohExt B)) :=
  (s.tcsMem,s.tcsReady,s.stk,s.lnk,s.cursor,s.stkReadReadyAt,
    {s.ext with tim := 0, deadline := none, bgnStamp := 0, endStamp := 0})

def timerArmed (s : NodeState E) : NodeState E :=
  {s with
    gloStaged := none, chiStaged := none, rsm := 4,
    csrReady := s.csrReady.set! rsmAddr.toNat (s.wallClock+1+csrGap)}

/-- The all-ones register is hardwired. No prior RSM value or register
preparation is needed. The assignment cannot repair a pending wake. -/
theorem issue_timerHold [Peripherals E] (s : NodeState E) (clear : s.pendingResume = false) :
    issue s timerHold = some (timerArmed s,false) := by
  simp +ground [issue,timerHold,readTcs,tcsIndex,fixedGprLimit,writeCsr,csrClass,csrValue,commit,
    guard,masked,clear,timerArmed]

/-- Both kinds of timer write share the same deadline and hold semantics. -/
private theorem arm_hold [BoardIO B] (u : NodeState (CohExt B)) (v : Word) (l : Instr)
    (hu : IssueReady u) (room : u.pc+1 < ichCapacity)
    (clear : u.pendingResume = false) (valid : timMinLoad ≤ v.toNat)
    (flow : l.flow = .next) (issueL : issue u l = some (timerLatch u v,false)) :
    ∃ out, waitView out = waitView u ∧ runBody u [l,timerHold] = some out ∧ out.pc = u.pc+2 ∧ out.holdAt = none ∧
      out.wallClock = u.wallClock+v.toNat ∧ out.fetchAt = out.wallClock ∧ out.ext.deadline = none ∧
      out.resumeMisaligned = false ∧ out.pendingResume = false ∧ out.rsm = 4 ∧ out.chiStaged = none := by
  let t := u.wallClock + v.toNat
  let w := finish u (timerLatch u v) l false
  have clock : w.wallClock = u.wallClock + 1 := by simp [w,finish,flow]
  have ahead : ¬ t ≤ w.wallClock := by
    rw [clock]
    unfold t
    change 10 ≤ v.toNat at valid
    omega
  have hl : stepInstr u l = some w := by
    rw [step_of_issue hu issueL (by simp [flow])]
    change settleTimer w true = _
    simp only [settleTimer, show w.ext.deadline = some t from rfl, ahead, decide_false,
      show w.holdAt = none from by simp [w,finish,flow]]
    rfl
  have hw : IssueReady w := ⟨by simp [w,finish,flow],hu.aligned,rfl,room⟩
  let h := timerHold
  let z := finish w (timerArmed w) h false
  have hp : w.pendingResume = false := by simp [w,timerLatch,finish,clear]
  have hiz := issue_timerHold w hp
  have arm : z.holdAt = some (w.wallClock+2) := by simp +ground [z,finish,h,timerArmed,Instr.flow,hp,holdArmCycles]
  have now : z.wallClock ≤ t := by
    change w.wallClock+1 ≤ t
    rw [clock]
    change u.wallClock+1+1 ≤ u.wallClock+v.toNat
    change 10 ≤ v.toNat at valid; omega
  have armed : w.wallClock+2 ≤ t := by
    rw [clock]
    change u.wallClock+1+2 ≤ u.wallClock+v.toNat
    change 10 ≤ v.toNat at valid; omega
  let out := {z with holdAt := none, pendingResume := false, wallClock := t, fetchAt := t, ext.deadline := none}
  have hh : stepInstr w h = some out := by
    rw [step_of_issue hw hiz (by simp [hp])]
    change settleTimer z true = _
    have rz : z.rsm = 4 := rfl
    have az : z.resumeMisaligned = false := hu.aligned
    simp +ground [settleTimer, show z.ext.deadline = some t from rfl, arm, rz, timerEvent,
      resumeAt, az, now, armed, guard, Id.run, out]
    rfl
  refine ⟨out, rfl, ?_, rfl, rfl, rfl, rfl, rfl, hu.aligned, rfl, rfl,rfl⟩
  change ((stepInstr u l).bind (fun b => (stepInstr b h).bind some)) = _
  simp [hl,hh]

theorem timer_wait_sound [BoardIO B] (s : NodeState (CohExt B)) (hi lo)
    (ready : IssueReady s) (room : s.pc+2 < ichCapacity) (idle : s.ext.deadline = none)
    (clear : s.pendingResume = false)
    (valid : timMinLoad ≤ (hi ++ lo).toNat) :
    ∃ u, runBody s (timerWords hi lo) = some u ∧ u.pc = s.pc+3 ∧ u.holdAt = none ∧
      u.wallClock = s.wallClock+1+(hi ++ lo).toNat ∧ u.fetchAt = u.wallClock ∧ u.ext.deadline = none ∧
      u.resumeMisaligned = false ∧ u.pendingResume = false ∧ u.rsm = 4 ∧ u.chiStaged = none := by
  let c := Instr.chi timAddr hi
  let u := finish s (stageHigh {s with gloStaged := none} timAddr hi) c false
  have hc : stepInstr s c = some u := by
    rw [step_of_issue ready (u := (stageHigh {s with gloStaged := none} timAddr hi)) (j := false)]
    · exact settle_idle u idle _
    · rfl
  let v := hi ++ lo
  let l := Instr.clo timAddr lo .next
  have hu : IssueReady u := ⟨rfl,ready.aligned,rfl,by change s.pc+1 < _; omega⟩
  have clean : u.pendingResume = false := by simp [u,finish,stageHigh,clear]
  have issued : issue u l = some (timerLatch u v,false) := by
    have stage : u.chiStaged = some (timAddr,hi) := rfl
    change 10 ≤ (hi ++ lo).toNat at valid
    simp +ground [l, issue, stage, writeCsr, csrClass, commit, Peripherals.kind,
      Peripherals.put, cohPut, clean, valid, guard, timerLatch, v]
  obtain ⟨out,_,h,e⟩ := arm_hold u v l hu room clean valid rfl issued
  refine ⟨out,?_,e⟩
  change ((stepInstr s c).bind (fun a => runBody a [l,timerHold])) = _
  rw [hc]
  exact h

/-- Numeric AMK arms at the current tick. The supplied value must be
    readable in the active register window at that exact tick. -/
theorem register_timer_sound [BoardIO B] (s : NodeState (CohExt B)) (r : Reg) (v : Word)
    (ready : IssueReady s) (room : s.pc+1 < ichCapacity) (_idle : s.ext.deadline = none)
    (clear : s.pendingResume = false)
    (read : readTcs s.toCoreState r = some v) (valid : timMinLoad ≤ v.toNat) :
    ∃ u, waitView u = waitView s ∧ runBody s [timerLoadReg r,timerHold] = some u ∧
      u.pc = s.pc+2 ∧ u.holdAt = none ∧ u.wallClock = s.wallClock+v.toNat ∧
      u.fetchAt = u.wallClock ∧ u.ext.deadline = none ∧
      u.resumeMisaligned = false ∧ u.pendingResume = false ∧ u.rsm = 4 ∧ u.chiStaged = none := by
  suffices h : issue s (.amk timAddr (.xp 2 0) (.reg r) .next) = some (timerLatch s v,false) by
    exact arm_hold s v _ ready room clear valid rfl h
  change 10 ≤ v.toNat at valid
  simp +ground [issue, read, writeCsr, csrClass, commit, Peripherals.kind,
    Peripherals.put, cohPut, clear, valid, guard, timerLatch, xpVal]

end RTMQ.Lowering

namespace RTMQ.Lowering
open RTMQ.Spec CoreDefs

def conditionalWord (cond : Reg) (offset : BitVec 8) :=
  Instr.amk ptrAddr (.reg cond) (.imm offset) .pause

def afterBranch (s : NodeState E) (dest : Nat) (taken : Bool) : NodeState E :=
  let t := s.wallClock + (if taken then 10 else 7)
  {s with
    pc := if taken then dest else s.pc+1, lastIchPc := s.pc, wallClock := t, fetchAt := t,
    lnk := if taken then BitVec.ofNat 32 (s.pc+1) else s.lnk, holdAt := none,
    gloStaged := none, chiStaged := none,
    csrReady := if taken then s.csrReady.set! ptrAddr.toNat (s.wallClock+1+csrGap) else s.csrReady}

def predicateWord (cond : Reg) (source : RegOrImm8) :=
  Instr.amk ptrAddr (.reg cond) (match source with | .reg r => .reg r | .imm n => .imm n) .pause

theorem predicate_step [BoardIO B] (s : NodeState (CohExt B)) (cond : Reg) (source : RegOrImm8) (off : Word)
    (operand : evalArg s.toCoreState source = some off)
    (value : Word) (taken : Bool) (dest : Nat) (ready : IssueReady s) (idle : s.ext.deadline = none)
    (read : readTcs s.toCoreState cond = some value)
    (mode : if taken then value.toNat % 4 = 3 else value.toNat % 4 < 2)
    (addr : (BitVec.ofNat 32 s.pc + off).toNat = dest) (bound : dest < ichCapacity) :
    stepInstr s (predicateWord cond source) = some (afterBranch s dest taken) := by
  let base := {s with gloStaged := none, chiStaged := none}
  have ptr : csrValue base ptrAddr false = some (BitVec.ofNat 32 s.pc) := by
    simp +ground [csrValue,guard,base,ready.free]
  have issued : issue s (predicateWord cond source) =
      writeCsr base ptrAddr .pause (some value) off 0 := by
    cases source with
    | imm n =>
      cases Option.some.inj operand
      change ((readTcs s.toCoreState cond).bind _) = _
      rw [read];rfl
    | reg r =>
      change ((readTcs s.toCoreState cond).bind _) = _
      rw [read]
      change readTcs s.toCoreState r = _ at operand
      simp only [bind,Option.bind,operand];rfl
  cases taken with
  | false =>
    change value.toNat % 4 < 2 at mode
    have hi : issue s (predicateWord cond source) = some (base,false) := by
      rw [issued]
      simp +ground [writeCsr,csrClass,guard,mode,base]
    rw [step_of_issue ready hi,settle_idle _ (show (finish s base _ false).ext.deadline = none from idle)]
    simp +ground [finish,base,predicateWord,Instr.flow,afterBranch]
  | true =>
    change value.toNat % 4 = 3 at mode
    change dest < 131072 at bound
    let raw := {base with
      pc := dest, lnk := BitVec.ofNat 32 (s.pc+1),
      csrReady := s.csrReady.set! ptrAddr.toNat (s.wallClock+1+csrGap)}
    have hi : issue s (predicateWord cond source) = some (raw,true) := by
      rw [issued]
      simp only [writeCsr, show csrClass base ptrAddr = some .numeric from rfl, mode,
        Option.getD_some]
      change (do
        let old ← csrValue base ptrAddr false
        let u ← commit base ptrAddr value (old+off) .numeric 0
        return (u,true)) = _
      rw [ptr]
      dsimp only [Option.bind_some,bind,Option.bind]
      unfold commit
      simp only [show (ptrAddr == ptrAddr) = true from rfl, ↓reduceIte]
      rw [addr]
      simp only [show dest < ichCapacity from bound,guard,ite_true]
      simp [raw,base]
    rw [step_of_issue ready hi,settle_idle _ (show (finish s raw _ true).ext.deadline = none from idle)]
    simp +ground [finish,raw,base,predicateWord,Instr.flow,afterBranch]

theorem conditional_step [BoardIO B] (s : NodeState (CohExt B)) (cond : Reg) (off : BitVec 8)
    (value : Word) (taken : Bool) (dest : Nat) (ready : IssueReady s) (idle : s.ext.deadline = none)
    (read : readTcs s.toCoreState cond = some value)
    (mode : if taken then value.toNat % 4 = 3 else value.toNat % 4 < 2)
    (addr : (BitVec.ofNat 32 s.pc + off.signExtend 32).toNat = dest) (bound : dest < ichCapacity) :
    stepInstr s (conditionalWord cond off) = some (afterBranch s dest taken) := by
  exact predicate_step s cond (.imm off) (off.signExtend 32) rfl value taken dest ready idle read mode addr bound

def afterNop (s : NodeState E) : NodeState E :=
  {s with
    pc := s.pc+1, lastIchPc := s.pc, wallClock := s.wallClock+1, fetchAt := s.wallClock+1,
    holdAt := none, gloStaged := none, chiStaged := none}

theorem nop_next_step [BoardIO B] (s : NodeState (CohExt B)) (ready : IssueReady s)
    (idle : s.ext.deadline = none) : stepInstr s (.nop .next) = some (afterNop s) := by
  let base := {s with gloStaged := none,chiStaged := none}
  have hi : issue s (.nop .next) = some (base,false) := rfl
  rw [step_of_issue ready hi,settle_idle _ (show (finish s base _ false).ext.deadline = none from idle)]
  simp +ground [finish,base,afterNop,Instr.flow]

end RTMQ.Lowering

namespace RTMQ.Lowering
open RTMQ.Spec CoreDefs

theorem timerWords_allowed (hi lo) (h : timMinLoad ≤ (hi ++ lo).toNat) (xs : List Instr) :
    bodyAllowed (timerWords hi lo ++ xs) = bodyAllowed xs := by
  change (true && true && decide (timMinLoad ≤ (hi ++ lo).toNat) && bodyAllowed xs) = _
  simp [h]

theorem nop_body_flags : (Instr.nop .next).isLinearBody = true ∧
    (Instr.nop .pause).isLinearBody = true ∧ (Instr.nop .hold).isLinearBody = false := by decide

/-- On a successful settle, only the deadline field of the peripheral can
    change. This also covers expiry during a pure core instruction. -/
private theorem settle_data_frame [BoardIO B] (s : NodeState (CohExt B)) (w) :
    Post (Peripherals.settle s w) (fun u => u.ext = {s.ext with deadline := u.ext.deadline} ∧
      u.rsm = s.rsm ∧ u.stk = s.stk ∧ u.lnk = s.lnk) := by
  change Post (settleTimer s w) _
  unfold settleTimer
  cases h : s.ext.deadline <;> dsimp only
  all_goals repeat' first
    | exact post_pure _ _ ⟨rfl,rfl,rfl,rfl⟩
    | (apply post_resume; exact ⟨rfl,rfl,rfl,rfl⟩)
    | (apply post_bind <;> intro)
    | (apply post_ite <;> intro)

theorem step_board [BoardIO B] (s u : NodeState (CohExt B)) (i : Instr)
    (ok : stepInstr s i = some u) :
    ∃ v j, issue s i = some (v,j) ∧ u.ext.board = v.ext.board := by
  unfold stepInstr stepLocal at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨v,j⟩,hv,hs⟩ := Option.bind_eq_some_iff.mp ok
  have eq := congrArg CohExt.board (settle_data_frame (finish s v i j) true u hs).1
  exact ⟨v,j,hv,eq⟩

theorem core_step_data_frame [BoardIO B] {s u : NodeState (CohExt B)} (i)
    (core : InstrCoreOnly i = true) (hs : stepInstr s i = some u) :
    u.ext = {s.ext with deadline := u.ext.deadline} ∧
      u.rsm = s.rsm ∧ u.stk = s.stk ∧ u.lnk = s.lnk := by
  unfold stepInstr stepLocal at hs
  obtain ⟨_,_,hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨⟨v,j⟩,hv,hs⟩ := Option.bind_eq_some_iff.mp hs
  have h := core_issue_frame s i core _ hv
  have k := settle_data_frame (finish s v i j) true u hs
  change u.ext = {v.ext with deadline := u.ext.deadline} ∧
    u.rsm = v.rsm ∧ u.stk = v.stk ∧ u.lnk = v.lnk at k
  obtain ⟨_,he,hr,hst,hl⟩ := h
  dsimp only at he hr hst hl
  simpa only [he,hr,hst,hl] using k

end RTMQ.Lowering
