import RTMQ.Machine.SpecLemmas

namespace RTMQ.Lowering.CommitLog
open RTMQ.Spec CoreDefs

/-- An L0 board write leaves the commit log unchanged or strictly increases its length. -/
def Extends (xs ys : List ObsEvent) := xs = ys ∨ xs.length < ys.length

private theorem gpio (s g a m v p o) :
    Post (gpioPut s g a m v p o) (fun y => Extends g.trace y.trace) := by
  simp only [gpioPut, recordCommit, bind_assoc, pure_bind]
  repeat' first
    | exact post_pure _ _ (.inl rfl)
    | exact post_pure _ _ (.inr (Nat.lt_succ_self _))
    | (apply post_ite <;> intro)
    | (apply post_bind <;> intro)

class Logged (B : Type) [BoardIO B] where
  log : B → List ObsEvent
  put (s : CoreState) (x : B) (a m v) :
    Post (BoardIO.put s x a m v) (fun y => Extends (log x) (log y))
  stage (x : B) (cs a v) : log x = log (BoardIO.stage x cs a v)
  read (x : B) (a) : Post (BoardIO.onRead x a) (fun y => log x = log y)

instance : Logged RspState where
  log := RspState.trace
  stage _ _ _ _ := rfl
  read _ _ := post_pure _ _ rfl
  put s x a m v := by
    simp only [BoardIO.put, recordCommit, bind_assoc, pure_bind]
    repeat' first
      | exact post_pure _ _ (.inl rfl)
      | exact post_pure _ _ (.inr (Nat.lt_succ_self _))
      | (apply post_ite <;> intro)
      | (apply post_bind <;> intro)

instance {caps : RwgCaps} : Logged (RwgState caps) where
  log := (·.trace)
  stage x cs a v := by simp only [BoardIO.stage]; split <;> rfl
  read _ _ := post_pure _ _ rfl
  put s x a m v := by
    simp only [BoardIO.put, recordCommit, bind_assoc, pure_bind]
    repeat' first
      | exact post_pure _ _ (.inl rfl)
      | exact post_pure _ _ (.inr (Nat.lt_succ_self _))
      | (apply post_bind_from (h := gpio s x.toGpio a m v _ _); intro y hy; exact post_pure _ _ hy)
      | (apply post_ite <;> intro)
      | (apply post_bind <;> intro)
      | (intro y hy; contradiction)

instance : Logged MasterState where
  log := (·.trace)
  stage _ _ _ _ := rfl
  read x a := by
    simp only [BoardIO.onRead]
    split <;> exact post_pure _ _ rfl
  put s x a m v := by
    simp only [BoardIO.put]
    repeat' first
      | exact post_pure _ _ (.inl rfl)
      | (apply post_bind_from (h := gpio s x.toGpio a m v _ _); intro y hy; exact post_pure _ _ hy)
      | (apply post_ite <;> intro)
      | (apply post_bind <;> intro)


open Logged
variable {B : Type} [BoardIO B] [Logged B]

omit [BoardIO B] [Logged B] in
private theorem post_coded (s : NodeState (CohExt B)) (m v rel) :
    Post (codedEvent s m v rel) (fun u => u.ext.board = s.ext.board) := by
  unfold codedEvent
  split
  · cases h : resumeAt s s.wallClock rel with
    | some u => exact post_pure _ _ (post_resume _ _ _ (fun x => x.ext.board = s.ext.board) rfl u h)
    | none => exact post_pure _ _ rfl
  · exact post_pure _ _ rfl

abbrev entries (u : NodeState (CohExt B)) := log u.ext.board

private theorem post_coded_log (s : NodeState (CohExt B)) (m v rel) :
    Post (codedEvent s m v rel) (fun u => Extends (entries s) (entries u)) := by
  intro u hu; left; unfold entries; rw [post_coded _ _ _ _ _ hu]

private theorem post_put (s : NodeState (CohExt B)) (a m v rel) :
    Post (Peripherals.put s a m v rel) (fun u => Extends (entries s) (entries u)) := by
  change Post (cohPut ..) _
  unfold cohPut
  simp only [bind_pure]
  repeat' first
    | exact post_pure _ _ (.inl rfl)
    | (apply post_bind_from (h := Logged.put s.toCoreState s.ext.board a m v)
       intro y hy; exact post_pure _ _ hy)
    | apply post_coded_log
    | (apply post_ite <;> intro)
    | (apply post_bind <;> intro)

private theorem post_commit (s : NodeState (CohExt B)) (a m v k rel) :
    Post (commit s a m v k rel) (fun u => Extends (entries s) (entries u)) := by
  unfold commit
  simp only [bind_pure]
  apply post_ite <;> intro
  · apply post_bind; intro; exact post_pure _ _ (.inl rfl)
  apply post_ite <;> intro
  · exact post_pure _ _ (.inl rfl)
  apply post_ite <;> intro
  · apply post_ite <;> intro
    · apply post_resume; exact .inl rfl
    · exact post_pure _ _ (.inl rfl)
  apply post_ite <;> intro
  · exact post_pure _ _ (.inl rfl)
  exact post_put _ _ _ _ _

private theorem post_write (s : NodeState (CohExt B)) (a f mask v rel) :
    Post (writeCsr s a f mask v rel) (fun p => Extends (entries s) (entries p.1)) := by
  unfold writeCsr
  apply post_bind; intro k
  apply post_bind; intro
  apply post_ite <;> intro
  · exact post_pure _ _ (.inl rfl)
  · repeat' first
      | (apply post_bind_from (h := post_commit s _ _ _ _ _); intro u hu; exact post_pure _ _ hu)
      | (apply post_ite <;> intro)
      | (apply post_bind <;> intro)

private theorem post_read (s : NodeState (CohExt B)) (a) :
    Post (readCsr s a) (fun p => entries s = entries p.2) := by
  simp only [readCsr, Peripherals.onRead, bind_assoc, pure_bind]
  repeat' first
    | exact post_pure _ _ rfl
    | (apply post_bind_from (h := Logged.read s.ext.board a); intro x hx; exact post_pure _ _ hx)
    | (apply post_bind <;> intro)
    | (apply post_ite <;> intro)


private theorem post_issue (s : NodeState (CohExt B)) (i) :
    Post (issue s i) (fun p => Extends (entries s) (entries p.1)) := by
  by_cases core : InstrCoreOnly i = true
  · intro p hp
    exact .inl (congrArg (fun e : CohExt B => log e.board) (core_issue_frame s i core p hp).2.1.symm)
  cases i <;> try contradiction
  case chi a hi =>
    unfold issue
    repeat' (apply post_bind <;> intro)
    apply post_pure
    left
    simp only [entries,stageHigh,Peripherals.stage]
    repeat' first | rfl | exact Logged.stage .. | split
  case sfs t => cases t <;> unfold issue <;> repeat' first | exact post_pure _ _ (.inl rfl) | (apply post_bind <;> intro)
  case clo => exact post_write _ _ _ _ _ _
  case csr r a =>
    intro p hp
    obtain ⟨⟨v,u⟩, hu, hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨w, hw, hp⟩ := Option.bind_eq_some_iff.mp hp
    cases hp
    exact .inl ((post_read _ _ _ hu).trans
      (congrArg (fun e : CohExt B => log e.board) (post_tcs u r v w hw).1.symm))
  case amk a m src f =>
    unfold issue
    apply post_ite <;> intro
    · exact post_pure _ _ (.inl rfl)
    cases m <;> cases src <;> apply post_bind <;> intro mask
    all_goals repeat' first
      | exact post_write _ _ _ _ _ _
      | (intro p hp; obtain ⟨⟨v,u⟩, hu,hp⟩ := Option.bind_eq_some_iff.mp hp
         have h := post_write u _ _ _ _ _ p hp
         have e := post_read _ _ _ hu
         rw [← e] at h
         exact h)
      | (apply post_bind <;> intro)

omit [BoardIO B] [Logged B] in
private theorem post_timer (s : NodeState (CohExt B)) :
    Post (timerEvent s) (fun u => s.wallClock ≤ u.wallClock ∧ s.ext.board = u.ext.board) := by
  unfold timerEvent
  apply post_bind; intro d
  apply post_ite <;> intro
  · apply post_bind; intro; exact post_pure _ _ ⟨Nat.le_max_left .., rfl⟩
  apply post_ite <;> intro
  · exact post_pure _ _ ⟨Nat.le_refl _, rfl⟩
  unfold resumeAt
  apply post_bind; intro
  intro u hu
  obtain ⟨_,guarded,hu⟩ := Option.bind_eq_some_iff.mp hu
  cases hu
  simp [guard] at guarded
  exact ⟨guarded.2.1,rfl⟩

omit [Logged B] in
private theorem post_settle (s : NodeState (CohExt B)) :
    Post (Peripherals.settle s true) (fun u => s.wallClock ≤ u.wallClock ∧ s.ext.board = u.ext.board) := by
  change Post (settleTimer s true) _
  unfold settleTimer
  cases h : s.ext.deadline <;> dsimp only
  all_goals repeat' first
    | exact post_pure _ _ ⟨Nat.le_refl _,rfl⟩
    | apply post_timer
    | (apply post_ite <;> intro)

theorem step_log {s u : NodeState (CohExt B)} {i : Instr} (h : stepInstr s i = some u) :
    s.wallClock < u.wallClock ∧ Extends (entries s) (entries u) := by
  unfold stepInstr stepLocal at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨v,j⟩,hv,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨later,eq⟩ := post_settle _ u h
  refine ⟨Nat.lt_of_lt_of_le ?_ later,?_⟩
  · change s.wallClock < s.wallClock + (if j then ptrJumpCycles else if i.flow == .pause then 1 + pauseExtraCycles else 1)
    apply Nat.lt_add_of_pos_right
    split
    · decide
    split <;> omega
  · change v.ext.board = u.ext.board at eq
    unfold entries
    rw [← eq]
    exact post_issue s i _ hv

theorem body_log {s u : NodeState (CohExt B)} {xs} (h : runBody s xs = some u) :
    s.wallClock ≤ u.wallClock ∧ Extends (entries s) (entries u) := by
  induction xs generalizing s with
  | nil => cases h; exact ⟨Nat.le_refl _,.inl rfl⟩
  | cons i xs ih =>
    change ((stepInstr s i).bind (fun t => runBody t xs)) = _ at h
    obtain ⟨t,h₁,h₂⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,e⟩ := step_log h₁
    obtain ⟨b,f⟩ := ih h₂
    refine ⟨Nat.le_trans (Nat.le_of_lt a) b,?_⟩
    rcases e with e|e
    · rw [e]; exact f
    rcases f with f|f
    · rw [← f]; exact .inr e
    exact .inr (Nat.lt_trans e f)

end RTMQ.Lowering.CommitLog
