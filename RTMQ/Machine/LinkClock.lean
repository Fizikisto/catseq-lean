import RTMQ.Machine.WindowLemmas

namespace RTMQ.Lowering.LinkClock
open RTMQ.Spec CoreDefs
variable {B : Type} [BoardIO B]
abbrev Node (B : Type) := NodeState (CohExt B)

/-- Transfers change the LNK value, but never the read-only register's
read deadlines. A later slot CALL can still save its own return address. -/
def deadlines (u : Node B) := (u.selectorReady[1],u.csrReady[1])

omit [BoardIO B] in
private theorem coded (s : Node B) (m v rel) :
    Post (codedEvent s m v rel) (fun u => deadlines u = deadlines s) := by
  unfold codedEvent
  split
  · cases h : resumeAt s s.wallClock rel with
    | some u => exact post_pure _ _ (post_resume _ _ _ (fun x => deadlines x = deadlines s) rfl u h)
    | none => exact post_pure _ _ rfl
  · exact post_pure _ _ rfl

private theorem stored (s : Node B) (a m v rel) (ne : a.toNat ≠ 1) :
    Post (Peripherals.put s a m v rel) (fun u => deadlines u = deadlines s) := by
  change Post (cohPut ..) _
  unfold cohPut
  simp only [bind_pure]
  repeat' first
    | exact post_pure _ _ rfl
    | apply coded
    | (apply post_ite <;> intro)
    | (apply post_bind <;> intro)
  apply post_pure
  simp [deadlines,Vector.set!,ne]

private theorem write (s : Node B) (a m v k rel) (ne : a.toNat ≠ 1) :
    Post (commit s a m v k rel) (fun u => deadlines u = deadlines s) := by
  let x := {s with csrReady := s.csrReady.set! a.toNat (s.wallClock+1+if k == CsrClass.subfile then subfileReadGap else csrGap)}
  have h : deadlines x = deadlines s := by simp [deadlines,x,Vector.set!,ne]
  unfold commit
  simp only [bind_pure]
  apply post_ite <;> intro
  · apply post_bind; intro; exact post_pure _ _ h
  apply post_ite <;> intro
  · exact post_pure _ _ h
  apply post_ite <;> intro
  · apply post_ite <;> intro
    · apply post_resume; exact h
    · exact post_pure _ _ h
  apply post_ite <;> intro
  · exact post_pure _ _ h
  exact fun u hu => (stored x a m v rel ne u hu).trans h

private theorem csr (s : Node B) (a f mask v rel) :
    Post (writeCsr s a f mask v rel) (fun p => deadlines p.1 = deadlines s) := by
  by_cases eq : a = lnkAddr
  · subst a; simp +ground [Post,writeCsr,csrClass,guard]
  have ne : a.toNat ≠ 1 := fun h => eq (BitVec.eq_of_toNat_eq h)
  unfold writeCsr
  apply post_bind; intro k
  apply post_bind; intro
  apply post_ite <;> intro
  · exact post_pure _ _ rfl
  · repeat' first
      | (apply post_bind_from (h := write s _ _ _ _ _ ne); intro u hu; exact post_pure _ _ hu)
      | (apply post_ite <;> intro)
      | (apply post_bind <;> intro)


private theorem read (s : Node B) (a) :
    Post (readCsr s a) (fun p => deadlines p.2 = deadlines s) := by
  simp only [readCsr,Peripherals.onRead,bind_assoc,pure_bind]
  repeat' first
    | exact post_pure _ _ rfl
    | (apply post_bind <;> intro)
    | (apply post_ite <;> intro)

omit [BoardIO B] in
private theorem tcs (s : Node B) (r v) :
    Post (writeTcs s r v) (fun u => deadlines u = deadlines s) := by
  unfold writeTcs
  apply post_bind;intro
  apply post_bind;intro
  exact post_pure _ _ rfl

private theorem issued (s : Node B) (i) :
    Post (issue s i) (fun p => deadlines p.1 = deadlines s) := by
  cases i
  case clo => exact csr _ _ _ _ _ _
  case csr r a =>
    intro p hp
    obtain ⟨⟨v,u⟩,hu,hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨w,hw,hp⟩ := Option.bind_eq_some_iff.mp hp
    cases hp
    exact (tcs u r v w hw).trans (read _ _ _ hu)
  case amk a m src f =>
    unfold issue
    apply post_ite <;> intro
    · exact post_pure _ _ rfl
    cases m <;> cases src <;> apply post_bind <;> intro mask
    all_goals repeat' first
      | exact csr _ _ _ _ _ _
      | (intro p hp; obtain ⟨⟨v,u⟩,hu,hp⟩ := Option.bind_eq_some_iff.mp hp
         exact (csr u _ _ _ _ _ p hp).trans (read _ _ _ hu))
      | (apply post_bind <;> intro)
  case sfs a t =>
    by_cases eq : a = lnkAddr
    · subst a; cases t <;> simp +ground [Post,issue,csrClass,guard]
    have ne : a.toNat ≠ 1 := fun h => eq (BitVec.eq_of_toNat_eq h)
    cases t <;> unfold issue
    all_goals repeat' first
      | (refine post_pure _ _ ?_; simp [deadlines,Vector.set!,ne])
      | (apply post_bind <;> intro)
  all_goals unfold issue
  all_goals repeat' first
    | exact post_pure _ _ rfl
    | (apply post_bind_from (h := tcs _ _ _);intro u hu;exact post_pure _ _ hu)
    | (apply post_bind <;> intro)


omit [BoardIO B] in
private theorem expired (s : Node B) :
    Post (timerEvent s) (fun u => deadlines u = deadlines s) := by
  unfold timerEvent
  apply post_bind; intro
  apply post_ite <;> intro
  · apply post_bind;intro;exact post_pure _ _ rfl
  apply post_ite <;> intro
  · exact post_pure _ _ rfl
  apply post_resume; rfl

omit [BoardIO B] in
private theorem settled (s : Node B) (wait : Bool) :
    Post (settleTimer s wait) (fun u => deadlines u = deadlines s) := by
  unfold settleTimer
  cases h : s.ext.deadline <;> dsimp only
  all_goals repeat' first
    | exact post_pure _ _ rfl
    | apply expired
    | (apply post_ite <;> intro)

omit [BoardIO B] in
theorem delivered {s u : Node B} {arrival tag hi lo rel}
    (h : receiveData s arrival tag hi lo rel = some u) : deadlines u = deadlines s := by
  unfold receiveData at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  have same : deadlines a = deadlines s := by
    unfold externalArrival at ha
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ha
    cases eq
    rfl
  have last := coded _ _ _ _ u h
  exact last.trans ((settled a false b hb).trans same)

theorem step {s u : Node B} {i} (h : stepInstr s i = some u) : deadlines u = deadlines s := by
  unfold stepInstr stepLocal at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨v,j⟩,hv,h⟩ := Option.bind_eq_some_iff.mp h
  exact (settled _ true u h).trans (issued s i _ hv)

theorem run {im n} {s u : Node B} (h : runImage im n s = some u) :
    deadlines u = deadlines s := by
  rw [runImage_eq_iter] at h
  induction n generalizing s with
  | zero => cases h;rfl
  | succ n ih =>
    rw [Iter] at h
    obtain ⟨v,hv,hu⟩ := Option.bind_eq_some_iff.mp h
    unfold fetchStep at hv
    obtain ⟨_,_,hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨_,_,hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨_,_,hv⟩ := Option.bind_eq_some_iff.mp hv
    exact (ih hu).trans (step hv)

theorem readable {s u : Node B} (sel : ∀ x : CohExt B, Peripherals.selector x lnkAddr = lnkAddr)
    (eq : deadlines u = deadlines s) (later : s.wallClock ≤ u.wallClock) (ready : linkReadable s) :
    linkReadable u := by
  simp only [linkReadable,sel] at ready ⊢
  simp [Vector.getD] at ready ⊢
  simp only [deadlines,Prod.mk.injEq] at eq
  rw [eq.1,eq.2]
  omega

end RTMQ.Lowering.LinkClock
