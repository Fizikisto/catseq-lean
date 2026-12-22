import RTMQ.Contracts.RegisterWindow
import RTMQ.Linking.Linker
import RTMQ.Machine.WindowLemmas

namespace RTMQ.Lowering
open RTMQ.Spec

def abiDest (i : Instr) : Bool :=
  match i with
  | .alu _ r .. | .mulDiv _ r | .glo r .. | .ghi r .. | .csr r .. =>
    2 ≤ r.toNat && (r.toNat < 28 || r.toNat ≥ 32)
  | _ => true

def kernelValues (s : NodeState E) :=
  (List.range 4).map (fun i => (s.tcsMem.getD (28+i) 0,s.tcsReady.getD (28+i) 0))

/-- The actual caller preservation premise established by the task checker
    protects both the saved return address and its readiness timestamp. -/
theorem savedLink_preserved {s u : NodeState E} (h : kernelValues u = kernelValues s) :
    let i := RegisterWindow.savedLink.toNat
    (u.tcsMem.getD i 0, u.tcsReady.getD i 0) = (s.tcsMem.getD i 0, s.tcsReady.getD i 0) := by
  exact congrArg (fun xs : List (Word × Nat) => xs.getD 2 (0,0)) h

structure ProtectedWindow where
  base : Nat := 0
  width : Nat := 0

def ProtectedWindow.intact (w : ProtectedWindow) (s u : NodeState E) :=
  (List.range w.width).all fun i =>
    let j := w.base+32+i
    s.tcsMem.getD j 0 == u.tcsMem.getD j 0 && s.tcsReady.getD j 0 == u.tcsReady.getD j 0

theorem ProtectedWindow.sound (w : ProtectedWindow) (s u : NodeState E) (ok : w.intact s u) :
    CallerFrame w.base w.width s u := by
  intro j lo hi
  let base := w.base+32
  have h := List.all_eq_true.mp ok (j.val-base) (List.mem_range.mpr (by dsimp [base]; omega))
  have idx : w.base+32+(j.val-base) = j.val := by dsimp [base]; omega
  simp only [idx,Bool.and_eq_true,beq_iff_eq] at h
  simpa [Vector.getD,Array.getD,j.isLt] using And.intro h.1.symm h.2.symm

def frameOK (s u : NodeState E) (n : Nat) :=
  (ProtectedWindow.mk s.stk.toNat n).intact s u

theorem frameChecked (s u : NodeState E) (n : Nat) (ok : frameOK s u n) :
    CallerFrame s.stk.toNat n s u := (ProtectedWindow.mk _ _).sound _ _ ok

/-- The destination class and caller window are independent of any
chosen entry contents. The separate execution below still checks RAW,
device preconditions and the actual physical frame. -/
def allocationAllowed (words : List Instr) (caller : ProtectedWindow) : Bool :=
  bodyAllowed words && words.all abiDest && caller.base+32+caller.width ≤ tcsCapacity

theorem allocationAllowed_iff :
    allocationAllowed ws caller ↔ bodyAllowed ws ∧
      (∀ i ∈ ws, abiDest i) ∧ caller.base+32+caller.width ≤ tcsCapacity := by
  simp [allocationAllowed,List.all_eq_true,and_assoc]

namespace Allocation
open RTMQ.Spec CoreDefs

private abbrev State (B : Type) := NodeState (CohExt B)
private def view (j : Fin 4096) (lock : Bool) (s : State B) :=
  (s.tcsMem[j],s.tcsReady[j],if lock then s.stk else 0)
variable {B : Type} {j : Fin 4096} {lock : Bool}
private theorem coded (s : State B) (m v rel) :
    Post (codedEvent s m v rel) (fun u => view j lock u = view j lock s) := by
  unfold codedEvent
  split
  · cases h : resumeAt s s.wallClock rel with
    | some u => exact post_pure _ _ (post_resume _ _ _ (fun x => view j lock x = view j lock s) rfl u h)
    | none => exact post_pure _ _ rfl
  · exact post_pure _ _ rfl

variable [BoardIO B]
private theorem put (s : State B) (a m v rel) :
    Post (Peripherals.put s a m v rel) (fun u => view j lock u = view j lock s) := by
  change Post (cohPut ..) _
  unfold cohPut
  simp only [bind_pure]
  repeat' first
    | exact post_pure _ _ rfl
    | apply coded
    | (apply post_ite <;> intro)
    | (apply post_bind <;> intro)

private theorem commit_view (s : State B) (a m v k rel)
    (hn : lock → a ≠ stkAddr) :
    Post (commit s a m v k rel) (fun u => view j lock u = view j lock s) := by
  unfold commit
  simp only [bind_pure]
  repeat' first
    | exact post_pure _ _ rfl
    | apply put
    | (apply post_resume; rfl)
    | (apply post_ite <;> intro)
    | (apply post_bind;intro; exact post_pure _ _ rfl)
  rename_i _ yes
  have no : lock = false := Bool.eq_false_iff.mpr fun h => hn h (eq_of_beq yes)
  rw [no]
  exact post_pure _ _ rfl

private theorem write (s : State B) (a f mask v rel)
    (hn : lock → a ≠ stkAddr) :
    Post (writeCsr s a f mask v rel) (fun p => view j lock p.1 = view j lock s) := by
  unfold writeCsr
  apply post_bind; intro k
  apply post_bind; intro
  apply post_ite <;> intro
  · exact post_pure _ _ rfl
  · repeat' first
      | (apply post_bind_from (h := commit_view (j := j) _ _ _ _ _ _ hn); intro u hu
         exact post_pure _ _ hu)
      | (apply post_ite <;> intro)
      | (apply post_bind <;> intro)

private theorem read (s : State B) (a) :
    Post (readCsr s a) (fun p => view j lock p.2 = view j lock s) := by
  unfold readCsr
  repeat' first | exact post_pure _ _ rfl | (apply post_bind <;> intro) | (apply post_ite <;> intro)

private theorem settle (s : State B) (w) :
    Post (Peripherals.settle s w) (fun u => view j lock u = view j lock s) := by
  change Post (settleTimer s w) _
  unfold settleTimer
  cases h : s.ext.deadline <;> dsimp only
  all_goals repeat' first
    | exact post_pure _ _ rfl
    | (apply post_resume; rfl)
    | (apply post_bind <;> intro)
    | (apply post_ite <;> intro)


private def safe (j : Fin 4096) (lock : Bool) (s : State B) :=
  28 ≤ j.val ∧ (j.val < 32 ∨ lock ∧ j.val < s.stk.toNat+32)

omit [BoardIO B] in
private theorem store (s : State B) (r : Reg) (v : Word)
    (ok : safe j lock s) (dest : r.toNat < 28 ∨ 32 ≤ r.toNat) :
    Post (writeTcs s r v) (fun u => view j lock u = view j lock s) := by
  intro u h
  unfold writeTcs at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i,idx,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have ne : i ≠ j.val := by
    unfold safe at ok
    rcases dest with l|r
    · rw [fixed_index _ (show _ < fixedGprLimit from Nat.lt_trans l (by decide))] at idx
      cases idx;omega
    · have := ((tcs_window_isolation s _ v 0 0 (by omega) r).1 true i idx).1
      omega
  simp [view,Vector.getElem_set!_ne j.isLt ne]

/-- Stack moves are legal for kernel preservation. The stronger caller
window guarantee additionally requires a fixed stack throughout. -/
def fixedStack : Instr → Bool
  | .chi a .. | .amk a .. | .clo a .. => a != stkAddr
  | _ => true

private theorem issued (s : State B) (i : Instr) (ok : safe j lock s)
    (dest : abiDest i) (fixed : lock → fixedStack i) :
    Post (issue s i) (fun p => view j lock p.1 = view j lock s) := by
  cases i
  case chi a hi =>
    unfold issue
    repeat' (apply post_bind <;> intro)
    apply post_pure
    by_cases hl : lock = true
    · have ne : a ≠ stkAddr := by simpa [fixedStack] using fixed hl
      simp only [view,stageHigh,hl,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,↓reduceIte]
    · simp [view,stageHigh,hl]
  case clo => exact write _ _ _ _ _ _ (by simpa [fixedStack] using fixed)
  case amk a m src f =>
    have hs : lock → a ≠ stkAddr := by simpa [fixedStack] using fixed
    by_cases hn : Instr.amk a m src f = .nop f
    · simp only [issue, beq_iff_eq.mpr hn, ↓reduceIte]; exact post_pure _ _ rfl
    · simp only [issue, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, ↓reduceIte]
      cases m <;> cases src <;> apply post_bind <;> intro mask
      all_goals repeat' first
        | exact write _ _ _ _ _ _ hs
        | (intro p hp; obtain ⟨⟨v,u⟩, hu,hp⟩ := Option.bind_eq_some_iff.mp hp
           exact (write (j := j) u _ _ _ _ _ hs p hp).trans (read _ _ _ hu))
        | (apply post_bind <;> intro)
  case csr r a =>
    intro p hp
    obtain ⟨⟨v,u⟩, hu, hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨w, hw, hp⟩ := Option.bind_eq_some_iff.mp hp
    cases hp
    have eq := read (j := j) (lock := lock) _ _ _ hu
    have valid : safe j lock u := by
      unfold safe at *
      rcases ok with ⟨l,h|⟨b,h⟩⟩
      · exact ⟨l,.inl h⟩
      have := congrArg (fun x => x.2.2) eq
      simp [view,b] at this
      exact ⟨l,.inr ⟨b,by rw [this];exact h⟩⟩
    simp [abiDest] at dest
    exact (store u r v valid dest.2 w hw).trans eq
  case sfs t => cases t <;> unfold issue <;> repeat' first | exact post_pure _ _ rfl | (apply post_bind <;> intro)
  all_goals simp [abiDest] at dest
  all_goals unfold issue
  all_goals repeat' first
    | exact post_pure _ _ rfl
    | (apply post_bind_from (h := store (j := j) (lock := lock) _ _ _ (by exact ok) dest.2); intro u hu; exact post_pure _ _ hu)
    | (apply post_bind <;> intro)


private theorem body {s u : State B} {ws : List Instr} (ok : safe j lock s)
    (dest : ∀ i ∈ ws, abiDest i) (fixed : lock → ∀ i ∈ ws, fixedStack i)
    (run : runBody s ws = some u) : view j lock u = view j lock s := by
  induction ws generalizing s with
  | nil => cases run;rfl
  | cons i xs ih =>
    change ((stepInstr s i).bind (runBody · xs)) = some u at run
    obtain ⟨t,h,tail⟩ := Option.bind_eq_some_iff.mp run
    unfold stepInstr stepLocal at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨v,b⟩,step,h⟩ := Option.bind_eq_some_iff.mp h
    have eq : view j lock t = view j lock s :=
      (settle (j := j) (lock := lock) (finish s v i b) true t h).trans
        (issued s i ok (dest i (by simp)) (fun h => fixed h i (by simp)) _ step)
    refine (ih ?_ (fun x mem => dest x (.tail _ mem))
      (fun h x mem => fixed h x (.tail _ mem)) tail).trans eq
    rcases ok with ⟨l,h|⟨b,h⟩⟩
    · exact ⟨l,.inl h⟩
    have := congrArg (fun x => x.2.2) eq
    simp [view,b] at this
    exact ⟨l,.inr ⟨b,by rw [this];exact h⟩⟩

/-- Independent of the argument values, dynamic stack adjustments,
device model and entry PC. No replay is needed to check kernel isolation. -/
theorem kernel {s u : NodeState (CohExt B)} (dest : ∀ i ∈ ws, abiDest i)
    (run : runBody s ws = some u) : kernelValues u = kernelValues s := by
  unfold kernelValues
  apply List.map_congr_left
  intro i mem
  have hi := List.mem_range.mp mem
  have h : 28+i < 4096 := by omega
  have eq := body (j := ⟨28+i,h⟩) (lock := false) ⟨Nat.le_add_right 28 i,.inl (by change 28+i < 32;omega)⟩ dest
    (by simp) run
  simpa [view,Vector.getD,h] using congrArg (fun p => (p.1,p.2.1)) eq

def isolated (ws : List Instr) (caller : ProtectedWindow) (base : Nat) : Bool :=
  allocationAllowed ws caller && ws.all fixedStack && caller.base+caller.width ≤ base

theorem caller {s u : NodeState (CohExt B)} {w : ProtectedWindow}
    (isolation : isolated ws w s.stk.toNat) (run : runBody s ws = some u) :
    CallerFrame w.base w.width s u := by
  simp only [isolated,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at isolation
  obtain ⟨⟨ok,fix⟩,apart⟩ := isolation
  intro j lo hi
  have eq := body (j := j) (lock := true) ⟨by omega,.inr ⟨rfl,by omega⟩⟩
    (allocationAllowed_iff.mp ok).2.1 (fun _ => fix) run
  exact ⟨(congrArg (fun p => p.1) eq),(congrArg (fun p => p.2.1) eq)⟩

end Allocation


/-- Extrinsic execution starts at PC zero. Hardware readiness, CSR semantics
    and data-dependent rejection are all checked by the frozen step. -/
def checkRegAlloc [BoardIO B] (words : List Instr) (entry : NodeState (CohExt B))
    (caller : ProtectedWindow := {}) : Option (NodeState (CohExt B)) := do
  guard (entry.pc == 0 && allocationAllowed words caller)
  let exit ← runBody entry words
  guard (caller.intact entry exit)
  return exit

theorem checkRegAlloc_iff [BoardIO B] {entry exit : NodeState (CohExt B)} :
    checkRegAlloc ws entry caller = some exit ↔
      entry.pc = 0 ∧ allocationAllowed ws caller ∧ runBody entry ws = some exit ∧
        kernelValues exit = kernelValues entry ∧ caller.intact entry exit := by
  simp [checkRegAlloc,guard,bind,Option.bind_eq_some_iff,and_assoc]
  intro _ ok run _
  exact Allocation.kernel (allocationAllowed_iff.mp ok).2.1 run

theorem checkRegAlloc_block_sound [BoardIO B] {entry exit : NodeState (CohExt B)}
    (ok : checkRegAlloc ws entry caller = some exit) :
    VerifiedBlock ws entry exit ∧ bodyAllowed ws = true ∧ ws.all abiDest = true ∧
      kernelValues exit = kernelValues entry ∧ CallerFrame caller.base caller.width entry exit := by
  obtain ⟨zero,allowed,exec,kernel,frame⟩ := checkRegAlloc_iff.mp ok
  obtain ⟨legal,dest,_⟩ := allocationAllowed_iff.mp allowed
  exact ⟨⟨zero,exec⟩,legal,List.all_eq_true.mpr dest,kernel,caller.sound _ _ frame⟩

/-- Apply the PC-zero certificate at the actual fetch address. The previous
    ICH address survives only when the block is empty. -/
def checkPlacedBody [BoardIO B] [PcBlindBoard B] (s : NodeState (CohExt B)) (ws : List Instr)
    (caller : ProtectedWindow := {}) :
    Option {u // runBody s ws = some u} := do
  let e := {s with pc := 0}
  if bounds : s.pc+ws.length ≤ ichCapacity ∧ ws.all Instr.pcIndependent then
    match h : checkRegAlloc ws e caller with
    | none => none
    | some x =>
      let cert := (checkRegAlloc_block_sound h).1
      return ⟨placedExit s.pc s.lastIchPc ws x,by
        have hr := cert.exec
        cases ws with
        | nil => cases hr; rfl
        | cons i xs =>
          change ((stepInstr e i).bind (runBody · xs)) = some x at hr
          obtain ⟨u,hu,tail⟩ := Option.bind_eq_some_iff.mp hr
          have hi := List.all_eq_true.mp bounds.2 i (by simp)
          have hb := bounds.1
          simp only [List.length_cons] at hb
          have eq : rebase s.pc (fun _ => s.lastIchPc) e = s := rfl
          have hpc := (body_step_pc e u i hi hu).1
          change u.pc = 1 at hpc
          have start := stepInstr_rebase e s.pc (fun _ => s.lastIchPc) i hi
            (by change s.pc+0 < _; omega)
          rw [eq,hu] at start
          change (stepInstr s i).bind _ = _
          rw [start]
          exact (runBody_shift_pc xs u x s.pc
            (fun j hj => List.all_eq_true.mp bounds.2 j (by simp [hj]))
            (by omega) tail).1⟩
  else none

theorem allocatedWindow_isolated (s u : NodeState E) (base width : Nat) (r : Reg) (v : Word)
    (apart : base + width ≤ s.stk.toNat) (localReg : 32 ≤ r.toNat)
    (store : writeTcs s r v = some u) : CallerFrame base width s u := by
  intro j _ hi
  exact (tcs_window_isolation s r v base width apart localReg).2 u store j (by omega)

end RTMQ.Lowering
