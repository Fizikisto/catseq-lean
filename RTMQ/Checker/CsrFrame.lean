import RTMQ.Checker.Call
import RTMQ.Checker.BoardState

namespace RTMQ.Lowering.CsrFrame
open RTMQ.Spec RTMQ.Lowering.CoreDefs
variable {E : Type} [Peripherals E]

/-- Writes include staging CHI and SFS. No read is classified as a write. -/
def target : Instr → Option CsrAddr
  | .amk a .. | .clo a .. | .chi a .. | .sfs a .. => some a
  | _ => none

def Forbidden (E : Type) [Peripherals E] (a : CsrAddr) :=
  a ≠ 0 ∧ ∀ s : NodeState E, csrClass s a = none ∨ csrClass s a = some .readOnly

theorem fixed (a : CsrAddr) (protectedAddr : a = faiAddr ∨ a = macAddr) :
    Forbidden E a := by
  rcases protectedAddr with rfl|rfl <;> exact ⟨by decide,fun _ => .inr rfl⟩

theorem backplane : Forbidden MasterExt bplAddr :=
  ⟨by decide,fun _ => .inl rfl⟩

theorem impossible {a : CsrAddr} (p : Forbidden E a) (s : NodeState E) (i : Instr)
    (writes : target i = some a) : issue s i = none := by
  have no (u : NodeState E) (f : Flow) (m : Option Word) (v : Word) :
      writeCsr u a f m v 0 = none := by
    rcases p.2 u with h|h <;> simp [writeCsr,h,guard]
  cases i <;> simp only [target,Option.some.injEq,reduceCtorEq] at writes <;>
    first | contradiction | subst_vars
  case clo => exact no _ _ _ _
  case amk a m src f =>
    have nz : (Instr.amk a m src f == .nop f) = false := by
      simp [Instr.nop];intro h;exact (p.1 h).elim
    cases m <;> cases src <;> simp only [issue,nz,Bool.false_eq_true,ite_false,
      bind,Option.bind_eq_none_iff,Option.bind_some,no]
    all_goals intros; trivial
  all_goals rcases p.2 s with h|h <;> simp [issue,h,guard]


theorem executed {a : CsrAddr} (p : Forbidden E a) {s u : NodeState E} {im : Array Word}
    {n j : Nat} (run : runImage im n s = some u) (before : j < n) :
    ∃ v i, runImage im j s = some v ∧ (im[v.pc]?.bind decode) = some i ∧ target i ≠ some a := by
  obtain ⟨k,eq⟩ : ∃ k, n = j + (k+1) := ⟨n-j-1,by omega⟩
  rw [eq,runImage_add] at run
  obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp run
  rw [runImage_eq_iter,Iter] at rest
  obtain ⟨w,hw,_⟩ := Option.bind_eq_some_iff.mp rest
  simp only [fetchStep,bind,Option.bind_eq_some_iff] at hw
  obtain ⟨_,_,word,atPC,i,hi,ok⟩ := hw
  refine ⟨v,i,hv,by rw [atPC];exact hi,?_⟩
  intro writes
  simp [stepInstr,stepLocal,impossible p v i writes] at ok

def clean (im : Array Word) (isMaster : Bool) :=
  im.all fun w => (decode w).any fun i =>
    target i != some faiAddr && target i != some macAddr &&
      (!isMaster || target i != some bplAddr)

/-- The dynamic property includes data-dependent paths. The static check
in the regressions additionally covers dead code in the linked image. -/
theorem master {s u : NodeState MasterExt} {im : Array Word}
    {n j : Nat} (run : runImage im n s = some u) (before : j < n) :
    ∃ v i, runImage im j s = some v ∧ (im[v.pc]?.bind decode) = some i ∧
      target i ≠ some faiAddr ∧ target i ≠ some macAddr ∧ target i ≠ some bplAddr := by
  obtain ⟨v,i,p,d,fai⟩ := executed (fixed _ (.inl rfl)) run before
  obtain ⟨x,k,q,l,mac⟩ := executed (fixed _ (.inr rfl)) run before
  obtain ⟨y,m,h,g,bpl⟩ := executed backplane run before
  rw [p] at q h
  cases q;cases h
  rw [d] at l g
  cases l;cases g
  exact ⟨v,i,p,d,fai,mac,bpl⟩

end RTMQ.Lowering.CsrFrame
