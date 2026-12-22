import RTMQ.Conversion.ScheduleToMachine.Literal

namespace RTMQ.Lowering.Preparation
open RTMQ.Spec RTMQ.IR CoreDefs Straight
variable {B : Type} [BoardIO B]

def registerOnly (i : Instr) : Bool :=
  match i with
  | .alu .. | .glo .. | .ghi .. => true
  | _ => i == .nop .next

/-- A straight stretch of core operations between control transfers.
The clobber set contains physical TCS indices, including stack offsets. -/
structure Exec (s u : State B) (code : List Instr) (writes : Nat → Prop) : Prop where
  localCode : ∀ i ∈ code, registerOnly i = true
  steps : runBody s code = some u
  ready : Quiet u
  pc : u.pc = s.pc + code.length
  clock : u.wallClock = s.wallClock + code.length
  ext : u.ext = s.ext
  mask : u.rsm = s.rsm
  pending : u.pendingResume = s.pendingResume
  clean : s.chiStaged = none → u.chiStaged = none
  stack : u.stk = s.stk
  read : u.stkReadReadyAt = s.stkReadReadyAt
  write : u.stkWriteReadyAt = s.stkWriteReadyAt
  link : u.lnk = s.lnk
  cursor : u.cursor = s.cursor
  csr : u.csrReady = s.csrReady
  selector : u.selectorReady = s.selectorReady
  keep : ∀ i : Nat, ¬writes i → u.tcsMem.getD i 0 = s.tcsMem.getD i 0 ∧
    u.tcsReady.getD i 0 = s.tcsReady.getD i 0

variable {s u v : State B} {xs ys : List Instr} {w z : Nat → Prop}

theorem Exec.nil (q : Quiet s) : Exec s s [] w :=
  ⟨by simp,rfl,q,by simp,by simp,rfl,rfl,rfl,id,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩

theorem Exec.append (a : Exec s u xs w) (b : Exec u v ys w) : Exec s v (xs ++ ys) w := by
  refine ⟨?_,?_,b.ready,by rw [b.pc,a.pc,List.length_append,Nat.add_assoc],
    by rw [b.clock,a.clock,List.length_append,Nat.add_assoc],b.ext.trans a.ext,b.mask.trans a.mask,
    b.pending.trans a.pending,b.clean ∘ a.clean,b.stack.trans a.stack,b.read.trans a.read,
    b.write.trans a.write,b.link.trans a.link,b.cursor.trans a.cursor,
    b.csr.trans a.csr,b.selector.trans a.selector,?_⟩
  · intro i h
    exact (List.mem_append.mp h).elim (a.localCode i) (b.localCode i)
  · unfold runBody
    rw [List.foldlM_append]
    have ha := a.steps
    unfold runBody at ha
    rw [ha]; exact b.steps
  · exact fun i h => ⟨(b.keep i h).1.trans (a.keep i h).1,(b.keep i h).2.trans (a.keep i h).2⟩

theorem Exec.widen (a : Exec s u xs w) (sub : ∀ i, w i → z i) : Exec s u xs z :=
  {a with keep := fun i h => a.keep i (mt (sub i) h)}

theorem Exec.nop (q : Quiet s) (room : s.pc+1 < ichCapacity) :
    Exec s (afterNop s) [.nop .next] w := by
  refine ⟨by intro i h; cases List.mem_singleton.mp h; rfl,?_,⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,rfl,rfl,rfl,rfl,rfl,
    fun _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  change (stepInstr s (.nop .next)).bind some = _
  rw [nop_next_step s q.toIssueReady q.idle]; rfl


theorem Exec.alu {dst : Reg} {i : Nat} (q : Quiet s) (room : s.pc+1 < ichCapacity)
    (a : AluOp) (x y : RegOrImm8) {l r}
    (left : evalArg s.toCoreState x = some l) (right : evalArg s.toCoreState y = some r)
    (valid : 2 ≤ dst.toNat) (addr : tcsIndex s.toCoreState dst true = some i) (owns : w i) :
    Exec s (stored s i (aluValue a l r)) [.alu a dst x y] w := by
  let raw := {s with
                  gloStaged := none, tcsMem := s.tcsMem.set! i (aluValue a l r),
                  tcsReady := s.tcsReady.set! i (s.wallClock+2)}
  have addr' : tcsIndex ({s with gloStaged := none} : State B).toCoreState dst true = some i := addr
  have doIt : issue s (.alu a dst x y) = some (raw,false) := by
    simp [issue,left,right,writeTcs,guard,valid,addr']
    rfl
  refine ⟨by intro i h; cases List.mem_singleton.mp h; rfl,?_,⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,rfl,rfl,rfl,rfl,rfl,id,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  · change (stepInstr s (.alu a dst x y)).bind some = _
    rw [step_of_issue q.toIssueReady doIt,settle_idle (finish s raw _ false) q.idle]
    simp +ground [raw,stored,advance,finish,Instr.flow]
  · intro j free
    have ne : i ≠ j := fun e => free (e ▸ owns)
    simp [stored,advance,Vector.getD,Vector.set!,ne]

theorem Exec.load (q : Quiet s) (r : Reg) (v : Word) (lo : 2 ≤ r.toNat)
    (hi : r.toNat < fixedGprLimit) (room : s.pc+2 < ichCapacity) (owns : w r.toNat) :
    Exec s (loaded s r v) (loadWord r v) w := by
  refine ⟨by simp [loadWord,registerOnly],load_quiet s q r v lo hi room,⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,
    rfl,rfl,rfl,rfl,?_,id,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  · simp +ground [loaded,finish,scratchSet,Instr.flow]
  · intro i h
    have ne : r.toNat ≠ i := fun e => h (e ▸ owns)
    simp [loaded,finish,scratchSet,Vector.getD,Vector.set!,ne]


/-- The physical word and its earliest read time are both part of the
caller frame. This permits a final copy immediately before a CALL. -/
def Cell (s : CoreState) (i : Nat) (a : Word) (byTime : Nat) :=
  s.tcsMem.getD i 0 = a ∧ s.tcsReady.getD i 0 ≤ byTime

theorem Cell.read {s : CoreState} {r : Reg} {a i}
    (h : Cell s i a s.wallClock) (lo : 2 ≤ r.toNat) (idx : tcsIndex s r false = some i) :
    readTcs s r = some a := by
  have nz : r ≠ 0#8 := by rintro rfl; contradiction
  have no : r ≠ 1#8 := by rintro rfl; contradiction
  simp [readTcs,idx,h.2,guard,nz,no]
  exact h.1

theorem Cell.fixed {s : CoreState} {r : Reg} {a}
    (h : Cell s r.toNat a s.wallClock) (lo : 2 ≤ r.toNat) (hi : r.toNat < fixedGprLimit) :
    readTcs s r = some a :=
  h.read lo (by simp [tcsIndex,hi])

theorem Exec.preserve (a : Exec s u xs w) {i v t d} (h : Cell s.toCoreState i v t)
    (other : ¬w i) (later : t ≤ d) : Cell u.toCoreState i v d := by
  obtain ⟨left,right⟩ := a.keep i other
  exact ⟨left.trans h.1,by rw [right]; exact Nat.le_trans h.2 later⟩

omit [BoardIO B] in
theorem stored_cell {s : State B} {i : Nat} {v : Word} (small : i < 4096) :
    Cell (stored s i v).toCoreState i v (s.wallClock+2) :=
  ⟨getD_written _ _ small _ _,Nat.le_of_eq (getD_written _ _ small _ _)⟩

omit [BoardIO B] in
theorem loaded_cell {s : State B} {r : Reg} {v : Word} :
    Cell (loaded s r v).toCoreState r.toNat v (s.wallClock+3) := by
  have small : r.toNat < 4096 := Nat.lt_trans r.isLt (by decide)
  exact ⟨getD_written _ _ small _ _,Nat.le_of_eq (getD_written _ _ small _ _)⟩

end RTMQ.Lowering.Preparation
