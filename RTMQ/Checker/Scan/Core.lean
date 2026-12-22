import RTMQ.Conversion.ProgramToMachine.BarrierExecution
import RTMQ.Conversion.ScheduleToMachine.Preparation
import RTMQ.Checker.Reentry
namespace RTMQ.Lowering.Scan
open RTMQ.Spec CoreDefs
abbrev State := Master.State
variable {s u z : State}

structure Ready (s : State) : Prop extends Straight.Ready s where
  base : s.stk = 192
  readable : s.stkReadReadyAt ≤ s.wallClock
  writable : s.stkWriteReadyAt ≤ s.wallClock
  clearRaw : ∀ i, i < 448 → s.tcsReady.getD i 0 ≤ s.wallClock

/-- Project away only transient staging, pipeline timestamps, and call link.
Scratch is immutable across a row. Both saved return registers live in TCS. -/
structure Data where
  mem : Vector Word 4096
  scratch : Vector Word 16384
  board : MasterState
  sent : List (Nat × Frame)
  frm : Frame

def view (s : State) : Data :=
  ⟨s.tcsMem,s.ext.scratch,s.ext.board,s.ext.sent,s.ext.frm⟩

def addr (r : Reg) : Nat := if r.toNat < 32 then r.toNat else 192+r.toNat
def Data.get (d : Data) (r : Reg) := d.mem.getD (addr r) 0
def Data.put (d : Data) (r : Reg) (v : Word) := {d with mem := d.mem.set! (addr r) v}

theorem Ready.index (h : Ready s) (r : Reg) (w : Bool) :
    tcsIndex s.toCoreState r w = some (addr r) := by
  have lt : 192+r.toNat < 4096 := by
    have le := r.isLt;omega
  cases w <;> simp +ground [addr,tcsIndex,h.base,guard,h.readable,h.writable,lt] <;> split <;> rfl

theorem Ready.read (h : Ready s) {r : Reg} (ok : 2 ≤ r.toNat) :
    readTcs s.toCoreState r = some ((view s).get r) := by
  have z : r ≠ 0#8 := by intro eq;subst r;contradiction
  have o : r ≠ 1#8 := by intro eq;subst r;contradiction
  have readable := h.clearRaw (addr r) (by have := r.isLt;unfold addr;split <;> omega)
  simp [readTcs,h.index,readable,guard,z,o,Data.get,view]

def Does (xs : List Instr) (dt : Nat) (d e : Data) :=
  ∀ s, Ready s → view s = d → s.pc + xs.length < ichCapacity →
    ∃ u, runBody s xs = some u ∧ Ready u ∧ view u = e ∧
      u.pc = s.pc + xs.length ∧ u.wallClock = s.wallClock + dt

variable {xs ys : List Instr} {dt du : Nat} {d e f : Data}

theorem Does.seq (a : Does xs dt d e) (b : Does ys du e f) :
    Does (xs ++ ys) (dt+du) d f := by
  intro s h start room
  rw [List.length_append] at room
  obtain ⟨u,x,q,r,hp,ht⟩ := a _ h start (by omega)
  obtain ⟨v,y,q',r',hp',ht'⟩ := b _ q r (by omega)
  refine ⟨v,?_,q',r',by rw [List.length_append];omega,by omega⟩
  unfold runBody at x ⊢
  rw [List.foldlM_append,x]
  exact y

theorem Ready.advance {n : Nat} {i : Nat} {t : Nat} {v : State} (h : Ready s)
    (r : Straight.Ready v) (base : v.stk = s.stk)
    (rd : v.stkReadReadyAt = s.stkReadReadyAt)
    (wr : v.stkWriteReadyAt = s.stkWriteReadyAt)
    (mem : v.tcsReady = s.tcsReady.set! i t)
    (time : v.wallClock = s.wallClock+n) (ok : t ≤ s.wallClock+n) : Ready v := by
  refine ⟨r,base.trans h.base,rd ▸ ?_,wr ▸ ?_,?_⟩
  · rw [time];exact Nat.le_trans h.readable (Nat.le_add_right ..)
  · rw [time];exact Nat.le_trans h.writable (Nat.le_add_right ..)
  intro j inWindow
  rw [time,mem]
  have l := Nat.le_trans (h.clearRaw j inWindow) (Nat.le_add_right _ n)
  by_cases hi : i < 4096
  · by_cases eq : i = j
    · subst j;rw [getD_written _ _ hi];exact ok
    · simpa [Vector.getD,Vector.set!,eq] using l
  simpa [Vector.getD,Vector.set!,Array.setIfInBounds,hi] using l

open Preparation

theorem alu (op : AluOp) (r a : Reg) (arg : RegOrImm8) {x y : Word}
    (dst : 2 ≤ r.toNat) (src : 2 ≤ a.toNat)
    (lhs : d.get a = x)
    (rhs : ∀ s, Ready s → view s = d → evalArg s.toCoreState arg = some y) :
    Does [.alu op r (.reg a) arg,.nop .next] 2 d (d.put r (aluValue op x y)) := by
  intro s h start room
  change s.pc+2 < _ at room
  have v := h.read src
  rw [start,lhs] at v
  have step := Exec.alu (dst := r) (w := fun _ => True) h.toQuiet (by omega)
    op (.reg a) arg (l := x) v (rhs s h start) dst (h.index r true) trivial
  have nop := Exec.nop (w := fun _ => True) step.ready (by change s.pc+2 < _;exact room)
  refine ⟨_,(step.append nop).steps,?_,?_,rfl,rfl⟩
  · exact h.advance (n := 2) (i := addr r) (t := s.wallClock+2)
      ⟨nop.ready,h.enabled,h.clear,rfl⟩ rfl rfl rfl rfl rfl (Nat.le_refl _)
  · rw [← start];rfl

theorem glo (r : Reg) (a : BitVec 20) (dst : 2 ≤ r.toNat) :
    Does [.glo r a,.nop .next] 2 d (d.put r (a.signExtend 32)) := by
  intro s h start room
  change s.pc+2 < _ at room
  let raw := {s with
    gloStaged := some r, tcsMem := s.tcsMem.set! (addr r) (a.signExtend 32),
    tcsReady := s.tcsReady.set! (addr r) (s.wallClock+2)}
  have step : issue s (.glo r a) = some (raw,false) := by
    have i : tcsIndex ({s with gloStaged := some r} : State).toCoreState r true =
        some (addr r) := h.index r true
    simp [issue,writeTcs,guard,dst,i,raw,tcsGap]
  let v := finish s raw (.glo r a) false
  have q : Quiet v := ⟨⟨rfl,h.aligned,rfl,by change s.pc+1 < _;omega⟩,h.idle⟩
  refine ⟨afterNop v,?_,?_,?_,rfl,rfl⟩
  · change (stepInstr s (.glo r a)).bind _ = _
    rw [step_of_issue h.toIssueReady step,settle_idle v q.idle,Option.bind_some]
    change (stepInstr v (.nop .next)).bind _ = _
    rw [nop_next_step v q.toIssueReady q.idle];rfl
  · exact h.advance (n := 2) (i := addr r) (t := s.wallClock+2)
      ⟨⟨⟨rfl,h.aligned,rfl,room⟩,h.idle⟩,h.enabled,by simp [v,raw,afterNop,finish,h.clear],rfl⟩
      rfl rfl rfl rfl rfl (Nat.le_refl _)
  · rw [← start];rfl

theorem Ready.next (h : Ready s) (q : Straight.Ready u) (clock : s.wallClock ≤ u.wallClock)
    (base : u.stk = s.stk) (rd : u.stkReadReadyAt = s.stkReadReadyAt)
    (wr : u.stkWriteReadyAt = s.stkWriteReadyAt) (raw : u.tcsReady = s.tcsReady) :
    Ready u := by
  exact ⟨q,base.trans h.base,rd ▸ Nat.le_trans h.readable clock,wr ▸ Nat.le_trans h.writable clock,
    fun i p => by rw [raw];exact Nat.le_trans (h.clearRaw i p) clock⟩

theorem Ready.ones (h : Ready s) : readTcs s.toCoreState 1 = some (-1) := by
  simp [readTcs,h.index,guard]

theorem Ready.select (h : Ready s) (a : CsrAddr) (n : Reg)
    (ok : a = scpAddr ∨ a = frmAddr) (room : s.pc+1 < ichCapacity) :
    let i := Instr.sfs a (.direct n)
    let u := finish s (Barrier.select s a n) i false
    stepInstr s i = some u ∧ Ready u := by
  let i := Instr.sfs a (.direct n)
  let u := finish s (Barrier.select s a n) i false
  refine ⟨?_,h.next (u := u) ⟨⟨⟨rfl,h.aligned,rfl,room⟩,h.idle⟩,h.enabled,
    by simp [u,finish,Barrier.select,h.clear],rfl⟩ (Nat.le_succ _) rfl rfl rfl rfl⟩
  exact Barrier.select_step s h.toQuiet a n ok rfl

def pointer (s : State) (w : Word) :=
  {s with
    gloStaged := none, chiStaged := none, ext.scp := s.ext.scp.set! 0 (w &&& 0xfffff),
    csrReady := (s.csrReady.set! scpAddr.toNat (s.wallClock+1+subfileReadGap)).set!
      scpAddr.toNat (s.wallClock+1+scratchReadGap)}

def seek (r : Reg) := Instr.amk scpAddr (.reg 1) (.reg r) .pause
theorem seek_issue (h : Ready s) (r : Reg) (read : readTcs s.toCoreState r = some w)
    (idx : bank s.toCoreState scpAddr = 0) (bound : w.toNat < 16384) :
    issue s (seek r) = some (pointer s w,false) := by
  have ones : readTcs s.toCoreState 1#8 = some (-1) := h.ones
  have key : bank s.toCoreState 14#8 = 0 := idx
  change (s.cursor.getD 14 0#8).toNat = 0 at key
  have full (x : Word) : x &&& 4294967295#32 = x := BitVec.and_allOnes
  simp +ground [seek,issue,ones,read,writeCsr,csrClass,csrValue,Peripherals.kind,
    Peripherals.get,cohGet,masked,commit,Peripherals.put,cohPut,guard,pointer,bank,key,full, -BitVec.toNat_and,bound]

theorem read_issue (h : Ready s) (dst : Reg) (ok : 2 ≤ dst.toNat)
    (idx : bank s.toCoreState scpAddr = 0)
    (sel : s.selectorReady.getD 14 0 ≤ s.wallClock)
    (csr : s.csrReady.getD 14 0 ≤ s.wallClock)
    (pos : s.ext.scp.getD 0 0 = w) (bound : w.toNat < 16384) :
    issue s (.csr dst scpAddr) =
      some ({s with
        gloStaged := none, tcsMem := s.tcsMem.set! (addr dst) s.ext.scratch[w.toNat],
        tcsReady := s.tcsReady.set! (addr dst) (s.wallClock+2)},false) := by
  have key : (s.cursor.getD 14 0#8).toNat = 0 := idx
  change s.ext.scp.getD 0 0#32 = w at pos
  have raw : max (s.selectorReady.getD 14 0) (s.csrReady.getD 14 0) ≤ s.wallClock := by omega
  have ix : tcsIndex ({s with gloStaged := none} : State).toCoreState dst true = some (addr dst) := h.index dst true
  simp +ground [issue,readCsr,csrValue,Peripherals.selector,BoardIO.selector,
    Peripherals.get,cohGet,Peripherals.onRead,BoardIO.onRead,guard,bank,key,raw,
    pos,bound,writeTcs,ix,ok]

theorem Ready.nop (h : Ready s) (room : s.pc+1 < ichCapacity) : Ready (afterNop s) :=
  h.next ⟨⟨⟨rfl,h.aligned,rfl,room⟩,h.idle⟩,h.enabled,h.clear,rfl⟩
    (Nat.le_succ _) rfl rfl rfl rfl

def fetch (dst src : Reg) : List Instr :=
  [.sfs scpAddr (.direct 0),seek src,.nop .next,.csr dst scpAddr,.nop .next]

theorem scratch (dst src : Reg) (ok : 2 ≤ dst.toNat) (valid : 2 ≤ src.toNat)
    (eq : d.get src = w) (bound : w.toNat < 16384) :
    Does (fetch dst src) 11 d (d.put dst d.scratch[w.toNat]) := by
  intro s h start room
  change s.pc+5 < _ at room
  let t := finish s (Barrier.select s scpAddr 0) (.sfs scpAddr (.direct 0)) false
  obtain ⟨one,qt⟩ := h.select scpAddr 0 (.inl rfl) (by omega)
  change Ready t at qt
  have read := qt.read valid
  rw [show view t = d from start,eq] at read
  have go := seek_issue qt src read (by simp +ground [t,finish,Barrier.select,bank,Vector.getD,Vector.set!]) bound
  let u := finish t (pointer t w) (seek src) false
  have qu : Ready u := h.next ⟨⟨⟨rfl,h.aligned,rfl,by change s.pc+2 < _;omega⟩,h.idle⟩,
    h.enabled,by simp [u,t,pointer,Barrier.select,finish,h.clear],rfl⟩
    (by change s.wallClock ≤ s.wallClock+8;omega) rfl rfl rfl rfl
  let v := afterNop u
  have qv : Ready v := qu.nop (by change s.pc+3 < _;omega)
  have mask : w &&& 1048575#32 = w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases p : i < 20
    · have one : (1048575#32).getLsbD i := by
        change (BitVec.ofNat 32 (2^20-1)).getLsbD i
        change Nat.testBit (2^20-1) i = true
        rw [Nat.testBit_two_pow_sub_one];simp [p]
      rw [BitVec.getLsbD_and,one,Bool.and_true]
    · have z : w.getLsbD i = false := Nat.testBit_lt_two_pow (by
        apply Nat.lt_of_lt_of_le bound
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 14 ≤ i by omega))
      rw [BitVec.getLsbD_and,z,Bool.false_and]
  have get := read_issue qv dst ok (w := w)
    (by simp +ground [v,u,t,afterNop,pointer,finish,Barrier.select,bank,Vector.getD,Vector.set!])
    (by simp +ground [v,u,t,afterNop,pointer,finish,Barrier.select,Vector.getD,Vector.set!,seek,Instr.flow])
    (by simp +ground [v,u,t,afterNop,pointer,finish,Barrier.select,Vector.getD,Vector.set!,seek,Instr.flow])
    (by simp [v,u,afterNop,pointer,finish,Vector.getD,Vector.set!,mask]) bound
  let z := finish v {v with
    gloStaged := none, tcsMem := v.tcsMem.set! (addr dst) v.ext.scratch[w.toNat],
    tcsReady := v.tcsReady.set! (addr dst) (v.wallClock+2)} (.csr dst scpAddr) false
  have qz : Quiet z := ⟨⟨rfl,h.aligned,rfl,by change s.pc+4 < _;omega⟩,h.idle⟩
  refine ⟨afterNop z,?_,?_,?_,rfl,rfl⟩
  · change (stepInstr s (.sfs scpAddr (.direct 0))).bind _ = _
    rw [one,Option.bind_some]
    change (stepInstr t (seek src)).bind _ = _
    rw [step_of_issue qt.toIssueReady go,settle_idle u qu.idle,Option.bind_some]
    change (stepInstr u (.nop .next)).bind _ = _
    rw [nop_next_step u qu.toIssueReady qu.idle,Option.bind_some]
    change (stepInstr v (.csr dst scpAddr)).bind _ = _
    rw [step_of_issue qv.toIssueReady get]
    change (Peripherals.settle z true).bind _ = _
    rw [settle_idle z qz.idle,Option.bind_some]
    change (stepInstr z (.nop .next)).bind _ = _
    rw [nop_next_step z qz.toIssueReady qz.idle];rfl
  · exact qv.advance (n := 2) (i := addr dst) (t := v.wallClock+2)
      ⟨⟨⟨rfl,h.aligned,rfl,room⟩,h.idle⟩,h.enabled,by simp [afterNop,z,finish,qv.clear],rfl⟩
      rfl rfl rfl rfl rfl (Nat.le_refl _)
  · rw [← start];rfl

end RTMQ.Lowering.Scan
