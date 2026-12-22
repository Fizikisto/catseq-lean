import RTMQ.Machine.SpecLemmas
import RTMQ.Machine.Words

namespace RTMQ.Lowering
open RTMQ.Spec CoreDefs

theorem window_index (s : CoreState) (r : Reg) (w : Bool) (hr : fixedGprLimit ≤ r.toNat) :
    tcsIndex s r w = (do
      guard (s.wallClock ≥ (if w then s.stkWriteReadyAt else s.stkReadReadyAt))
      guard (s.stk.toNat+r.toNat < tcsCapacity)
      return s.stk.toNat+r.toNat) := by simp [tcsIndex,Nat.not_lt.mpr hr]

theorem tcs_window_isolation (s : NodeState E) (r : Reg) (v : Word) (base F : Nat)
    (stk : base+F ≤ s.stk.toNat) (hr : fixedGprLimit ≤ r.toNat) :
    (∀ w i, tcsIndex s.toCoreState r w = some i →
      i = s.stk.toNat+r.toNat ∧ base+F+32 ≤ i ∧ i < tcsCapacity) ∧
    (∀ u, writeTcs s r v = some u → ∀ j : Fin 4096, j.val < base+F+32 →
      u.tcsMem[j] = s.tcsMem[j] ∧ u.tcsReady[j] = s.tcsReady[j]) := by
  change 32 ≤ r.toNat at hr
  have idx : ∀ w i, tcsIndex s.toCoreState r w = some i →
      i = s.stk.toNat+r.toNat ∧ base+F+32 ≤ i ∧ i < tcsCapacity := by
    intro w i h
    rw [window_index _ _ _ hr] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,bound,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [guard] at bound
    exact ⟨rfl,by omega,bound⟩
  refine ⟨idx,?_⟩
  intro u hu j hj
  unfold writeTcs at hu
  obtain ⟨_,_,hu⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨i,hi,hu⟩ := Option.bind_eq_some_iff.mp hu
  cases hu
  have lower := (idx true i hi).2.1
  simp [Vector.getElem_set!_ne j.isLt (show i ≠ j.val by omega)]

structure Quiet [BoardIO B] (s : NodeState (CohExt B)) : Prop extends IssueReady s where
  idle : s.ext.deadline = none

private theorem quiet_step [BoardIO B] {s u : NodeState (CohExt B)} {i j} (q : Quiet s)
    (hi : issue s i = some (u,j)) (idle : u.ext.deadline = none)
    (safe : (i.flow == .hold && s.pendingResume) = false := by rfl) :
    stepInstr s i = some (finish s u i j) := by
  rw [step_of_issue q.toIssueReady hi safe]
  exact settle_idle (finish s u i j) idle true

def jumpState (s : NodeState E) (dest : Nat) : NodeState E :=
  {s with
    pc := dest, lastIchPc := s.pc, lnk := BitVec.ofNat 32 (s.pc+1), chiStaged := none, gloStaged := none,
    csrReady := s.csrReady.set! ptrAddr.toNat (s.wallClock+1+csrGap),
    holdAt := none, wallClock := s.wallClock+10, fetchAt := s.wallClock+10}

def highForPtr (s : NodeState E) : BitVec 12 :=
  match s.chiStaged with
  | some (dest,h) => if dest == ptrAddr then h else 0
  | none => 0

theorem call_step [BoardIO B] (s : NodeState (CohExt B)) (fn : BitVec 20) (q : Quiet s)
    (high : highForPtr s = 0) (target : fn.toNat < ichCapacity) :
    stepInstr s (.clo ptrAddr fn .pause) = some (jumpState s fn.toNat) := by
  let raw := {s with
    pc := fn.toNat, lnk := BitVec.ofNat 32 (s.pc+1), chiStaged := none, gloStaged := none,
    csrReady := s.csrReady.set! ptrAddr.toNat (s.wallClock+1+csrGap)}
  have word : (0#12 ++ fn).toNat = fn.toNat := by rw [BitVec.toNat_append]; simp
  have hi : issue s (.clo ptrAddr fn .pause) = some (raw,true) := by
    unfold issue
    change writeCsr _ _ _ _ (highForPtr s ++ fn) _ = _
    rw [high]
    change fn.toNat < 131072 at target
    simp +ground [writeCsr,csrClass,commit,guard,word,target,raw,csrGap]
  simpa +ground [finish,raw,jumpState,Instr.flow] using quiet_step q hi q.idle

def linkReadable [BoardIO B] (s : NodeState (CohExt B)) :=
  max (s.selectorReady.getD (Peripherals.selector s.ext lnkAddr).toNat 0)
      (s.csrReady.getD lnkAddr.toNat 0) ≤ s.wallClock

private theorem read_link [BoardIO B] (s : NodeState (CohExt B)) (h : linkReadable s) :
    readCsr s lnkAddr = some (s.lnk,s) := by
  simp +ground [readCsr,csrValue,guard,linkReadable] at h ⊢
  simp [h]

theorem ret_link_step [BoardIO B] (s : NodeState (CohExt B)) (q : Quiet s)
    (h : linkReadable s) (target : s.lnk.toNat < ichCapacity) :
    stepInstr s (.amk ptrAddr numericAssign (.csr lnkAddr) .pause) = some (jumpState s s.lnk.toNat) := by
  let raw := {s with
    pc := s.lnk.toNat, lnk := BitVec.ofNat 32 (s.pc+1), chiStaged := none, gloStaged := none,
    csrReady := s.csrReady.set! ptrAddr.toNat (s.wallClock+1+csrGap)}
  have hi : issue s (.amk ptrAddr numericAssign (.csr lnkAddr) .pause) = some (raw,true) := by
    have hl := read_link {s with gloStaged := none, chiStaged := none} (show linkReadable _ from h)
    change s.lnk.toNat < 131072 at target
    change ((readCsr _ lnkAddr).bind _) = _
    rw [hl]
    simp +ground [xpVal,writeCsr,csrClass,commit,guard,target,raw,csrGap]
  simpa +ground [finish,raw,jumpState,Instr.flow] using quiet_step q hi q.idle

theorem leaf_call_ret_sound [BoardIO B] (s : NodeState (CohExt B)) (fn : BitVec 20)
    (body : NodeState (CohExt B) → Option (NodeState (CohExt B))) (k : Nat)
    (q : Quiet s) (high : highForPtr s = 0) (target : fn.toNat < ichCapacity)
    (ret : s.pc+1 < ichCapacity) (u : NodeState (CohExt B))
    (run : body (jumpState s fn.toNat) = some u) (uq : Quiet u) (readable : linkReadable u)
    (link : u.lnk = (jumpState s fn.toNat).lnk) (stack : u.stk = s.stk)
    (time : u.wallClock = (jumpState s fn.toNat).wallClock+k) :
    ∃ out, ((stepInstr s (.clo ptrAddr fn .pause)).bind body).bind
      (stepInstr · (.amk ptrAddr numericAssign (.csr lnkAddr) .pause)) = some out ∧
      out.pc = s.pc+1 ∧ out.stk = s.stk ∧ out.wallClock = s.wallClock + (20+k) := by
  have addr : u.lnk.toNat = s.pc+1 := by
    rw [link]
    change (s.pc+1) % 2^32 = _
    change s.pc+1 < 131072 at ret
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨jumpState u u.lnk.toNat,?_,addr,stack,?_⟩
  · rw [call_step s fn q high target,Option.bind_some,run,Option.bind_some,
      ret_link_step u uq readable (addr ▸ ret)]
  · change u.wallClock+10 = _
    change u.wallClock = s.wallClock+10+k at time
    omega

end RTMQ.Lowering

namespace RTMQ.Lowering
open RTMQ.Spec CoreDefs

/-- One ordinary issue slot, with all data effects supplied by the opcode. -/
def advance (s : NodeState E) : NodeState E :=
  {s with
    pc := s.pc+1, lastIchPc := s.pc, wallClock := s.wallClock+1, fetchAt := s.wallClock+1,
    holdAt := none, gloStaged := none}

def stored (s : NodeState E) (i : Nat) (v : Word) : NodeState E :=
  advance {s with
    tcsMem := s.tcsMem.set! i v, tcsReady := s.tcsReady.set! i (s.wallClock+2)}

theorem getD_written (xs : Vector α n) (i : Nat) (hi : i < n) (v d : α) :
    (xs.set! i v).getD i d = v := by
  change (xs.set! i v).toArray.getD i d = _
  rw [Array.getD_eq_getD_getElem?]
  rw [Vector.getElem?_toArray]
  rw [Vector.getElem?_set!]
  simp [hi]

def operands (s : NodeState E) (a b : Word) : NodeState E :=
  advance {s with op0 := a, op1 := b, mulReadyAt := s.wallClock+8, divReadyAt := s.wallClock+36}

theorem opl_step [BoardIO B] (s : NodeState (CohExt B)) (q : Quiet s) (r0 r1 : Reg)
    (a b : Word) (h₀ : readTcs s.toCoreState r0 = some a)
    (h₁ : readTcs s.toCoreState r1 = some b) :
    stepInstr s (.opl r0 (.reg r1)) = some (operands s a b) := by
  let raw := {s with
    gloStaged := none, op0 := a, op1 := b, mulReadyAt := s.wallClock+1+mulGap,
    divReadyAt := s.wallClock+1+divGap}
  have hi : issue s (.opl r0 (.reg r1)) = some (raw,false) := by simp [issue,evalArg,h₀,h₁,raw]
  simpa +ground [finish,raw,advance,operands,Instr.flow,Nat.add_assoc] using quiet_step q hi q.idle

def pipelineValue (op : MulDivOp) (a b : Word) : Word :=
  match op with
  | .plo => BitVec.ofNat 32 (a.toNat*b.toNat % 2^32)
  | .phi => BitVec.ofNat 32 (a.toNat*b.toNat / 2^32)
  | .div => a / b
  | .mod => a % b

def usesDivision : MulDivOp → Bool
  | .div | .mod => true
  | _ => false

/-- The intervening schedule can freely touch other resources while these
    four pipeline fields retain the OPL values. -/
theorem mul_div_pipeline_sound [BoardIO B] (s u : NodeState (CohExt B)) (q : Quiet s)
    (r0 r1 dst : Reg) (a b : Word) (op : MulDivOp) (uq : Quiet u)
    (h₀ : readTcs s.toCoreState r0 = some a) (h₁ : readTcs s.toCoreState r1 = some b)
    (args : u.op0 = a ∧ u.op1 = b)
    (pipe : u.mulReadyAt = (operands s a b).mulReadyAt ∧ u.divReadyAt = (operands s a b).divReadyAt)
    (gap : s.wallClock+1+(if usesDivision op then 35 else 7) ≤ u.wallClock)
    (nz : usesDivision op = true → b ≠ 0)
    (writable : 2 ≤ dst.toNat) (physical : tcsIndex u.toCoreState dst true = some j) :
    stepInstr s (.opl r0 (.reg r1)) = some (operands s a b) ∧
    stepInstr u (.mulDiv op dst) = some (stored u j (pipelineValue op a b)) := by
  refine ⟨opl_step s q _ _ _ _ h₀ h₁,?_⟩
  have hv : result u.toCoreState op = some (pipelineValue op a b) := by
    obtain ⟨hm,hd⟩ := pipe
    change u.mulReadyAt = s.wallClock+8 at hm
    change u.divReadyAt = s.wallClock+36 at hd
    cases op <;> simp only [usesDivision,Bool.false_eq_true,↓reduceIte] at gap nz
    all_goals simp +ground [result,pipelineValue,args.1,args.2,guard,hm,hd,gap,
      show s.wallClock+1+7 = s.wallClock+8 by omega,
      show s.wallClock+1+35 = s.wallClock+36 by omega] at *
    all_goals first | rfl | (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]) | simp_all
  let raw := {u with
    gloStaged := none, tcsMem := u.tcsMem.set! j (pipelineValue op a b),
    tcsReady := u.tcsReady.set! j (u.wallClock+1+tcsGap)}
  have hi : issue u (.mulDiv op dst) = some (raw,false) := by
    have phys : tcsIndex ({u with gloStaged := none} : NodeState _).toCoreState dst true = some j := physical
    simp [issue,hv,writeTcs,writable,phys,guard,raw]
  simpa +ground [finish,raw,stored,advance,Instr.flow] using quiet_step uq hi uq.idle

def adjust (f : BitVec 8) := Instr.amk stkAddr numericAdd (.imm f) .next

def adjusted (s : NodeState E) (f : BitVec 8) :=
  advance {s with
    stk := s.stk + f.signExtend 32, chiStaged := none,
    stkWriteReadyAt := s.wallClock+2, stkReadReadyAt := s.wallClock+5,
    csrReady := s.csrReady.set! stkAddr.toNat (s.wallClock+1+csrGap)}

theorem adjust_step [BoardIO B] (s : NodeState (CohExt B)) (q : Quiet s) (f : BitVec 8) :
    stepInstr s (adjust f) = some (adjusted s f) := by
  let raw := {s with
    stk := s.stk + f.signExtend 32, chiStaged := none, gloStaged := none,
    stkWriteReadyAt := s.wallClock+1+stkWriteGap, stkReadReadyAt := s.wallClock+1+stkReadGap,
    csrReady := s.csrReady.set! stkAddr.toNat (s.wallClock+1+csrGap)}
  have hi : issue s (adjust f) = some (raw,false) := by
    change (do
      let old ← csrValue ({s with gloStaged := none, chiStaged := none} : NodeState _) stkAddr false
      let u ← commit ({s with gloStaged := none, chiStaged := none} : NodeState _) stkAddr 3
        (old + f.signExtend 32) .numeric 0
      return (u,false)) = _
    rfl
  simpa +ground [finish,raw,adjusted,advance,adjust,Instr.flow,Nat.add_assoc] using quiet_step q hi q.idle

def saveLink := Instr.csr 32 lnkAddr
def copyLink := Instr.alu .bor IR.CallABI.savedReturn (.reg 32) (.imm 0)
def returnReg := Instr.amk ptrAddr numericAssign (.reg IR.CallABI.savedReturn) .pause

theorem save_step [BoardIO B] (s : NodeState (CohExt B)) (q : Quiet s) (h : linkReadable s)
    (ready : s.stkWriteReadyAt ≤ s.wallClock) (room : s.stk.toNat+32 < 4096) :
    stepInstr s saveLink = some (stored s (s.stk.toNat+32) s.lnk) := by
  let raw := {s with
    gloStaged := none, tcsMem := s.tcsMem.set! (s.stk.toNat+32) s.lnk,
    tcsReady := s.tcsReady.set! (s.stk.toNat+32) (s.wallClock+2)}
  have hl := read_link {s with gloStaged := none} (show linkReadable _ from h)
  have hi : issue s saveLink = some (raw,false) := by
    change ((readCsr _ lnkAddr).bind _) = _
    rw [hl]
    simp +ground [writeTcs,tcsIndex,guard,ready,room,raw]
  simpa +ground [finish,raw,stored,advance,saveLink,Instr.flow] using quiet_step q hi q.idle

theorem copy_step [BoardIO B] (s : NodeState (CohExt B)) (q : Quiet s)
    (ready : s.stkReadReadyAt ≤ s.wallClock) (room : s.stk.toNat+32 < 4096)
    (data : s.tcsReady.getD (s.stk.toNat+32) 0 ≤ s.wallClock) :
    stepInstr s copyLink = some (stored s 5 (s.tcsMem.getD (s.stk.toNat+32) 0)) := by
  let raw := {s with
    gloStaged := none, tcsMem := s.tcsMem.set! 5 (s.tcsMem.getD (s.stk.toNat+32) 0),
    tcsReady := s.tcsReady.set! 5 (s.wallClock+2)}
  have hi : issue s copyLink = some (raw,false) := by
    simp +ground [issue,copyLink,evalArg,aluValue,readTcs,writeTcs,tcsIndex,guard,room,ready,data,raw]
  simpa +ground [finish,raw,stored,advance,copyLink,Instr.flow] using quiet_step q hi q.idle

theorem ret_reg_step [BoardIO B] (s : NodeState (CohExt B)) (q : Quiet s)
    (ready : s.tcsReady.getD 5 0 ≤ s.wallClock) (target : (s.tcsMem.getD 5 0).toNat < ichCapacity) :
    stepInstr s returnReg = some (jumpState s (s.tcsMem.getD 5 0).toNat) := by
  let raw := {s with
    pc := (s.tcsMem.getD 5 0).toNat, lnk := BitVec.ofNat 32 (s.pc+1), chiStaged := none, gloStaged := none,
    csrReady := s.csrReady.set! ptrAddr.toNat (s.wallClock+1+csrGap)}
  have hi : issue s returnReg = some (raw,true) := by
    change (s.tcsMem.getD 5 0#32).toNat < 131072 at target
    change ((readTcs s.toCoreState 5).bind _) = _
    simp +ground [readTcs,tcsIndex,guard,ready,writeCsr,csrClass,commit,target,raw]
  simpa +ground [finish,raw,jumpState,returnReg,Instr.flow] using quiet_step q hi q.idle

end RTMQ.Lowering

namespace RTMQ.Lowering
open RTMQ.Spec

def CallerFrame (stk F : Nat) (s u : NodeState E) :=
  ∀ j : Fin 4096, stk+32 ≤ j.val → j.val < stk+32+F →
    u.tcsMem[j] = s.tcsMem[j] ∧ u.tcsReady[j] = s.tcsReady[j]

private theorem stored_frame (s : NodeState E) (i : Nat) (v : Word) (stk F : Nat)
    (outside : ∀ j : Fin 4096, stk+32 ≤ j.val → j.val < stk+32+F → i ≠ j.val) :
    CallerFrame stk F s (stored s i v) := by
  intro j lo hi
  simp [stored,advance,Vector.getElem_set!_ne j.isLt (outside j lo hi)]

private theorem frame_trans (a : CallerFrame stk F s u) (b : CallerFrame stk F u v) :
    CallerFrame stk F s v := by
  intro j lo hi
  exact ⟨(b j lo hi).1.trans (a j lo hi).1,(b j lo hi).2.trans (a j lo hi).2⟩

theorem positive_frame (f : BitVec 8) (small : f.toNat ≤ 127) :
    (f.signExtend 32).toNat = f.toNat := by
  rw [BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth]
  simp [show ¬ 2^(8-1) ≤ f.toNat by omega, Nat.mod_eq_of_lt (show f.toNat < 2^32 by omega)]

theorem signed_pop (f : BitVec 8) (small : f.toNat ≤ 127) :
    (-f).signExtend 32 = -(f.signExtend 32) := by
  have h : f ≠ 128#8 := by intro eq; subst f; contradiction
  exact BitVec.signExtend_neg_of_ne_intMin f h

def epilogWords (f : BitVec 8) := [copyLink, adjust (-f), returnReg]
end RTMQ.Lowering

namespace RTMQ.Lowering
open RTMQ.Spec

theorem epilog_sound [BoardIO B] (s : NodeState (CohExt B)) (f : BitVec 8)
    (stk₀ addr : Word) (small : f.toNat ≤ 127) (q : Quiet s)
    (code : s.pc+2 < ichCapacity) (stk : s.stk = stk₀ + f.signExtend 32)
    (room : s.stk.toNat+32 < 4096) (ready : s.stkReadReadyAt ≤ s.wallClock)
    (data : s.tcsReady.getD (s.stk.toNat+32) 0 ≤ s.wallClock)
    (saved : s.tcsMem.getD (s.stk.toNat+32) 0 = addr) (target : addr.toNat < ichCapacity) :
    ∃ out, runBody s (epilogWords f) = some out ∧ out.pc = addr.toNat ∧ out.stk = stk₀ ∧
      out.wallClock = s.wallClock+12 ∧ out.fetchAt = out.wallClock ∧
      out.stkWriteReadyAt ≤ out.wallClock ∧ out.stkReadReadyAt ≤ out.wallClock ∧
      CallerFrame stk₀.toNat f.toNat s out := by
  let a := stored s 5 addr
  let b := adjusted a (-f)
  have copy : stepInstr s copyLink = some a := by
    simpa only [a,saved] using copy_step s q ready room data
  have qa : Quiet a := ⟨⟨rfl,q.aligned,rfl,by change s.pc+1 < _; omega⟩,q.idle⟩
  have pop := adjust_step a qa (-f)
  have qb : Quiet b := ⟨⟨rfl,q.aligned,rfl,code⟩,q.idle⟩
  have rest : b.stk = stk₀ := by
    change s.stk + (-f).signExtend 32 = stk₀
    rw [stk,signed_pop _ small,BitVec.add_neg_eq_sub,BitVec.add_sub_cancel]
  have mem : b.tcsMem.getD 5 0 = addr := getD_written s.tcsMem 5 (by decide) addr 0
  have rdy : b.tcsReady.getD 5 0 ≤ b.wallClock := by
    change (s.tcsReady.set! 5 (s.wallClock+2)).getD 5 0 ≤ s.wallClock+1+1
    rw [getD_written _ _ (by decide)]; omega
  have ret := ret_reg_step b qb rdy (mem ▸ target)
  rw [mem] at ret
  refine ⟨jumpState b addr.toNat,?_,rfl,rest,rfl,rfl,?_,?_,?_⟩
  · change ((stepInstr s copyLink).bind (fun a => (stepInstr a (adjust (-f))).bind
      (fun b => (stepInstr b returnReg).bind some))) = _
    change stepInstr a (adjust (-f)) = some b at pop
    simp [copy,pop,ret]
  · change s.wallClock+1+2 ≤ s.wallClock+12; omega
  · change s.wallClock+1+5 ≤ s.wallClock+12; omega
  · exact stored_frame s 5 addr _ _ (by intros; omega)

/-- The one issue slot between the two prologue operations may perform useful
    fixed-register work. The slot certificate records only its ABI effects. -/
structure PrologSlot [BoardIO B] (start : NodeState (CohExt B)) (f : BitVec 8)
    (i : Instr) (u : NodeState (CohExt B)) : Prop where
  step : stepInstr (adjusted start f) i = some u
  quiet : Quiet u
  clock : u.wallClock = start.wallClock+2
  pc : u.pc = start.pc+2
  stack : u.stk = (adjusted start f).stk
  link : u.lnk = start.lnk
  writeReady : u.stkWriteReadyAt = start.wallClock+2
  readReady : u.stkReadReadyAt = start.wallClock+5
  readable : linkReadable u
  frame : CallerFrame start.stk.toNat f.toNat start u

theorem PrologSlot.nop [BoardIO B] (s : NodeState (CohExt B)) (f : BitVec 8)
    (q : Quiet s) (room : s.pc+2 < ichCapacity)
    (link : linkReadable (afterNop (adjusted s f))) :
    PrologSlot s f (.nop .next) (afterNop (adjusted s f)) := by
  have ready : IssueReady (adjusted s f) := ⟨rfl,q.aligned,rfl,by change s.pc+1 < _; omega⟩
  exact ⟨nop_next_step _ ready q.idle,⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,link,fun _ _ _ => ⟨rfl,rfl⟩⟩

def prologWords (f : BitVec 8) (slot : Instr) := [adjust f,slot,saveLink]

theorem prolog_sound [BoardIO B] (s u : NodeState (CohExt B)) (f : BitVec 8) (i : Instr)
    (q : Quiet s) (slot : PrologSlot s f i u) (small : f.toNat ≤ 127)
    (room : s.stk.toNat+f.toNat+32 < 4096) :
    let idx := s.stk.toNat+f.toNat+32
    let v := stored u idx s.lnk
    runBody s (prologWords f i) = some v ∧ v.wallClock = s.wallClock+3 ∧
      v.pc = s.pc+3 ∧ v.stk = s.stk+f.signExtend 32 ∧ v.stkReadReadyAt = s.wallClock+5 ∧
      v.tcsReady.getD idx 0 = s.wallClock+4 ∧ v.tcsMem.getD idx 0 = s.lnk ∧
      CallerFrame s.stk.toNat f.toNat s v := by
  dsimp only
  have index : u.stk.toNat = s.stk.toNat+f.toNat := by
    rw [slot.stack]
    change (s.stk + f.signExtend 32).toNat = _
    rw [BitVec.toNat_add,positive_frame _ small,Nat.mod_eq_of_lt (by omega)]
  have save := save_step u slot.quiet (slot.readable) (by rw [slot.writeReady,slot.clock]; omega)
    (by omega)
  rw [index,slot.link] at save
  refine ⟨?_,?_,?_,slot.stack,slot.readReady,?_,getD_written _ _ room _ _,?_⟩
  · change ((stepInstr s (adjust f)).bind (fun a => (stepInstr a i).bind
      (fun b => (stepInstr b saveLink).bind some))) = _
    simp [adjust_step s q f,slot.step,save]
  · change u.wallClock+1 = _; rw [slot.clock]
  · change u.pc+1 = _; rw [slot.pc]
  · change (u.tcsReady.set! _ _).getD _ 0 = _
    rw [getD_written _ _ room,slot.clock]
  · exact frame_trans slot.frame (stored_frame _ _ _ _ _ (by intros; omega))

theorem windowed_prolog_epilog_sound [BoardIO B] (s : NodeState (CohExt B)) (fn : BitVec 20)
    (f : BitVec 8) (i : Instr) (slotEnd bodyEnd : NodeState (CohExt B))
    (body : NodeState (CohExt B) → Option (NodeState (CohExt B))) (k : Nat)
    (q : Quiet s) (high : highForPtr s = 0) (target : fn.toNat < ichCapacity)
    (ret : s.pc+1 < ichCapacity) (_positive : 0 < f.toNat) (small : f.toNat ≤ 127)
    (room : s.stk.toNat+f.toNat+32 < 4096)
    (slot : PrologSlot (jumpState s fn.toNat) f i slotEnd)
    (bodySpec : let saved := stored slotEnd (s.stk.toNat+f.toNat+32) (BitVec.ofNat 32 (s.pc+1))
      body saved = some bodyEnd ∧ bodyEnd.wallClock = saved.wallClock+k ∧
      bodyEnd.stk = saved.stk ∧ bodyEnd.tcsMem.getD (s.stk.toNat+f.toNat+32) 0 =
        saved.tcsMem.getD (s.stk.toNat+f.toNat+32) 0 ∧ CallerFrame s.stk.toNat f.toNat saved bodyEnd)
    (uq : Quiet bodyEnd) (code : bodyEnd.pc+2 < ichCapacity)
    (ready : bodyEnd.stkReadReadyAt ≤ bodyEnd.wallClock)
    (data : bodyEnd.tcsReady.getD (s.stk.toNat+f.toNat+32) 0 ≤ bodyEnd.wallClock) :
    ∃ out, ((((stepInstr s (.clo ptrAddr fn .pause)).bind (runBody · (prologWords f i))).bind body).bind
      (runBody · (epilogWords f))) = some out ∧ out.pc = s.pc+1 ∧ out.stk = s.stk ∧
      out.wallClock = s.wallClock+(25+k) ∧ out.fetchAt = out.wallClock ∧
      out.stkWriteReadyAt ≤ out.wallClock ∧ out.stkReadReadyAt ≤ out.wallClock ∧
      CallerFrame s.stk.toNat f.toNat s out := by
  let call := jumpState s fn.toNat
  have cq : Quiet call := ⟨⟨rfl,q.aligned,rfl,target⟩,q.idle⟩
  have pro := prolog_sound call slotEnd f i cq slot small room
  obtain ⟨run,hclock,_,hstk,_,_,hmem,hframe⟩ := pro
  obtain ⟨hb,ht,hs,hm,hf⟩ := bodySpec
  have stack : bodyEnd.stk = s.stk+f.signExtend 32 := hs.trans hstk
  have index : bodyEnd.stk.toNat = s.stk.toNat+f.toNat := by
    rw [stack,BitVec.toNat_add,positive_frame _ small,Nat.mod_eq_of_lt (by omega)]
  have addr : (BitVec.ofNat 32 (s.pc+1)).toNat = s.pc+1 := by
    change s.pc+1 < 131072 at ret
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨out,he,hpc,st,et,ef,ew,er,fr⟩ := epilog_sound bodyEnd f s.stk _ small uq code stack
    (by omega) ready (index ▸ data) (index ▸ hm.trans hmem) (addr ▸ ret)
  refine ⟨out,?_,hpc.trans addr,st,?_,ef,ew,er,frame_trans (frame_trans hframe hf) fr⟩
  · rw [call_step s fn q high target,Option.bind_some]
    change (((runBody call _).bind body).bind _) = _
    rw [run,Option.bind_some]
    rw [show body (stored slotEnd (call.stk.toNat+f.toNat+32) call.lnk) = some bodyEnd from hb,
      Option.bind_some,he]
  · change slotEnd.wallClock+1 = s.wallClock+10+3 at hclock
    change bodyEnd.wallClock = slotEnd.wallClock+1+k at ht
    omega

end RTMQ.Lowering
