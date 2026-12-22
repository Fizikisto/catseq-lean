import RTMQ.Conversion.ScheduleToMachine.Preparation
import Pipeline.RTMQ.Onboard.TimerCode

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Preparation Straight CoreDefs
variable {s : Schema} {k : BoardKind} {p : Plan s} {b : Binding s} {args : List Reg}
variable {B : Type} [BoardIO B] {u : State B}

theorem copy_step {src dst : Reg} {i : Nat} {v w}
    (q : Quiet u) (room : u.pc+1 < ichCapacity)
    (read : readTcs u.toCoreState src = some v) (lo : 2 ≤ dst.toNat)
    (addr : tcsIndex u.toCoreState dst true = some i) (owns : w i) :
    Exec u (stored u i v) [copy dst src] w := by
  have step := Exec.alu (dst := dst) q room .bor (.reg src) (.imm 0)
    (l := v) (r := 0) read rfl lo addr owns
  rwa [show aluValue .bor v 0 = v by simp [aluValue]] at step

def slotAddr (i : Nat) := slotBase+32+i

theorem slot_write {u : CoreState} {i : Nat} (base : u.stk = BitVec.ofNat 32 slotBase)
    (ready : u.stkWriteReadyAt ≤ u.wallClock) (small : i < RTMQ.RegisterWindow.driverWidth) :
    2 ≤ (window i).toNat ∧ tcsIndex u (window i) true = some (slotAddr i) ∧ slotAddr i < 4096 := by
  have addr : (window i).toNat = 32+i := (RTMQ.RegisterWindow.slot_bounds small).1
  change i < 120 at small
  have fit : slotBase+(32+i) < tcsCapacity := by unfold slotBase tcsCapacity; omega
  simp [tcsIndex,addr,fixedGprLimit,ready,base,show (BitVec.ofNat 32 slotBase).toNat =
    slotBase from rfl,fit,slotAddr,Nat.add_assoc,guard]
  unfold slotBase tcsCapacity at *
  omega

def Filled (u : CoreState) (xs : List Word) (deadline : Nat) :=
  ∀ i v, xs[i]? = some v → Cell u (slotAddr i) v deadline

omit [BoardIO B] in
theorem Filled.live {xs} (h : Filled u.toCoreState xs u.wallClock)
    (room : xs.length ≤ RTMQ.RegisterWindow.driverWidth) (base : u.stk = BitVec.ofNat 32 slotBase)
    (ready : u.stkReadReadyAt ≤ u.wallClock) :
    Live u.toCoreState xs := ⟨room,base,ready,h⟩

theorem append_result {xs : List Word} {v} (q : Quiet u) (room : u.pc+1 < ichCapacity)
    (base : u.stk = BitVec.ofNat 32 slotBase) (ready : u.stkWriteReadyAt ≤ u.wallClock)
    (small : xs.length < RTMQ.RegisterWindow.driverWidth)
    (old : Filled u.toCoreState xs u.wallClock)
    (result : readTcs u.toCoreState (argReg 0) = some v) :
    ∃ t, Exec u t [copy (window xs.length) (argReg 0)] (· = slotAddr xs.length) ∧
      Filled t.toCoreState (xs ++ [v]) (t.wallClock+1) := by
  obtain ⟨lo,idx,fit⟩ := slot_write base ready small
  have step := copy_step (w := (· = slotAddr xs.length)) q room result lo idx rfl
  refine ⟨_,step,?_⟩
  intro i y hy
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at hy
    exact step.preserve (old i y hy) (by unfold slotAddr;omega) (by rw [step.clock];omega)
  · rw [List.getElem?_append_right (by omega)] at hy
    have h := (List.getElem?_eq_some_iff.mp hy).choose
    simp only [List.length_singleton] at h
    have eq : i = xs.length := by omega
    subst i
    simp at hy
    subst y
    exact stored_cell (s := u) fit



private theorem sources {cols : List s.Index} (h : cols.mapM p.argument = .ok args) (b : Binding s) :
    ∀ r ∈ args, ∃ i v, r = window i ∧ (p.payload b)[i]? = some v := by
  induction cols generalizing args with
  | nil => change Except.ok [] = _ at h; cases h; simp
  | cons c cs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨r,hr,rest⟩ := Block.bind_ok h
    obtain ⟨rs,hrs,eq⟩ := Block.bind_ok rest
    cases eq
    intro reg mem
    rcases List.mem_cons.mp mem with rfl|later
    · unfold Plan.argument at hr
      split at hr <;> try contradiction
      rename_i i found
      obtain ⟨hi,_,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
      cases hr
      exact ⟨i,Codec.word b p.inputs[i],rfl,by simp [Plan.payload,hi]⟩
    · exact ih hrs reg later

theorem arithmetic_inputs {f : RTFunc k} {t : Timer s}
    (ok : arithmetic k p t = .ok (f,args)) (b : Binding s) :
    args.length ≤ 8 ∧ ∀ r ∈ args, ∃ i v, r = window i ∧ (p.payload b)[i]? = some v := by
  unfold arithmetic at ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨regs,slots,tail⟩ := Block.bind_ok ok
  obtain ⟨ss,stmts,last⟩ := Block.bind_ok tail
  split at last <;> try contradiction
  cases last
  exact ⟨by omega,sources slots b⟩

theorem preserve_live {xs t code w} (h : Live u.toCoreState xs)
    (step : Exec u t code w) (small : ∀ i, w i → i < 32) :
    Live t.toCoreState xs := by
  refine ⟨h.room,step.stack.trans h.base,by rw [step.read,step.clock]; exact Nat.le_trans h.switched (Nat.le_add_right ..),?_⟩
  intro i v pos
  exact step.preserve (h.cells i v pos) (by intro hw;have := small _ hw; omega)
    (by rw [step.clock];omega)


def bankFrom (n i : Nat) := argAddress n ≤ i ∧ i < 16
private theorem argFacts {i : Nat} (hi : i < 8) :
    2 ≤ argAddress i ∧ argAddress i < 16 ∧ argAddress i < argAddress (i+1) ∧
      (BitVec.ofNat 8 (argAddress i)).toNat = argAddress i := by
  unfold argAddress
  simp only [BitVec.toNat_ofNat]
  split <;> split <;> omega

theorem arguments {payload : List Word} {n : Nat}
    (q : Quiet u) (room : u.pc+args.length < ichCapacity)
    (h : Live u.toCoreState payload)
    (inside : n+args.length ≤ 8)
    (src : ∀ r ∈ args, ∃ i v, r = window i ∧ payload[i]? = some v) :
    ∃ t, Exec u t (moves n args) (bankFrom n) ∧
      ∀ j i v, args[j]? = some (window i) → payload[i]? = some v →
        Cell t.toCoreState (argAddress (n+j)) v (t.wallClock+1) := by
  induction args generalizing n u with
  | nil => exact ⟨_,Exec.nil q,by simp⟩
  | cons a rest ih =>
    obtain ⟨l,w,rfl,pos⟩ := src a (by simp)
    simp only [List.length_cons] at inside room
    obtain ⟨lo,hi,lt,eq⟩ := argFacts (i := n) (by omega)
    let dst := BitVec.ofNat 8 (argAddress n)
    have addr : tcsIndex u.toCoreState dst true = some (argAddress n) := by
      simp [tcsIndex,dst,eq,fixedGprLimit,show argAddress n < 32 by omega]
    have step := copy_step (w := bankFrom n) q (by omega) (h.read pos)
      (show 2 ≤ dst.toNat by rw [show dst.toNat = _ from eq];exact lo) addr ⟨Nat.le_refl _,hi⟩
    have live := preserve_live h step (fun _ h => Nat.lt_trans h.2 (by decide))
    obtain ⟨t,tail,values⟩ := ih (n := n+1) step.ready (by rw [step.pc];simp;omega)
      live (by omega) (fun r mem => src r (by simp [mem]))
    refine ⟨t,step.append (tail.widen (fun i h => ⟨Nat.le_trans (Nat.le_of_lt lt) h.1,h.2⟩)),?_⟩
    intro j i v arg hv
    cases j with
    | zero =>
      have same : window l = window i := Option.some.inj arg
      have e := h.read pos
      rw [same,h.read hv] at e
      cases e
      exact tail.preserve (stored_cell (s := u) (by omega)) (fun h => Nat.not_le_of_lt lt h.1)
        (by rw [tail.clock,step.clock];simp)
    | succ j =>
      rw [show n+(j+1) = n+1+j by omega]
      exact values j i v arg hv


theorem jump_link {dest} (h : linkReadable u) : linkReadable (jumpState u dest) := by
  unfold linkReadable at *
  simp [jumpState,Vector.getD,Vector.set!,lnkAddr,ptrAddr] at h ⊢
  omega

theorem exec_link {v code w} (a : Exec u v code w) (h : linkReadable u) : linkReadable v := by
  unfold linkReadable at *
  rw [a.selector,a.ext,a.csr,a.clock]
  exact Nat.le_trans h (Nat.le_add_right ..)

theorem jump_quiet {dest} (q : Quiet u) (fits : dest < ichCapacity) : Quiet (jumpState u dest) :=
  ⟨⟨rfl,q.aligned,rfl,fits⟩,q.idle⟩

omit [BoardIO B] in
theorem jump_live {dest xs} (h : Live u.toCoreState xs) : Live (jumpState u dest).toCoreState xs := by
  refine ⟨h.room,h.base,Nat.le_trans h.switched (Nat.le_add_right ..),?_⟩
  intro i v mem
  exact ⟨(h.cells i v mem).1,Nat.le_trans (h.cells i v mem).2 (Nat.le_add_right ..)⟩

omit [BoardIO B] in
theorem jump_result {dest v} (h : readTcs u.toCoreState (argReg 0) = some v) :
    readTcs (jumpState u dest).toCoreState (argReg 0) = some v := by
  simp +ground [jumpState,readTcs,argReg,argAddress,tcsIndex,fixedGprLimit,guard] at h ⊢
  grind

theorem pass_args {f : RTFunc k} {t : Timer s} {dest : Nat}
    (ok : arithmetic k p t = .ok (f,args)) (binding : Binding s)
    (q : Quiet u) (room : u.pc+args.length < ichCapacity)
    (h : Live u.toCoreState (p.payload binding)) :
    ∃ v, Exec u v (moves 0 args) (bankFrom 0) ∧
      Args (jumpState v dest).toCoreState args (p.payload binding) := by
  obtain ⟨len,src⟩ := arithmetic_inputs ok binding
  obtain ⟨v,step,writes⟩ := arguments (n := 0) q room h (by omega) src
  refine ⟨v,step,?_⟩
  intro j i w arg pos
  have hv := writes j.val i w arg pos
  rw [Nat.zero_add] at hv
  rw [argReg,(argFacts j.isLt).2.2.2]
  exact ⟨hv.1,Nat.le_trans hv.2 (by change v.wallClock+1 ≤ v.wallClock+10;omega)⟩

end Pipeline.RTMQ.Onboard
