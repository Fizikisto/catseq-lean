import RTMQ.Conversion.ScheduleToMachine.Preparation
import Pipeline.RTMQ.Onboard.Moves

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Preparation Straight CoreDefs
variable {s : Schema} {k : BoardKind} {p : Plan s} {b : Binding s} {args : List Reg}
variable {B : Type} [BoardIO B] {u : State B}

def bankReady (u : CoreState) (base : Word) :=
  u.stk = base ∧ u.stkReadReadyAt ≤ u.wallClock ∧ u.stkWriteReadyAt ≤ u.wallClock

theorem exec_bank {base code w v} (h : bankReady u.toCoreState base)
    (step : Exec u v code w) : bankReady v.toCoreState base := by
  unfold bankReady
  rw [step.stack,step.read,step.write,step.clock]
  exact ⟨h.1,Nat.le_trans h.2.1 (Nat.le_add_right ..),Nat.le_trans h.2.2 (Nat.le_add_right ..)⟩

def Buffer (u : CoreState) (base : Nat) (xs : List Word) (byTime : Nat) :=
  ∀ i v, xs[i]? = some v → Cell u (base+i) v byTime

def part (base n i : Nat) := base ≤ i ∧ i < base+n

private theorem move_bank (base : Word) (src dst : Nat → Reg) (a d : Nat)
    (disjoint : a+liveLimit ≤ d ∨ d+liveLimit ≤ a)
    (read : ∀ (s : CoreState) i, bankReady s base → i < liveLimit →
      2 ≤ (src i).toNat ∧ tcsIndex s (src i) false = some (a+i))
    (write : ∀ (s : CoreState) i, bankReady s base → i < liveLimit →
      2 ≤ (dst i).toNat ∧ tcsIndex s (dst i) true = some (d+i) ∧ d+i < 4096)
    {xs : List Word} (n : Nat) (le : n ≤ xs.length) (small : xs.length ≤ liveLimit)
    (q : Quiet u) (room : u.pc+n < ichCapacity) (ready : bankReady u.toCoreState base)
    (data : Buffer u.toCoreState a xs u.wallClock) :
    ∃ v, Exec u v ((List.range n).map (fun i => copy (dst i) (src i))) (part d n) ∧
      ∀ i v', i < n → xs[i]? = some v' → Cell v.toCoreState (d+i) v' (v.wallClock+1) := by
  induction n with
  | zero => exact ⟨_,Exec.nil q,by simp⟩
  | succ n ih =>
    obtain ⟨t,h,earlier⟩ := ih (by omega) (by omega)
    have bank := exec_bank ready h
    have pc : t.pc = u.pc+n := by simpa using h.pc
    have time : t.wallClock = u.wallClock+n := by simpa using h.clock
    have idx := List.getElem?_eq_getElem (show n < xs.length from le)
    have raw := h.preserve (data n _ idx) (by unfold part;omega) (d := t.wallClock) (by omega)
    obtain ⟨lo,r⟩ := read _ n bank (by omega)
    obtain ⟨hi,w,good⟩ := write _ n bank (by omega)
    have last := copy_step (w := (· = d+n)) h.ready (by omega) (raw.read lo r) hi w rfl
    rw [List.range_succ,List.map_append,List.map_singleton]
    have before := h.widen (z := part d (n+1)) (by unfold part;intro j;omega)
    have tail := last.widen (z := part d (n+1)) (by unfold part;intro j;omega)
    refine ⟨_,before.append tail,?_⟩
    intro i v inside pos
    by_cases eq : i = n
    · subst i
      rw [idx] at pos;cases pos
      exact stored_cell (s := t) good
    · exact last.preserve (earlier i v (by omega) pos) (by omega)
        (by rw [last.clock];omega)


private theorem idx_bridge (s : CoreState) (i : Nat) (w : Bool) (small : i < liveLimit) :
    2 ≤ (bridge i).toNat ∧ tcsIndex s (bridge i) w = some (2+i) ∧ 2+i < 4096 := by
  change i < 26 at small
  simp [tcsIndex,bridge,BitVec.toNat_ofNat,fixedGprLimit,
    Nat.mod_eq_of_lt (show 2+i < 2^8 by omega),show 2+i < 32 by omega]
  omega

theorem to_bridge {xs : List Word} (small : xs.length ≤ liveLimit)
    (q : Quiet u) (room : u.pc+xs.length < ichCapacity) (ready : bankReady u.toCoreState 0)
    (data : Buffer u.toCoreState 32 xs u.wallClock) :
    ∃ v, Exec u v ((List.range xs.length).map (fun i => copy (bridge i) (window i))) (part 2 xs.length) ∧
      Buffer v.toCoreState 2 xs (v.wallClock+1) := by
  have valid (s : CoreState) (i : Nat) (q : bankReady s 0) (h : i < liveLimit) :
      2 ≤ (window i).toNat ∧ tcsIndex s (window i) false = some (32+i) := by
    have idx := (no_alias h).2.2.1
    change i < 26 at h
    simp [tcsIndex,idx,fixedGprLimit,q.1,q.2.1,guard,tcsCapacity,show 32+i < 4096 by omega]
    omega
  obtain ⟨v,step,copy⟩ := move_bank 0 window bridge 32 2 (by unfold liveLimit;decide) valid
    (fun s i _ h => idx_bridge s i true h) xs.length (Nat.le_refl _) small q room ready data
  exact ⟨v,step,fun i x h => copy i x (List.getElem?_eq_some_iff.mp h).choose h⟩

theorem from_bridge {xs : List Word} (small : xs.length ≤ liveLimit)
    (q : Quiet u) (room : u.pc+xs.length+1 < ichCapacity)
    (ready : bankReady u.toCoreState (BitVec.ofNat 32 slotBase))
    (data : Buffer u.toCoreState 2 xs u.wallClock) :
    ∃ v, Exec u v (((List.range xs.length).map (fun i => copy (window i) (bridge i))) ++ [.nop .next])
      (part (slotBase+32) xs.length) ∧ Live v.toCoreState xs := by
  have width := Nat.le_trans small (by decide : liveLimit ≤ RTMQ.RegisterWindow.driverWidth)
  obtain ⟨t,step,copy⟩ := move_bank _ bridge window 2 (slotBase+32) (by unfold liveLimit;decide)
    (fun s i _ h => (idx_bridge s i false h).imp_right And.left)
    (fun _ _ q h => slot_write q.1 q.2.2 (Nat.lt_of_lt_of_le h (by decide)))
    xs.length (Nat.le_refl _) small q (by omega) ready data
  have pc : t.pc = u.pc+xs.length := by simpa using step.pc
  have last := Exec.nop (w := part (slotBase+32) xs.length) step.ready (by omega)
  have bank := exec_bank ready (step.append last)
  refine ⟨_,step.append last,⟨width,bank.1,bank.2.1,?_⟩⟩
  intro i v h
  exact copy i v (List.getElem?_eq_some_iff.mp h).choose h


/-- Saving the link uses a fixed GPR and is valid at either stack base. -/
theorem save_link (q : Quiet u) (link : linkReadable u) :
    stepInstr u (.csr RTMQ.RegisterWindow.savedLink lnkAddr) =
      some (stored u 30 u.lnk) := by
  let raw := {u with
    gloStaged := none,tcsMem := u.tcsMem.set! 30 u.lnk,tcsReady := u.tcsReady.set! 30 (u.wallClock+2)}
  have read : readCsr {u with gloStaged := none} lnkAddr = some (u.lnk,{u with gloStaged := none}) := by
    simp +ground [readCsr,csrValue,guard,linkReadable] at link ⊢
    simp [link]
  have act : issue u (.csr RTMQ.RegisterWindow.savedLink lnkAddr) = some (raw,false) := by
    change ((readCsr _ lnkAddr).bind _) = _
    rw [read]
    rfl
  rw [step_of_issue q.toIssueReady act,settle_idle _ (show (finish u raw _ false).ext.deadline = none from q.idle)]
  simp +ground [finish,raw,stored,advance,Instr.flow]

def switched (u : State B) (value : Word) :=
  {u with
    pc := u.pc+2, lastIchPc := u.pc+1, wallClock := u.wallClock+2,fetchAt := u.wallClock+2
    stk := value, chiStaged := none, gloStaged := none,
    stkWriteReadyAt := u.wallClock+3, stkReadReadyAt := u.wallClock+6
    csrReady := u.csrReady.set! stkAddr.toNat (u.wallClock+2+csrGap)}

theorem switch_stack (q : Quiet u) (room : u.pc+1 < ichCapacity) (value : Word) :
    runBody u (writeWord stkAddr value) = some (switched u value) := by
  let hi := value.extractLsb' 20 12
  let lo := value.extractLsb' 0 20
  let a := finish u (stageHigh {u with gloStaged := none} stkAddr hi) (.chi stkAddr hi) false
  have first : stepInstr u (.chi stkAddr hi) = some a :=
    (step_of_issue q.toIssueReady (u := stageHigh {u with gloStaged := none} stkAddr hi) (j := false) rfl).trans
      (settle_idle a q.idle _)
  have qa : Quiet a := ⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩
  let raw := {a with
    stk := value,chiStaged := none,gloStaged := none,
    stkWriteReadyAt := u.wallClock+3,stkReadReadyAt := u.wallClock+6,
    csrReady := u.csrReady.set! stkAddr.toNat (u.wallClock+2+csrGap)}
  have act : issue a (.clo stkAddr lo .next) = some (raw,false) := by
    change writeCsr _ stkAddr .next none (hi ++ lo) 0 = _
    rw [show hi ++ lo = value from BitVec.extractLsb'_append_extractLsb' (w := 12) (len := 20) (x := value)]
    rfl
  change (stepInstr u (.chi stkAddr hi)).bind (fun t => (stepInstr t (.clo stkAddr lo .next)).bind some) = _
  rw [first,Option.bind_some,step_of_issue qa.toIssueReady act,
    settle_idle (finish a raw _ false) q.idle]
  simp +ground [finish,raw,a,stageHigh,Peripherals.stage,switched,Instr.flow,Nat.add_assoc,q.free]


def stackCode (v : Word) := writeWord stkAddr v ++ List.replicate stkReadGap (.nop .next)

def stackDone (s : State B) (v : Word) :=
  afterNop (afterNop (afterNop (afterNop (switched s v))))

theorem stack_run (q : Quiet u) (room : u.pc+6 < ichCapacity) (value : Word) :
    runBody u (stackCode value) = some (stackDone u value) := by
  unfold stackCode runBody
  rw [List.foldlM_append]
  have first := switch_stack q (by omega) value
  unfold runBody at first
  rw [first]
  let a := switched u value
  have h : Quiet a := ⟨⟨q.free,q.aligned,rfl,by change u.pc+2 < _; omega⟩,q.idle⟩
  have n₁ := Exec.nop (w := fun _ => False) h (by change u.pc+3 < _;omega)
  have n₂ := Exec.nop (w := fun _ => False) n₁.ready (by change u.pc+4 < _;omega)
  have n₃ := Exec.nop (w := fun _ => False) n₂.ready (by change u.pc+5 < _;omega)
  have n₄ := Exec.nop (w := fun _ => False) n₃.ready room
  exact (((n₁.append n₂).append n₃).append n₄).steps


theorem stack_link (h : linkReadable u) (v : Word) : linkReadable (stackDone u v) := by
  unfold linkReadable at *
  simp [stackDone,afterNop,switched,Vector.getD,Vector.set!,lnkAddr,stkAddr] at h ⊢
  omega

theorem stack_ready (q : Quiet u) (room : u.pc+6 < ichCapacity) (v : Word) :
    Quiet (stackDone u v) ∧ bankReady (stackDone u v).toCoreState v :=
  ⟨⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,rfl,Nat.le_refl _,by
    change u.wallClock+3 ≤ u.wallClock+6;omega⟩

omit [BoardIO B] in
private theorem link_data {xs : List Word} (small : xs.length ≤ liveLimit)
    (data : Buffer u.toCoreState 32 xs u.wallClock) :
    Buffer (stored u 30 u.lnk).toCoreState 32 xs (u.wallClock+1) := by
  intro i v pos
  have hi := (List.getElem?_eq_some_iff.mp pos).choose
  change xs.length ≤ 26 at small
  obtain ⟨mem,t⟩ := data _ _ pos
  unfold Preparation.Cell
  have ne : 30 ≠ 32+i := by omega
  simp [stored,advance,Vector.getD,Vector.set!,ne,show 32+i < 4096 by omega] at mem t ⊢
  exact ⟨mem,Nat.le.step t⟩


theorem run_pair {t v : State B} {x y : List Instr}
    (first : runBody u x = some t) (next : runBody t y = some v) :
    runBody u (x ++ y) = some v := by
  unfold runBody at *
  rw [List.foldlM_append,first];exact next

theorem enter_run {xs : List Word} (small : xs.length ≤ liveLimit)
    (q : Quiet u) (room : u.pc+(enter xs.length).length < ichCapacity)
    (link : linkReadable u) (ready : bankReady u.toCoreState 0)
    (data : Buffer u.toCoreState 32 xs u.wallClock) :
    ∃ v, runBody u (enter xs.length) = some v ∧
      v.pc = u.pc+(enter xs.length).length ∧ v.wallClock = u.wallClock+(enter xs.length).length ∧
      Quiet v ∧ linkReadable v ∧ v.chiStaged = none ∧ Live v.toCoreState xs ∧
      v.stkWriteReadyAt ≤ v.wallClock ∧ v.ext = u.ext ∧ v.cursor = u.cursor ∧
      v.rsm = u.rsm ∧ v.pendingResume = u.pendingResume ∧
      Preparation.Cell v.toCoreState 30 u.lnk v.wallClock ∧
      v.tcsReady.getD 1 0 = u.tcsReady.getD 1 0 := by
  have len : (enter xs.length).length = 1+xs.length+6+xs.length+1 := by
    simp [enter,writeWord,stkReadGap];omega
  rw [len] at room
  let a := stored u 30 u.lnk
  have first : runBody u [.csr RTMQ.RegisterWindow.savedLink lnkAddr] = some a := by
    change (stepInstr u _).bind some = _
    rw [save_link q link];rfl
  have qa : Quiet a := ⟨⟨rfl,q.aligned,rfl,by change u.pc+1 < _; omega⟩,q.idle⟩
  have sa : bankReady a.toCoreState 0 := ⟨ready.1,Nat.le.step ready.2.1,Nat.le.step ready.2.2⟩
  have la : linkReadable a := Nat.le.step link
  obtain ⟨m,before,batch⟩ := to_bridge small qa (by change u.pc+1+_ < _;omega)
    sa (link_data small data)
  have mpc : m.pc = u.pc+1+xs.length := by simpa [a,stored,advance] using before.pc
  have mt : m.wallClock = u.wallClock+1+xs.length := by simpa [a,stored,advance] using before.clock
  let base := BitVec.ofNat 32 slotBase
  let d := stackDone m base
  have sw := stack_run before.ready (by omega) base
  obtain ⟨qd,sd⟩ := stack_ready before.ready (by omega) base
  have copied : Buffer d.toCoreState 2 xs d.wallClock := by
    intro i v hv
    obtain ⟨h,t⟩ := batch i v hv
    exact ⟨h,Nat.le_trans t (by change m.wallClock+1 ≤ m.wallClock+6;omega)⟩
  obtain ⟨v,after,slots⟩ := from_bridge small qd (by change m.pc+6+_+1 < _;omega) sd copied
  have no30 : ¬part 2 xs.length 30 := by unfold part;change xs.length ≤ 26 at small;omega
  have late : ¬part (slotBase+32) xs.length 30 := by simp [part,slotBase]
  have endPc : v.pc = m.pc+6+(xs.length+1) := by
    rw [after.pc];simp only [List.length_append,List.length_map,List.length_range,List.length_singleton];rfl
  have endT : v.wallClock = m.wallClock+6+(xs.length+1) := by
    rw [after.clock];simp only [List.length_append,List.length_map,List.length_range,List.length_singleton];rfl
  refine ⟨v,?_,by rw [len];omega,by rw [len];omega,after.ready,?_,after.clean rfl,slots,
    (exec_bank sd after).2.2,after.ext.trans before.ext,after.cursor.trans before.cursor,
    after.mask.trans before.mask,after.pending.trans before.pending,?_,?_⟩
  · have run := run_pair (run_pair (run_pair first before.steps) sw) after.steps
    simpa only [enter,stackCode,List.append_assoc] using run
  · exact exec_link after (stack_link (exec_link before la) base)
  · have linkAt : Preparation.Cell m.toCoreState 30 u.lnk (u.wallClock+2) :=
      before.preserve (stored_cell (s := u) (by decide)) no30 (Nat.le_refl _)
    exact after.preserve (show Preparation.Cell d.toCoreState 30 u.lnk (u.wallClock+2) from linkAt)
      late (by omega)
  · have h := (before.keep 1 (by simp [part])).2
    have one : a.tcsReady.getD 1 0 = u.tcsReady.getD 1 0 := by
      simp [a,stored,advance,Vector.set!,Vector.getD]
    exact ((after.keep 1 (by simp [part,slotBase])).2.trans h).trans one


end Pipeline.RTMQ.Onboard
