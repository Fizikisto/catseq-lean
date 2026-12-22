import RTMQ.Checker.WindowCall
namespace RTMQ.Lowering.Feedback
open RTMQ.Spec RTMQ.IR CoreDefs Preparation Call
variable {s : Master.State} {im : Array Word}

def sample (b : MasterState) (t : Nat) :=
  (b.ttl &&& ~~~b.dio.getD 0 0) ||| ((b.extTtlIn t ^^^ b.dio.getD 1 0) &&& b.dio.getD 0 0)

def readable (s : Master.State) :=
  max (s.selectorReady.getD (Peripherals.selector s.ext ttlAddr).toNat 0)
      (s.csrReady.getD ttlAddr.toNat 0) ≤ s.wallClock

private theorem gpio_read (s : Master.State) (ok : readable s) :
    readCsr s ttlAddr = some (sample s.ext.board s.wallClock,s) := by
  unfold readable at ok
  simp +ground [readCsr,csrValue,guard] at ok ⊢
  rw [ite_eq_left ok]
  rfl

theorem issue_input (s : Master.State) (q : Quiet s) (ok : readable s) :
    stepInstr s (.csr 20 ttlAddr) = some (stored s 20 (sample s.ext.board s.wallClock)) := by
  let raw := {s with
    gloStaged := none, tcsMem := s.tcsMem.set! 20 (sample s.ext.board s.wallClock),
    tcsReady := s.tcsReady.set! 20 (s.wallClock+2)}
  have h : issue s (.csr 20 ttlAddr) = some (raw,false) := by
    have h := gpio_read {s with gloStaged := none} ok
    change ((readCsr _ ttlAddr).bind _) = _
    rw [h]
    rfl
  rw [step_of_issue q.toIssueReady h,settle_idle (finish s raw _ false) q.idle]
  simp +ground [raw,stored,advance,finish,Instr.flow]

variable {u v : Master.State} {n m : Nat} {w : Nat → Prop}

structure Pass (im : Array Word) (s v : Master.State) (n : Nat) (w : Nat → Prop)
    extends Path im s v n w where
  board : v.ext.board = s.ext.board
  stack : v.stk = s.stk
  window : v.stkReadReadyAt = s.stkReadReadyAt
  gpio : readable s → readable v

theorem Pass.thenDo (a : Pass im s u n w) (b : Pass im u v m w) :
    Pass im s v (n+m) w :=
  ⟨a.toPath.thenDo b.toPath,b.board.trans a.board,b.stack.trans a.stack,
    b.window.trans a.window,b.gpio ∘ a.gpio⟩

theorem Pass.exec {xs} (q : Ready s) (a : Exec s u xs w) (code : EncodedAt im s.pc xs) :
    Pass im s u xs.length w := by
  refine ⟨Path.exec q a code,by rw [a.ext],a.stack,a.read,?_⟩
  unfold readable
  rw [a.ext,a.csr,a.selector,a.clock];omega

theorem jump_gpio {d} (h : readable s) : readable (jumpState s d) := by
  simp +ground [readable,jumpState,Vector.getD,Vector.set!,Peripherals.selector,BoardIO.selector] at h ⊢
  omega

theorem Pass.jump {fn : BitVec 20} (h : Ready s) (fit : fn.toNat < ichCapacity)
    (word : im[s.pc]? = some (encode (.clo ptrAddr fn .pause))) :
    Pass im s (jumpState s fn.toNat) 10 w :=
  ⟨Path.jump h fit word,rfl,rfl,rfl,jump_gpio⟩

def ret : Instr := .amk ptrAddr numericAssign (.csr lnkAddr) .pause

theorem Pass.ret (h : Ready s) (fit : s.lnk.toNat < ichCapacity)
    (word : im[s.pc]? = some (encode Feedback.ret)) :
    Pass im s (jumpState s s.lnk.toNat) 10 w :=
  ⟨⟨⟨1,fetchOne _ _ _ word h.bound (ret_link_step s h.toQuiet h.link fit)⟩,h.jump fit,rfl,
    fun _ _ => ⟨rfl,rfl⟩,rfl,rfl,(Deadlines.jump s _).later (Nat.le_add_right ..)⟩,
    rfl,rfl,rfl,jump_gpio⟩

theorem Pass.input (h : Ready s) (fit : s.pc+1 < ichCapacity) (ok : readable s)
    (word : im[s.pc]? = some (encode (.csr 20 ttlAddr))) (own : w 20) :
    Pass im s (stored s 20 (sample s.ext.board s.wallClock)) 1 w := by
  refine ⟨⟨⟨1,fetchOne _ _ _ word h.bound (issue_input s h.toQuiet ok)⟩,
    ⟨⟨⟨⟨rfl,h.aligned,rfl,fit⟩,h.idle⟩,h.enabled,h.clear,h.clean⟩,?_⟩,
    rfl,Preserves.stored _ own,rfl,rfl,⟨rfl,fun _ => Nat.le_max_left ..⟩⟩,rfl,rfl,rfl,?_⟩
  · exact Nat.le_trans h.link (Nat.le_succ _)
  · exact fun z => Nat.le_trans z (Nat.le_succ _)


theorem Pass.keep_cell {i x} (a : Pass im s u n w)
    (h : Cell s.toCoreState i x s.wallClock) (free : ¬ w i) :
    Cell u.toCoreState i x u.wallClock := by
  obtain ⟨values,ready⟩ := a.keep i free
  exact ⟨values.trans h.1,by rw [ready,a.clock]; exact Nat.le_trans h.2 (Nat.le_add_right ..)⟩

def moves : List Instr :=
  [.nop .next,.alu .bor 8 (.reg 20) (.imm 0),.nop .next,
   .alu .bor 2 (.reg 8) (.imm 0),.nop .next]

theorem move_sample (q : Quiet s) (room : s.pc+5 < ichCapacity)
    (cell : Cell s.toCoreState 20 x (s.wallClock+1)) (u8 : w 8) (u2 : w 2) :
    ∃ t, Exec s t moves w ∧ Cell t.toCoreState 2 x t.wallClock := by
  have a := Exec.nop (w := w) q (by omega)
  let first := afterNop s
  have one : Cell first.toCoreState 20 x first.wallClock := cell
  have b : Exec first (stored first 8 x) [.alu .bor 8 (.reg 20) (.imm 0)] w := by
    have eq : aluValue .bor x 0 = x := by simp [aluValue]
    have step := Exec.alu a.ready (by change s.pc+2 < _;omega) (dst := 8)
      .bor (.reg 20) (.imm 0) (l := x) (r := 0)
      (one.fixed (r := 20) (by decide) (by decide)) rfl (by decide) rfl u8
    rw [eq] at step
    exact step
  let mid := afterNop (stored first 8 x)
  have c := Exec.nop (w := w) b.ready (by change s.pc+3 < _;omega)
  have two : Cell mid.toCoreState 8 x mid.wallClock := stored_cell (s := first) (by decide)
  have d : Exec mid (stored mid 2 x) [.alu .bor 2 (.reg 8) (.imm 0)] w := by
    have eq : aluValue .bor x 0 = x := by simp [aluValue]
    have step := Exec.alu c.ready (by change s.pc+4 < _;omega) (dst := 2)
      .bor (.reg 8) (.imm 0) (l := x) (r := 0)
      (two.fixed (r := 8) (by decide) (by decide)) rfl (by decide) rfl u2
    rw [eq] at step
    exact step
  have e := Exec.nop (w := w) d.ready room
  exact ⟨_,((((a.append b).append c).append d).append e),stored_cell (s := mid) (by decide)⟩

structure Sampler (im : Array Word) (site target : Nat) : Prop where
  call : im[site]? = some (encode (.clo ptrAddr (BitVec.ofNat 20 target) .pause))
  read : im[target]? = some (encode (.csr 20 ttlAddr))
  passing : EncodedAt im (target+1) moves
  exit : im[target+6]? = some (encode ret)
  room : target+6 < ichCapacity

theorem Sampler.run {site target} (h : Sampler im site target) (q : Ready s)
    (pc : s.pc = site) (room : site+1 < ichCapacity) (ok : readable s)
    (g : w 20) (tmp : w 8) (out : w 2) :
    ∃ v, Pass im s v 26 w ∧ v.pc = site+1 ∧
      Cell v.toCoreState 2 (sample s.ext.board (s.wallClock+10)) v.wallClock := by
  have small := h.room
  have addr : (BitVec.ofNat 20 target).toNat = target := by
    change target+6 < 131072 at small
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt];omega
  have a := Pass.jump (w := w) q (fn := BitVec.ofNat 20 target) (by rw [addr];omega)
    (im := im) (by rw [pc];exact h.call)
  rw [addr] at a
  let y := jumpState s target
  have b := Pass.input a.next (by change target+1 < _;omega) (a.gpio ok) h.read g
  obtain ⟨t,movesOk,valid⟩ := move_sample b.next.toQuiet (by change target+6 < _;omega)
    (stored_cell (s := y) (v := sample y.ext.board y.wallClock) (by decide)) tmp out
  have c := Pass.exec b.next movesOk h.passing
  have tp : t.pc = target+6 := movesOk.pc
  have cont : t.lnk.toNat = site+1 := by
    rw [movesOk.link]
    change (BitVec.ofNat 32 (s.pc+1)).toNat = _
    change site+1 < 131072 at room
    rw [pc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt];omega
  have d := Pass.ret (w := w) c.next (by rw [cont];exact room) (im := im) (by rw [tp];exact h.exit)
  exact ⟨_,((a.thenDo b).thenDo c).thenDo d,cont,
    valid.1,Nat.le_trans valid.2 (Nat.le_add_right ..)⟩
