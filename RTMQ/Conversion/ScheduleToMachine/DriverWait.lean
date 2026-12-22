import RTMQ.Conversion.ScheduleToMachine.IslandScheduler
import RTMQ.Machine.Words

/-! Driver timing uses the scheduler's ordinary fixed-width gaps. The Flex
peripheral wrapper can advance SPI during TIM, even with SPI wake disabled. -/
namespace RTMQ.Lowering.DriverWait
open RTMQ.Spec RTMQ.IR CoreDefs IslandScheduler

/-- Both CLO and numeric AMK must pass this common TIM admission check. -/
theorem staleRearmBlocked [BoardIO B] (s : NodeState (CohExt B))
    (dirty : s.pendingResume = true) (mask value : Word) (release : Nat) :
    Peripherals.put s timAddr mask value release = none := by
  simp +ground [Peripherals.put,cohPut,dirty,guard]

theorem fixed_gap (n : Nat) (p : Piece .loopFixed3Word 0)
    (ok : gap .loopFixed3Word 0 (.fixed 0) (.fixed n) = some p) :
    (n < 11 ∧ p.emit 0 = linearWait n) ∨
    (11 ≤ n ∧ n ≤ 2^32 ∧ p.emit 0 = timWait n) := by
  simp [gap, Gap.useTimer, timMinLoad, Scheduling.CycleExpr.fixed, guard] at ok
  split at ok
  · cases ok
    exact .inl ⟨by have h : ¬ 10 < n := of_decide_eq_false (by assumption); omega,rfl⟩
  by_cases h : timerBounds 0 (.fixed 0) (.fixed n)
  · erw [dite_eq_left h] at ok
    cases ok
    simp [timerBounds, Gap.Load.minDelay, Gap.Load.maxDelay, Gap.Load.offset, timMinLoad, before, later, Scheduling.CycleExpr.fixed, Scheduling.CycleExpr.eval] at h
    exact .inr ⟨h.1,h.2,by simp [Piece.emit, Scheduling.CycleExpr.eval]⟩
  · erw [dite_eq_right h] at ok; contradiction

/-- The Driver and scheduled regions emit the same timed pieces. A
successful cold start pays its RSM slot before this gap begins. -/
theorem coherent_gap [BoardIO B] (s : NodeState (CohExt B)) (q : Quiet s)
    (clear : s.pendingResume = false)
    (n : Nat) (p : Piece .loopFixed3Word 0)
    (ok : gap .loopFixed3Word 0 (.fixed 0) (.fixed n) = some p)
    (room : s.pc + (p.emit 0).length < ichCapacity) :
    ∃ u, runBody s (p.emit 0) = some u ∧ u.wallClock = s.wallClock+n ∧
      u.holdAt = none ∧ u.ext.deadline = none := by
  rcases fixed_gap n p ok with ⟨_,words⟩ | ⟨lo,hi,words⟩
  · rw [words] at room ⊢
    obtain ⟨_,u,run,qu,_,clock,_⟩ := wait_linear_sound s n q room
    exact ⟨u,run,clock,qu.free,qu.idle⟩
  · rw [words,timWait_length] at room
    obtain ⟨_,u,run,_,clock,free,_,idle,_⟩ := wait_tim_sound s n lo hi q (by omega) clear
    exact ⟨u,words.symm ▸ run,clock,free,idle⟩

private def resumed (s : NodeState E) : NodeState E :=
  finish s {s with
    rsm := 4, pendingResume := false, chiStaged := none, gloStaged := none,
    csrReady := s.csrReady.set! rsmAddr.toNat (s.wallClock+1+csrGap)} runningRsm false

private theorem restore [Peripherals E] (s : NodeState E) (q : IssueReady s)
    (clean : s.chiStaged = none) (clear : s.pendingResume = false) (upper : s.rsm.extractLsb' 20 12 = 0) :
    stepInstr s runningRsm = Peripherals.settle (resumed s) true := by
  unfold resumed
  apply step_of_issue q
  simp +ground [runningRsm, issue, clean, clear, retainedHigh, upper, writeCsr, csrClass, commit]

theorem coherent_restore [BoardIO B] (s : NodeState (CohExt B)) (q : Quiet s)
    (clean : s.chiStaged = none) (clear : s.pendingResume = false) (upper : s.rsm.extractLsb' 20 12 = 0) :
    ∃ u, stepInstr s runningRsm = some u ∧ u.rsm = 4 ∧ u.pendingResume = false ∧
      u.wallClock = s.wallClock + 1 ∧ u.ext = s.ext := by
  refine ⟨resumed s, ?_, rfl, rfl, rfl, rfl⟩
  rw [restore s q.toIssueReady clean clear upper]
  exact settle_idle (resumed s) q.idle _

-- Use the frozen wrapper directly, just as for the GPIO/monitor proofs.
open Lean in
run_cmd do
  for id in [`request, `settle, `carrier, `wrap] do
    modifyEnv fun e => addAlias e (`RTMQ.Lowering.DriverWait ++ id)
      (mkPrivateNameCore `RTMQ.Spec.Boards.Flex (`RTMQ.Spec.Flex ++ id))

private abbrev Machine := NodeState Spec.Flex.Ext

private def advance (s : Machine) (t : Nat) : Machine :=
  {s with ext.node.board := Spec.Flex.advance s.ext.node.board t}

private theorem free_step (s : Machine) (pc : s.pc < Spec.Flex.ichLimit)
    (last : s.lastIchPc < Spec.Flex.ichLimit) (free : s.holdAt = none)
    (running : s.rsm = 4) (future : ∀ t, s.ext.node.deadline = some t → s.wallClock < t) :
    Peripherals.settle s true = some (advance s s.wallClock) := by
  change settle s true = _
  simp +ground [Spec.Flex.ichLimit] at pc last
  cases h : s.ext.node.deadline with
  | none => simp +ground [settle, pc, last, free, h, running, guard, advance]; split <;> rfl
  | some t =>
    simp +ground [settle, pc, last, free, h, running, guard, advance, Nat.not_le_of_lt (future t h)]; split <;> rfl

theorem flex_restore (s : NodeState Spec.Flex.Ext) (q : IssueReady s)
    (clean : s.chiStaged = none) (clear : s.pendingResume = false) (upper : s.rsm.extractLsb' 20 12 = 0) (idle : s.ext.node.deadline = none)
    (pc : s.pc+1 < Spec.Flex.ichLimit) :
    ∃ u, stepInstr s runningRsm = some u ∧ u.rsm = 4 ∧ u.pendingResume = false ∧
      u.wallClock = s.wallClock+1 ∧ u.ext.node.deadline = none := by
  rw [restore s q clean clear upper, free_step _ pc (Nat.lt_of_succ_lt pc) rfl rfl
    (by change ∀ t, s.ext.node.deadline = some t → _; simp [idle])]
  exact ⟨_, rfl, rfl, rfl, rfl, idle⟩

private theorem wake (s : Machine) (pc : s.pc < Spec.Flex.ichLimit)
    (last : s.lastIchPc < Spec.Flex.ichLimit) (held : s.holdAt = some arm)
    (aligned : s.resumeMisaligned = false) (running : s.rsm = 4) (deadline : s.ext.node.deadline = some t)
    (ready : arm ≤ t) (now : s.wallClock ≤ t) :
    Peripherals.settle s true =
      some {(advance s t) with
        holdAt := none, pendingResume := false,
        wallClock := t, fetchAt := t, ext.node.deadline := none} := by
  change settle s true = _
  simp +ground [Spec.Flex.ichLimit] at pc last
  simp +ground [settle, pc, last, held, running, deadline, guard, request,
    advance, Nat.max_eq_right now, ready, aligned]
  split <;> rfl

private def latch (s : Machine) (v : Word) : Machine :=
  {s with
    chiStaged := none, gloStaged := none, csrReady := s.csrReady.set! timAddr.toNat (s.wallClock+1+csrGap)
    ext.node.tim := v, ext.node.deadline := some (s.wallClock + v.toNat)
    ext.node.bgnStamp := s.ext.node.clockOffset + BitVec.ofNat 64 (s.wallClock+1)
    ext.node.endStamp := s.ext.node.clockOffset + BitVec.ofNat 64 (s.wallClock+v.toNat)}

private theorem low (s : Machine) (hi lo) (clear : s.pendingResume = false) (stage : s.chiStaged = some (timAddr,hi))
    (valid : timMinLoad ≤ (hi ++ lo : Word).toNat) :
    issue s (.clo timAddr lo .next) = some (latch s (hi ++ lo),false) := by
  change 10 ≤ (hi ++ lo : Word).toNat at valid
  simp +ground [issue,stage,writeCsr,csrClass,commit,Peripherals.kind,Peripherals.put,
    cohPut,clear,valid,guard,latch,carrier,wrap]

/-- The three actual TIM instructions on the Flex wrapper. No quiescence
assumption on SPI lanes. Only the timer can release this HOLD. -/
theorem flex_timer (s : NodeState Spec.Flex.Ext) (n : Nat) (q : IssueReady s)
    (running : s.rsm = 4) (clear : s.pendingResume = false)
    (idle : s.ext.node.deadline = none) (pc : s.pc+3 < Spec.Flex.ichLimit)
    (small : 11 ≤ n) (bound : n ≤ 2^32) :
    ∃ u, runBody s (timWait n) = some u ∧ u.pc = s.pc+3 ∧
      u.wallClock = s.wallClock+n ∧ u.fetchAt = u.wallClock ∧ u.holdAt = none ∧
      u.rsm = 4 ∧ u.pendingResume = false ∧ u.ext.node.deadline = none ∧
      u.resumeMisaligned = false := by
  let v := BitVec.ofNat 32 (n-1)
  let hi := v.extractLsb' 20 12
  let lo := v.extractLsb' 0 20
  have parts : (hi ++ lo).toNat = n-1 := timParts n bound
  have valid : timMinLoad ≤ (hi ++ lo).toNat := by rw [parts]; unfold timMinLoad; omega
  have room : s.pc+3 < ichCapacity := Nat.lt_trans pc (by decide)
  let c := Instr.chi timAddr hi
  let a := finish s (stageHigh {s with gloStaged := none} timAddr hi) c false
  let u := advance a a.wallClock
  have hc : stepInstr s c = some u := by
    rw [step_of_issue q (u := (stageHigh {s with gloStaged := none} timAddr hi))
      (j := false) (by rfl)]
    exact free_step a (by change s.pc+1 < _; omega) (by change s.pc < _; omega)
      rfl running (by change ∀ t, s.ext.node.deadline = some t → _; simp [idle])
  have qu : IssueReady u := ⟨rfl,q.aligned,rfl,by change s.pc+1 < _; omega⟩
  let l := Instr.clo timAddr lo .next
  let b := finish u (latch u (hi ++ lo)) l false
  let w := advance b b.wallClock
  let t := s.wallClock + 1 + (hi ++ lo).toNat
  have hl : stepInstr u l = some w := by
    rw [step_of_issue qu (low u hi lo (by simp [u,a,advance,finish,stageHigh,clear]) rfl valid)]
    apply free_step b (by change s.pc+2 < _; omega) (by change s.pc+1 < _; omega) rfl running
    change ∀ x, some t = some x → s.wallClock+1+1 < x
    simp [t,parts]; omega
  have qw : IssueReady w := ⟨rfl,q.aligned,rfl,by change s.pc+2 < _; omega⟩
  let h := timerHold
  let z := finish w (timerArmed w) h false
  have clean : w.pendingResume = false := by
    simp [w, b, u, a, advance, finish, latch, clear,stageHigh]
  have held : z.holdAt = some (w.wallClock+2) := by
    simp +ground [z,finish,h,timerArmed,Instr.flow,clean,holdArmCycles]
  have due : w.wallClock+2 ≤ t := by
    change s.wallClock+1+1+2 ≤ t
    unfold t; omega
  have released := wake z pc (by change s.pc+2 < _; omega) held q.aligned rfl
    (show z.ext.node.deadline = some t from rfl) due
    (by change w.wallClock+1 ≤ t; omega)
  have last : stepInstr w h = _ :=
    (step_of_issue qw (issue_timerHold w clean) (by simp [clean])).trans released
  change ∃ x, (stepInstr s c >>= fun i => stepInstr i l >>= fun j => stepInstr j h >>= some) =
    some x ∧ _
  simp only [hc, hl, last, bind, Option.bind_some]
  exact ⟨_,rfl,rfl,by change t = _; unfold t; omega,rfl,rfl,rfl,rfl,rfl,q.aligned⟩

end RTMQ.Lowering.DriverWait
