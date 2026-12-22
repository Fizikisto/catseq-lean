import RTMQ.Checker.Call
import RTMQ.Peripheral.Flex.Selection

namespace RTMQ.Lowering.FlexTimer
open RTMQ.Spec RTMQ.Lowering.CoreDefs
open RTMQ.Assembly.FlexSelect (Machine)

open Lean in
run_cmd do
  modifyEnv fun e => addAlias e `RTMQ.Lowering.FlexTimer.timerLatch
    (mkPrivateNameCore `RTMQ.Machine.SpecLemmas `RTMQ.Lowering.timerLatch)
  for id in [`request, `settle, `carrier, `wrap, `reserved] do
    modifyEnv fun e => addAlias e (`RTMQ.Lowering.FlexTimer ++ id)
      (mkPrivateNameCore `RTMQ.Spec.Boards.Flex (`RTMQ.Spec.Flex ++ id))

def view (s : Machine) : NodeState (CohExt Spec.Flex.State) := ⟨s.toCoreState,s.ext.node⟩

private def atTime (s : Machine) (t : Nat) : Machine :=
  {s with ext.node.board := Spec.Flex.advance s.ext.node.board t}

private theorem running (s : Machine) (enable : s.rsm = 4) (free : s.holdAt = none)
    (pc : s.pc < Spec.Flex.ichLimit) (last : s.lastIchPc < Spec.Flex.ichLimit)
    (idle : ∀ t, s.ext.node.deadline = some t → s.wallClock < t) :
    Peripherals.settle s true = some (atTime s s.wallClock) := by
  change settle s true = _
  simp [settle,pc,last,guard,free,enable]
  cases d : s.ext.node.deadline with
  | none => simp; split <;> simp +ground [atTime,d]
  | some t =>
    have later := Nat.not_le.mpr (idle t d)
    simp [later]
    split <;> simp +ground [atTime,d]

private def wake (s : Machine) (t : Nat) : Machine :=
  {atTime s t with holdAt := none, pendingResume := false, fetchAt := t, wallClock := t,
                   ext.node.deadline := none}

private theorem held (s : Machine) (t arm : Nat) (enable : s.rsm = 4)
    (aligned : s.resumeMisaligned = false) (free : s.holdAt = some arm) (due : s.ext.node.deadline = some t)
    (pc : s.pc < Spec.Flex.ichLimit) (last : s.lastIchPc < Spec.Flex.ichLimit)
    (later : s.wallClock ≤ t) (ready : arm ≤ t) :
    Peripherals.settle s true = some (wake s t) := by
  change settle s true = _
  simp [settle,pc,last,guard,free,enable,due]
  simp +ground [request,free,aligned,ready,Nat.max_eq_right later]
  split <;> simp +ground [wake,atTime,enable,aligned]

private def load (s : Machine) (v : Word) : Machine :=
  let u := timerLatch (view s) v
  ⟨u.toCoreState,{s.ext with node := u.ext}⟩

private theorem issued (s : Machine) (hi : BitVec 12) (lo : BitVec 20)
    (clear : s.pendingResume = false) (stage : s.chiStaged = some (timAddr,hi)) (valid : timMinLoad ≤ (hi ++ lo).toNat) :
    issue s (.clo timAddr lo .next) = some (load s (hi ++ lo),false) := by
  change 10 ≤ (hi ++ lo).toNat at valid
  simp +ground [issue,stage,writeCsr,csrClass,commit,Peripherals.kind,Peripherals.put,cohPut,
    reserved,carrier,wrap,clear,valid,guard,load,timerLatch,view]

private theorem fetch_words {im : Array Word} {s : Machine} {i : Instr}
    (size : im.size ≤ Spec.Flex.ichLimit) (room : s.pc < Spec.Flex.ichLimit)
    (word : im[s.pc]? = some (encode i)) : Spec.Flex.fetch im s = stepInstr s i := by
  simp [Spec.Flex.fetch,size,room,word,decode_encode,guard]

open RTMQ.Assembly.FlexSelect

/-- Include the three settle points. An active transfer may complete in
any of them. A timer wait never rewrites the mailbox or the exception state. -/
structure Frame (s u : Machine) : Prop where
  scratch : u.ext.node.scratch = s.ext.node.scratch
  scp : u.ext.node.scp = s.ext.node.scp
  enables : u.excEnable = s.excEnable
  flags : u.excFlags = s.excFlags
  board : u.ext.node.board =
    Spec.Flex.advance (Spec.Flex.advance (Spec.Flex.advance s.ext.node.board (s.wallClock+1))
      (s.wallClock+2)) u.wallClock

private theorem frame_steps {s u v z : Machine}
    (one : u.ext.node.board = Spec.Flex.advance s.ext.node.board (s.wallClock+1))
    (two : v.ext.node.board = Spec.Flex.advance u.ext.node.board (s.wallClock+2))
    (three : z.ext.node.board = Spec.Flex.advance v.ext.node.board z.wallClock)
    (a : z.ext.node.scratch = s.ext.node.scratch) (b : z.ext.node.scp = s.ext.node.scp)
    (c : z.excEnable = s.excEnable) (d : z.excFlags = s.excFlags) : Frame s z :=
  ⟨a,b,c,d,by rw [three,two,one]⟩

theorem Frame.quiet {s u : Machine} (h : Frame s u)
    (later : s.wallClock+2 ≤ u.wallClock)
    (idle : Spec.Flex.NoCompletionThrough s.ext.node.board u.wallClock) :
    let b := u.ext.node.board
    let e := s.ext.node.board
    b.spi = e.spi ∧ b.trace = e.trace ∧ b.cou = e.cou ∧ b.iou = e.iou ∧
    b.gpio = e.gpio ∧ b.tags = e.tags ∧ b.stampOffset = e.stampOffset ∧
    b.caps = e.caps ∧ b.ldac = e.ldac := by
  have q (b : Spec.Flex.State) (t limit : Nat) (le : t ≤ limit)
      (silent : Spec.Flex.NoCompletionThrough b limit) :
      Spec.Flex.NoCompletionThrough (Spec.Flex.advance b t) limit := by
    rw [advanced _ _ (before silent le)]
    exact silent
  have one := q _ (s.wallClock+1) _ (by omega) idle
  have two := q _ (s.wallClock+2) _ later one
  dsimp only
  rw [h.board,advanced _ _ two,advanced _ _ (before one later),
      advanced _ _ (before idle (by omega))]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A resident service can spend an exact timer delay without clobbering
its caller. Use Flex settling at every tick, including pending SPI work. -/
theorem wait_frame {im : Array Word} {s : Machine} {hi : BitVec 12} {lo : BitVec 20}
    (size : im.size ≤ Spec.Flex.ichLimit) (code : EncodedAt im s.pc (timerWords hi lo))
    (room : s.pc + 3 < Spec.Flex.ichLimit) (ok : IssueReady s)
    (idle : s.ext.node.deadline = none) (enable : s.rsm = 4) (clear : s.pendingResume = false)
    (valid : timMinLoad ≤ (hi ++ lo).toNat) :
    ∃ u, Iter (Spec.Flex.fetch im) 3 s = some u ∧ Call.Untouched (view s) (view u) ∧
      u.pc = s.pc + 3 ∧ u.wallClock = s.wallClock + 1 + (hi ++ lo).toNat ∧
      u.fetchAt = u.wallClock ∧ u.holdAt = none ∧ u.rsm = 4 ∧ u.ext.node.deadline = none ∧
      u.pendingResume = false ∧ u.resumeMisaligned = false ∧ u.lnk = s.lnk ∧ Frame s u := by
  let c := Instr.chi timAddr hi
  let l := Instr.clo timAddr lo .next
  let n := timerHold
  let a := finish s (stageHigh {s with gloStaged := none} timAddr hi) c false
  let u := atTime a a.wallClock
  have cap : s.pc+3 < ichCapacity := Nat.lt_trans room (by decide)
  have first : Spec.Flex.fetch im s = some u := by
    have word : im[s.pc]? = some (encode c) := code 0 (by simp [timerWords])
    rw [fetch_words size (by omega) word]
    rw [step_of_issue ok (u := (stageHigh {s with gloStaged := none} timAddr hi)) (j := false) rfl]
    exact running a enable rfl (show s.pc+1 < _ by omega) (by change s.pc < _;omega)
      (fun t impossible => by change s.ext.node.deadline = _ at impossible;rw [idle] at impossible; contradiction)
  have qu : IssueReady u := ⟨rfl,ok.aligned,rfl,show s.pc+1 < _ by omega⟩
  let b := finish u (load u (hi ++ lo)) l false
  let v := atTime b b.wallClock
  let t := s.wallClock + 1 + (hi ++ lo).toNat
  have later : s.wallClock + 4 ≤ t := by unfold t;unfold timMinLoad at valid;omega
  have second : Spec.Flex.fetch im u = some v := by
    have word : im[u.pc]? = some (encode l) := code 1 (by simp [timerWords])
    rw [fetch_words size (by change s.pc+1 < _;omega) word,
      step_of_issue qu (issued u hi lo (by simp [u,a,atTime,finish,stageHigh,clear]) rfl valid)]
    exact running b enable rfl (show s.pc+2 < _ by omega) (by change s.pc+1 < _;omega)
      (fun d hd => by change some t = some d at hd;cases hd;change s.wallClock+2 < t;omega)
  have qv : IssueReady v := ⟨rfl,ok.aligned,rfl,show s.pc+2 < _ by omega⟩
  let w := finish v (timerArmed v) n false
  have off : v.pendingResume = false := by
    simp [v,b,atTime,finish,load,timerLatch,view,u,a,clear,stageHigh]
  have pause : w.holdAt = some (s.wallClock+4) := by
    change (if n.flow == .hold && !v.pendingResume then some (v.wallClock+holdArmCycles)
      else none) = _
    rw [off]
    rfl
  have third : Spec.Flex.fetch im v = some (wake w t) := by
    have word : im[v.pc]? = some (encode n) := code 2 (by simp [timerWords])
    rw [fetch_words size (by change s.pc+2 < _;omega) word]
    rw [step_of_issue qv (issue_timerHold v off) (by simp [off])]
    exact held w t _ rfl ok.aligned pause rfl room (by change s.pc+2 < _;omega)
      (show s.wallClock+3 ≤ t by omega) later
  exact ⟨wake w t,by simp only [Iter,first,Option.bind_some,second,third],
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,ok.aligned,rfl,
    frame_steps (s := s) (u := u) (v := v) (z := wake w t) rfl rfl rfl rfl rfl rfl rfl⟩

end RTMQ.Lowering.FlexTimer
