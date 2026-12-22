import RTMQ.Conversion.ProgramToMachine.BarrierExecution
import RTMQ.Checker.Call
namespace RTMQ.Lowering.ProgramCFG
open RTMQ.Spec RTMQ.IR CoreDefs
variable {s u : Master.State}

/-- A complete input history for one wait. The input levels are already
in extTtlIn. Only the first qualifying event during the armed interval
can fire this wait. Earlier arrivals during setup are outside the ABI. -/
structure Arrival where
  atTick : Nat
  release : Nat
def Arrival.next (a : Arrival) := a.atTick + a.release + 1

def First (b : MasterState) (arm : Nat) : Option Arrival → Prop
  | none => ∀ t, arm ≤ t → gpioEvents b t = 0
  | some e => arm ≤ e.atTick ∧ gpioEvents b e.atTick ≠ 0 ∧
      ∀ t, arm ≤ t → t < e.atTick → gpioEvents b t = 0

def tag (b : MasterState) (t : Nat) :=
  let stamp := (b.ttsOffset + BitVec.ofNat 32 t).extractLsb' 0 31
  if b.taggerFifo.length < 8192 then
    {b with taggerFifo := b.taggerFifo ++ [(stamp,gpioEvents b t)]} else b

def resumed (s : Master.State) (a : Arrival) : Master.State :=
  {s with holdAt := none, pendingResume := false, wallClock := a.atTick+a.release, fetchAt := a.atTick+a.release, ext.board := tag s.ext.board a.atTick}

theorem gpio_arrived (q : Straight.Suspended s 128) (e : Arrival)
    (valid : First s.ext.board (s.wallClock+1) (some e)) :
    triggerGpioWakeup s e.atTick 0 e.release = some (resumed s e) := by
  obtain ⟨arm,event,_⟩ := valid
  have early : s.wallClock ≤ e.atTick := by omega
  simp [gpioEvents] at event
  by_cases space : s.ext.board.taggerFifo.length < 8192 <;>
    simp [triggerGpioWakeup,externalArrival,early,q.held,settleTimer,q.idle,Id.run,pure,guard,
      event,space,q.source,resumeAt,q.aligned,arm,resumed,tag,gpioEvents] <;> try rfl
  conv => lhs;rw [← show ({s.ext with deadline := s.ext.deadline} : MasterExt) = s.ext from rfl]
  rw [q.idle]

/-- A silent observation advances wall time but leaves the original
arming tick and the entire machine snapshot otherwise unchanged. -/
def parkedAt (s : Master.State) (t : Nat) : Master.State :=
  {s with wallClock := t, fetchAt := t}

structure Silent (s u : Master.State) : Prop where
  initial : Straight.Suspended s 128
  later : s.wallClock ≤ u.wallClock
  same : u = parkedAt s u.wallClock
  quiet : ∀ t, s.wallClock+1 ≤ t → t ≤ u.wallClock → gpioEvents s.ext.board t = 0

theorem Silent.start (q : Straight.Suspended s 128) : Silent s s := by
  refine ⟨q,Nat.le_refl _,?_,fun t a b => by omega⟩
  exact congrArg (fun t => ({s with fetchAt := t} : Master.State)) q.fetched

theorem Silent.blocked (h : Silent s u) :
    u.pc = s.pc ∧ u.ext.board = s.ext.board ∧ u.holdAt = some (s.wallClock+1) ∧
      ∀ im n, runImage im (n+1) u = none := by
  have hold : u.holdAt = some (s.wallClock+1) := by rw [h.same];exact h.initial.held
  exact ⟨by rw [h.same];rfl,by rw [h.same];rfl,hold,no_fetch hold⟩

theorem Silent.sameWake (h : Silent s u) (t d : Nat) (later : u.wallClock ≤ t) :
    triggerGpioWakeup u t 0 d = triggerGpioWakeup s t 0 d := by
  have init := h.initial
  have pre := Nat.le_trans h.later later
  have eq : externalArrival u t = externalArrival s t := by
    rw [h.same]
    simp [externalArrival,parkedAt,init.held,init.fetched,later,pre,guard,Nat.max_eq_left later,Nat.max_eq_left pre]
  unfold triggerGpioWakeup
  rw [eq]

theorem Silent.extend (h : Silent s u) (t d : Nat) (later : u.wallClock ≤ t)
    (quiet : ∀ j, u.wallClock < j → j ≤ t → gpioEvents s.ext.board j = 0)
    (armed : s.wallClock+1 ≤ t) :
    ∃ v, triggerGpioWakeup u t 0 d = some v ∧ v.wallClock = t ∧ Silent s v := by
  have init := h.initial
  have during : ∀ j, s.wallClock+1 ≤ j → j ≤ t → gpioEvents s.ext.board j = 0 := by
    intro j a b
    by_cases early : j ≤ u.wallClock
    · exact h.quiet j a early
    · exact quiet j (by omega) b
  have no := during t armed (Nat.le_refl _)
  refine ⟨parkedAt s t,?_,rfl,init,by change s.wallClock ≤ t; omega,rfl,during⟩
  rw [h.sameWake t d later]
  simp [gpioEvents] at no
  have early : s.wallClock ≤ t := by omega
  simp [triggerGpioWakeup,externalArrival,early,init.held,settleTimer,init.idle,Id.run,
    pure,guard,no,parkedAt,init.fetched,Nat.max_eq_left early]

/-- The first resumed fetch restores TIM. The new island is available
one cycle later. No wake is inferred from the observed output trace. -/
theorem gpio_progress (q : Straight.Suspended s 128) (e : Arrival)
    (valid : First s.ext.board (s.wallClock+1) (some e))
    (room : s.pc+1 < ichCapacity) (link : linkReadable s) :
    ∃ v z, triggerGpioWakeup s e.atTick 0 e.release = some v ∧
      v.pc = s.pc ∧ v.wallClock = e.atTick + e.release ∧
      stepInstr v runningRsm = some z ∧ Call.Ready z ∧
      z.pc = s.pc+1 ∧ z.wallClock = e.next ∧ z.ext.board = tag s.ext.board e.atTick ∧
      z.ext.sent = s.ext.sent ∧ z.gloStaged = none ∧
      z.stkWriteReadyAt = s.stkWriteReadyAt ∧ z.tcsReady = s.tcsReady ∧ Straight.Frame s z := by
  let v := resumed s e
  let z := finish v (Straight.rsm v 4) runningRsm false
  have ok : Quiet v := ⟨⟨rfl,q.aligned,rfl,by change s.pc < _;omega⟩,q.idle⟩
  refine ⟨v,z,gpio_arrived q e valid,rfl,rfl,Straight.mask_step v ok q.high rfl (by change s.rsm.extractLsb' 20 12 = 0; rw [q.source]; rfl) 4 (by decide),
    ⟨⟨⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,rfl,rfl,rfl⟩,?_⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩⟩
  have early := valid.1
  simp +ground [linkReadable,z,v,resumed,Straight.rsm,finish,Peripherals.selector,
    BoardIO.selector,Vector.set!,Vector.getD,runningRsm] at link ⊢
  omega

/-- An arrival before the suspended clock is stale. At the HOLD issue
    tick even a qualifying input can only set the misalignment flags. -/
theorem before_arm {s : Master.State} (h : Straight.Suspended s 128) (t release : Nat)
    (early : t < s.wallClock+1) :
    ∀ u, triggerGpioWakeup s t 0 release = some u →
      u.holdAt = s.holdAt ∧ u.pc = s.pc ∧
      (gpioEvents s.ext.board t ≠ 0 → u.pendingResume ∧ u.resumeMisaligned) := by
  intro u ok
  by_cases a : s.wallClock ≤ t
  · have eq : t = s.wallClock := by omega
    subst t
    by_cases high : gpioEvents s.ext.board s.wallClock = 0 <;>
      simp [gpioEvents] at high <;> by_cases small : s.ext.board.taggerFifo.length < 8192 <;>
      simp [triggerGpioWakeup,externalArrival,h.held,settleTimer,h.idle,Id.run,pure,guard,
        h.source,resumeAt,h.aligned,show ¬s.wallClock+1 ≤ s.wallClock by omega,small,high] at ok <;>
      subst u <;> simp [gpioEvents,high,h.held] <;> exact ⟨rfl,rfl,rfl,rfl⟩
  · simp [triggerGpioWakeup,externalArrival,a,guard] at ok; contradiction

end RTMQ.Lowering.ProgramCFG
