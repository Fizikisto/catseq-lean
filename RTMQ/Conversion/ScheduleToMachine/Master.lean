import RTMQ.Conversion.ScheduleToMachine.Straight
import RTMQ.Conversion.BoardToSchedule.Peripheral

/-! Straight-line Master execution. Local register setup and waits do not
constitute TTL events. Keep the exact latch trace, even for a repeated level. -/
namespace RTMQ.Lowering.Master
open RTMQ.Spec RTMQ.IR CoreDefs

abbrev State := NodeState MasterExt

abbrev Frame := @Straight.Frame MasterState
abbrev startup := Straight.startup
abbrev shutdown := Straight.shutdown
abbrev Stopped := @Straight.Stopped MasterState

structure Launch (s : State) : Prop extends Straight.Launch s where
  outputs : s.ext.board.dio.getD 0 0 = 0
  empty : s.ext.board.trace = []

structure Ready (s : State) : Prop extends Straight.Ready s where
  outputs : s.ext.board.dio.getD 0 0 = 0
  earlier : ∀ e ∈ s.ext.board.trace, e.cycle < s.wallClock

def write (s : State) (m v : Word) : State :=
  let level := masked s.ext.board.ttl m v
  {s with
    chiStaged := none, gloStaged := none
    csrReady := s.csrReady.set! ttlAddr.toNat (s.wallClock+1+csrGap)
    ext.board.ttl := level
    ext.board.trace := ⟨s.wallClock,ttlAddr,m,level,none⟩ :: s.ext.board.trace}

open Straight (maskValue sourceValue)

private theorem unchanged (old m v dio : Word) (out : dio &&& m = 0) :
    (old ^^^ masked old m v) &&& dio = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have same := congrArg (fun x => x.getLsbD i) out
  cases h : m[i] <;> simp [masked,hi,h] at same ⊢
  simp [same]

private theorem commit (s : State) (m v : Word) (outputs : s.ext.board.dio.getD 0 0 &&& m = 0)
    (earlier : ∀ e ∈ s.ext.board.trace.head?, e.cycle < s.wallClock) (ne : m ≠ 0) :
    writeCsr {s with gloStaged := none,chiStaged := none} ttlAddr .next (some m) v 0 =
      some (write s m v,false) := by
  have distinct : (s.ext.board.trace.head?.map ObsEvent.cycle != some s.wallClock) = true := by
    cases h : s.ext.board.trace with
    | nil => rfl
    | cons e es =>
      rw [h] at earlier
      simp [Nat.ne_of_lt (earlier e (by simp))]
  have gpio (c : CoreState) (clock : c.wallClock = s.wallClock) (x : Word) (hx : x = masked s.ext.board.ttl m v) :
      gpioPut c s.ext.board.toGpio ttlAddr m x (-1) 0 =
        some {s.ext.board.toGpio with ttl := x,trace :=
          ⟨s.wallClock,ttlAddr,m,x,none⟩ :: s.ext.board.trace} := by
    have out : (s.ext.board.ttl ^^^ x) &&& s.ext.board.dio.getD 0 0#32 = 0#32 := by
      rw [hx];exact unchanged _ _ _ _ outputs
    simp +ground [gpioPut,recordCommit,out,distinct,clock,guard]
  change m ≠ 0#32 at ne
  simp +ground [writeCsr,csrClass,CoreDefs.commit,Peripherals.put,cohPut, csrValue,
    Peripherals.get,cohGet,Peripherals.kind,BoardIO.kind,BoardIO.get,BoardIO.put,gpioGet,ne]
  erw [gpio _ rfl _ rfl]
  rfl

theorem amk_masked_step {m : Word} (s : State) (ready : Quiet s)
    (outputs : s.ext.board.dio.getD 0 0 &&& m = 0)
    (earlier : ∀ e ∈ s.ext.board.trace.head?, e.cycle < s.wallClock)
    {a : AmkMask} {b : AmkSrc} {v : Word} (ne : m ≠ 0)
    (mask : maskValue s a = some m) (value : sourceValue s b = some v) :
    stepInstr s (.amk ttlAddr a b .next) =
      some (finish s (write s m v) (.amk ttlAddr a b .next) false) := by
  let u := finish s (write s m v) (.amk ttlAddr a b .next) false
  rw [step_of_issue ready.toIssueReady (u := write s m v) (j := false)]
  · exact settle_idle u ready.idle _
  · have h := commit s m v outputs earlier ne
    cases a <;> cases b <;> simp only [maskValue,sourceValue,Option.some.injEq] at mask value <;>
      try contradiction
    all_goals subst_vars
    all_goals simp +ground [issue, *] <;> exact h

theorem amk_step (s : State) (ready : Straight.Ready s)
    (outputs : s.ext.board.dio.getD 0 0 = 0)
    (earlier : ∀ e ∈ s.ext.board.trace.head?, e.cycle < s.wallClock)
    {a : AmkMask} {b : AmkSrc} {m v : Word} (ne : m ≠ 0)
    (mask : maskValue s a = some m) (value : sourceValue s b = some v) :
    stepInstr s (.amk ttlAddr a b .next) =
      some (finish s (write s m v) (.amk ttlAddr a b .next) false) :=
  amk_masked_step s ready.toQuiet (by rw [outputs];simp) earlier ne mask value

theorem amk (s : State) (ready : Ready s) (room : s.pc+1 < ichCapacity)
    {a : AmkMask} {b : AmkSrc} {m v : Word} (ne : m ≠ 0)
    (mask : maskValue s a = some m) (value : sourceValue s b = some v) :
    ∃ u, stepInstr s (.amk ttlAddr a b .next) = some u ∧ Ready u ∧
      u.pc = s.pc+1 ∧ u.wallClock = s.wallClock+1 ∧
      u.ext.board.ttl = masked s.ext.board.ttl m v ∧
      u.ext.board.trace = ⟨s.wallClock,ttlAddr,m,masked s.ext.board.ttl m v,none⟩ ::
        s.ext.board.trace ∧ Frame s u := by
  let u := finish s (write s m v) (.amk ttlAddr a b .next) false
  refine ⟨u,?_,⟨⟨⟨⟨rfl,ready.aligned,rfl,room⟩,ready.idle⟩,ready.enabled,?_,rfl⟩,
    ready.outputs,?_⟩,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩⟩
  · exact amk_step s ready.toReady ready.outputs
      (fun e h => ready.earlier e (List.mem_of_mem_head? h)) ne mask value
  · simp [u,finish,write,ready.clear]
  · intro e he
    change e ∈ _ :: s.ext.board.trace at he
    rcases List.mem_cons.mp he with rfl|mem
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ready.earlier _ mem)

/-- Exactly the observable state at a prefix boundary. -/
structure View where
  clock : Nat
  ttl : Word
  trace : List ObsEvent

def view (s : State) : View := ⟨s.wallClock,s.ext.board.ttl,s.ext.board.trace⟩
def View.delay (x : View) (d : Nat) : View := {x with clock := x.clock+d}
def View.edit (x : View) (m v : Word) : View :=
  let level := masked x.ttl m v
  ⟨x.clock+1,level,⟨x.clock,ttlAddr,m,level,none⟩ :: x.trace⟩

/-- A compositional proof about the words selected by the compiler. -/
structure Executes (xs : List Instr) (x y : View) : Prop where
  independent : ∀ i ∈ xs, i.pcIndependent = true
  run : ∀ s : State, Ready s → s.pc + xs.length < ichCapacity → view s = x →
    ∃ u, runBody s xs = some u ∧ Ready u ∧ u.pc = s.pc+xs.length ∧ view u = y ∧ Frame s u

theorem Executes.thenDo {xs ys : List Instr} {x y z : View}
    (a : Executes xs x y) (b : Executes ys y z) : Executes (xs ++ ys) x z := by
  constructor
  · intro i mem
    exact (List.mem_append.mp mem).elim (a.independent i) (b.independent i)
  intro s ready room eq
  rw [List.length_append] at room
  obtain ⟨t,r,p,h,e,f⟩ := a.run s ready (by omega) eq
  obtain ⟨u,r',p',h',e',f'⟩ := b.run t p (by omega) e
  refine ⟨u,?_,p',by rw [List.length_append,h',h,Nat.add_assoc],e',f.trans f'⟩
  unfold runBody at r r' ⊢
  rw [List.foldlM_append,r]
  exact r'

theorem Executes.delay (x : View) (d : Nat) (bound : d ≤ 2^32) :
    Executes (Gap.emit .fixed d) x (x.delay d) := by
  constructor
  · intro i mem
    unfold Gap.emit at mem
    split at mem
    · simp only [timWait,timerWords,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl <;> rfl
    · exact List.all_eq_true.mp (body_independent (linearWait_allowed _)) i mem
  intro s q room eq
  subst x
  obtain ⟨u,run,r,pc,time,per,_,_,_,_,f⟩ := Straight.wait .fixed s q.toReady d bound room
  have ready : Ready u := ⟨r,by rw [per]; exact q.outputs,by
    rw [per,time]; exact fun e he => Nat.lt_add_right _ (q.earlier e he)⟩
  exact ⟨u,run,ready,pc,by simp [view,View.delay,time,per],f⟩

theorem Executes.immediate (x : View) (a : AmkMask) (b : AmkSrc) (m v : Word)
    (ne : m ≠ 0) (mask : ∀ s : State, maskValue s a = some m)
    (value : ∀ s : State, sourceValue s b = some v) :
    Executes [.amk ttlAddr a b .next] x (x.edit m v) := by
  constructor
  · intro i mem
    rw [List.mem_singleton] at mem
    subst i
    cases b <;> try rfl
    all_goals simp +ground [Instr.pcIndependent]
    all_goals have bad := value {ext.board := {}}; contradiction
  intro s q room eq
  subst x
  obtain ⟨u,run,ready,pc,time,ttl,trace,f⟩ := amk s q room ne (mask s) (value s)
  refine ⟨u,?_,ready,pc,by simp [view,View.edit,time,ttl,trace],f⟩
  change (stepInstr s _).bind some = _
  rw [run]; rfl

theorem Executes.timer (x : View) (d : Nat) (lo : 11 ≤ d) (hi : d ≤ 2^32) :
    Executes (timWait d) x (x.delay d) := by
  have use : Gap.useTimer .fixed d := by
    simp only [Gap.useTimer,Bool.and_true,decide_eq_true_eq]
    exact lo
  simpa only [Gap.emit,use,↓reduceIte] using Executes.delay x d hi

/-- The bound is the actual fetch count. TIM advances time independently
of that count. The final HOLD arms one cycle beyond the last fetch. -/
structure Complete (image : Array Word) (s u : State) (y : View) : Prop where
  size : image.size ≤ ichCapacity
  fetched : runImage image image.size s = some u
  stopped : Stopped u
  pc : u.pc = image.size
  visible : view u = y.delay 2
  frame : Frame s u

/-- A reachable terminal hold terminates this execution even if linked
library words follow the client. -/
theorem Executes.prefix {s : State} (launch : Launch s) {xs : List Instr} {y : View}
    (exec : Executes xs ((view s).delay 2) y)
    (size : xs.length+4 ≤ ichCapacity) {image : Array Word}
    (atPC : EncodedAt image s.pc (startup ++ xs ++ shutdown)) :
    ∃ u, runImage image (xs.length+4) s = some u ∧ Stopped u ∧
      u.pc = xs.length+4 ∧ view u = y.delay 2 ∧ Frame s u := by
  obtain ⟨v,hv,r,pcv,cv,bv,_,fv⟩ := Straight.start s launch.toLaunch
  have pv : Ready v := ⟨r,by rw [bv]; exact launch.outputs,by simp [bv,launch.empty]⟩
  obtain ⟨w,hw,pw,pcw,vw,fw⟩ :=
    exec.run v pv (by omega) (by simp [view,View.delay,cv,bv])
  obtain ⟨u,hu,st,pc,clock,board,_,_,_,frame⟩ := Straight.stop w pw.toQuiet pw.clean pw.clear (by rw [pw.enabled]; rfl) (by omega)
  let code := startup ++ xs ++ shutdown
  have len : code.length = xs.length+4 := by simp [code,startup,shutdown,Straight.startup,Straight.shutdown]
  have run : runBody s code = some u := by
    unfold code
    unfold runBody at hv hw hu ⊢
    simp only [List.foldlM_append,hv,Option.bind_eq_bind,Option.bind_some,hw]
    exact hu
  have indep : ∀ i ∈ code, i.pcIndependent = true := by
    intro i mem
    simp only [code,startup,shutdown,Straight.startup,Straight.shutdown,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false] at mem
    rcases mem with ((rfl|rfl)|mem)|(rfl|rfl) <;> first | rfl | exact exec.independent _ mem
  have fetched := runBody_fetch _ _ _ _ atPC indep (by rw [launch.pc,len,Nat.zero_add]; exact size) run
  rw [len] at fetched
  refine ⟨u,fetched,st,by omega,?_,fv.trans (fw.trans frame)⟩
  · rw [← vw]; simp [view,View.delay,clock,board]

theorem Executes.complete {s : State} (launch : Launch s) {xs : List Instr} {y : View}
    (exec : Executes xs ((view s).delay 2) y)
    (size : xs.length+4 ≤ ichCapacity) :
    let image := ((startup ++ xs ++ shutdown).map encode).toArray
    ∃ u, Complete image s u y := by
  let code := startup ++ xs ++ shutdown
  have len : code.length = xs.length+4 := by simp [code,startup,shutdown,Straight.startup,Straight.shutdown]
  have atPC : EncodedAt (code.map encode).toArray s.pc code := by
    intro j h
    simp [launch.pc,h]
  obtain ⟨u,run,st,pc,visible,frame⟩ := exec.prefix launch size atPC
  have n : (code.map encode).toArray.size = xs.length+4 := by simp [len]
  exact ⟨u,by rw [n];exact size,by rw [n];exact run,st,pc.trans n.symm,visible,frame⟩

end RTMQ.Lowering.Master
