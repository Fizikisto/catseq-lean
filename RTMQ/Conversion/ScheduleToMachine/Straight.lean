import RTMQ.Conversion.ScheduleToMachine.Wait

/-! Common launch, running and terminal semantics for coherent boards. -/
namespace RTMQ.Lowering.Straight
open RTMQ.Spec CoreDefs

abbrev State (B : Type) := NodeState (CohExt B)
variable {B : Type} [BoardIO B]

structure Launch (s : State B) : Prop extends Quiet s where
  pc : s.pc = 0
  clear : s.pendingResume = false
  upper : s.rsm.extractLsb' 20 12 = 0
  clean : s.chiStaged = none

structure Ready (s : State B) : Prop extends Quiet s where
  enabled : s.rsm = 4
  clear : s.pendingResume = false
  clean : s.chiStaged = none

structure Frame (s u : State B) : Prop where
  stack : u.stk = s.stk
  link : u.lnk = s.lnk
  switched : u.stkReadReadyAt = s.stkReadReadyAt
  data : ∀ i : Fin 4096, fixedGprLimit ≤ i.val →
    u.tcsMem[i] = s.tcsMem[i] ∧ u.tcsReady[i] = s.tcsReady[i]

omit [BoardIO B] in
theorem Frame.trans {s t u : State B} (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨b.stack.trans a.stack,b.link.trans a.link,b.switched.trans a.switched, fun i hi =>
    ⟨(b.data i hi).1.trans (a.data i hi).1,(b.data i hi).2.trans (a.data i hi).2⟩⟩

def startup : List Instr := [.glo 29 0,IR.lowRsm 4]
def shutdown : List Instr := [IR.lowRsm 0,.nop .hold]

def rsm (s : State B) (v : Word) : State B :=
  {s with
    rsm := v, pendingResume := false, gloStaged := none, chiStaged := none,
    csrReady := s.csrReady.set! rsmAddr.toNat (s.wallClock+1+csrGap)}

theorem mask_step (s : State B) (q : Quiet s) (clean : s.chiStaged = none)
    (clear : s.pendingResume = false) (upper : s.rsm.extractLsb' 20 12 = 0) (v : BitVec 20) (valid : v = 0 ∨ v = 4 ∨ v = 2 ∨ v = 0x80) :
    stepInstr s (.clo rsmAddr v .next) =
      some (finish s (rsm s (v.zeroExtend 32)) (.clo rsmAddr v .next) false) := by
  rw [step_of_issue q.toIssueReady (u := rsm s (v.zeroExtend 32)) (j := false)]
  · exact settle_idle (finish s (rsm s (v.zeroExtend 32)) (.clo rsmAddr v .next) false) q.idle _
  · have hz : retainedHigh s rsmAddr = 0 := upper
    rcases valid with h|h|h|h <;> subst v <;> simp only [issue,clean,hz] <;>
      simp +ground [rsm,writeCsr,csrClass,commit,clear]

theorem start_regs (s : State B) (launch : Launch s) :
    ∃ u, runBody s startup = some u ∧ Ready u ∧ u.pc = 2 ∧ u.wallClock = s.wallClock+2 ∧
      u.ext.board = s.ext.board ∧ u.ext.sent = s.ext.sent ∧ Frame s u ∧
      u.tcsMem = s.tcsMem.set! 29 0 ∧ u.tcsReady = s.tcsReady.set! 29 (s.wallClock+1+tcsGap) ∧
      u.selectorReady = s.selectorReady ∧
      u.csrReady.getD ttlAddr.toNat 0 = s.csrReady.getD ttlAddr.toNat 0 ∧
      (linkReadable s → linkReadable u) := by
  let g := Instr.glo 29 0
  let next := {s with
    gloStaged := some 29, tcsMem := s.tcsMem.set! 29 0,
    tcsReady := s.tcsReady.set! 29 (s.wallClock+1+tcsGap)}
  let t := finish s next g false
  have first : stepInstr s g = some t :=
    (step_of_issue launch.toIssueReady (u := next) (j := false) (by rfl')).trans
      (settle_idle t launch.idle _)
  have tp : t.pc = 1 := by change s.pc + 1 = 1; rw [launch.pc]
  have tq : Quiet t := ⟨⟨rfl,launch.aligned,rfl,by rw [tp]; decide⟩,launch.idle⟩
  let u := finish t (rsm t 4) (.clo rsmAddr 4 .next) false
  have pc : u.pc = 2 := by change t.pc + 1 = 2; rw [tp]
  refine ⟨u,?_,⟨⟨⟨rfl,launch.aligned,rfl,by rw [pc]; decide⟩,launch.idle⟩,rfl,rfl,rfl⟩,pc,rfl,rfl,rfl,⟨rfl,rfl,rfl,?_⟩,rfl,rfl,rfl,?_,?_⟩
  · change (stepInstr s g).bind _ = _
    rw [first,Option.bind_some]
    change (stepInstr t (.clo rsmAddr 4 .next)).bind some = _
    have tc : t.pendingResume = false := by simp [t,finish,next,g,launch.clear]
    rw [mask_step t tq launch.clean tc launch.upper 4 (.inr (.inl rfl))]
    rfl
  · intro i hi
    change 32 ≤ i.val at hi
    change (s.tcsMem.set! 29 0)[i] = _ ∧ (s.tcsReady.set! 29 _)[i] = _
    simp [Vector.set!,show 29 ≠ i.val by omega]

  · simp +ground [u,t,finish,rsm,next,g,Vector.getD,Vector.set!]
  · intro ok
    simp +ground [linkReadable,u,t,finish,rsm,next,g,Vector.getD,Vector.set!] at ok ⊢
    omega

theorem start (s : State B) (launch : Launch s) :
    ∃ u, runBody s startup = some u ∧ Ready u ∧ u.pc = 2 ∧ u.wallClock = s.wallClock+2 ∧
      u.ext.board = s.ext.board ∧ u.ext.sent = s.ext.sent ∧ Frame s u := by
  obtain ⟨u,a,b,c,d,e,f,g,_⟩ := start_regs s launch
  exact ⟨u,a,b,c,d,e,f,g⟩

structure Suspended (s : State B) (mask : Word) : Prop where
  source : s.rsm = mask
  clear : s.pendingResume = false
  aligned : s.resumeMisaligned = false
  idle : s.ext.deadline = none
  held : s.holdAt = some (s.wallClock+1)
  fetched : s.fetchAt = s.wallClock
  high : s.chiStaged = none
  low : s.gloStaged = none

abbrev Stopped (s : State B) := Suspended s 0

theorem suspend (s : State B) (v : BitVec 20) (mask : v = 0 ∨ v = 0x80) (ready : Quiet s) (clean : s.chiStaged = none)
    (clear : s.pendingResume = false) (upper : s.rsm.extractLsb' 20 12 = 0) (room : s.pc+1 < ichCapacity) :
    ∃ u, runBody s [.clo rsmAddr v .next,.nop .hold] = some u ∧ Suspended u (v.zeroExtend 32) ∧ u.pc = s.pc+2 ∧
      u.wallClock = s.wallClock+2 ∧ u.ext.board = s.ext.board ∧ u.ext.sent = s.ext.sent ∧
      u.stkWriteReadyAt = s.stkWriteReadyAt ∧ u.tcsReady = s.tcsReady ∧ Frame s u ∧ u.tcsMem = s.tcsMem ∧ (linkReadable s → linkReadable u) := by
  let t := finish s (rsm s (v.zeroExtend 32)) (.clo rsmAddr v .next) false
  have tq : IssueReady t := ⟨rfl,ready.aligned,rfl,room⟩
  let u := finish t {t with gloStaged := none,chiStaged := none} (.nop .hold) false
  have last : stepInstr t (.nop .hold) = some u :=
    (step_of_issue tq (u := {t with gloStaged := none,chiStaged := none}) (j := false) rfl).trans
      (settle_idle u ready.idle _)
  refine ⟨u,?_,⟨rfl,rfl,ready.aligned,ready.idle,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,rfl,?_⟩
  case refine_2 =>
    intro ok
    simp +ground [linkReadable,u,t,finish,rsm,Vector.getD,Vector.set!] at ok ⊢
    omega
  change (stepInstr s (.clo rsmAddr v .next)).bind (fun v => (stepInstr v (.nop .hold)).bind some) = _
  have first : stepInstr s (.clo rsmAddr v .next) = some t :=
    mask_step s ready clean clear upper v (by rcases mask with rfl | rfl <;> decide)
  rw [first,Option.bind_some,last]
  rfl

theorem stop (s : State B) (ready : Quiet s) (clean : s.chiStaged = none)
    (clear : s.pendingResume = false) (upper : s.rsm.extractLsb' 20 12 = 0) (room : s.pc+1 < ichCapacity) :
    ∃ u, runBody s shutdown = some u ∧ Stopped u ∧ u.pc = s.pc+2 ∧
      u.wallClock = s.wallClock+2 ∧ u.ext.board = s.ext.board ∧ u.ext.sent = s.ext.sent ∧
      u.stkWriteReadyAt = s.stkWriteReadyAt ∧ u.tcsReady = s.tcsReady ∧ Frame s u := by
  obtain ⟨u,a,b,c,d,e,f,g,h,j,_⟩ := suspend s 0 (.inl rfl) ready clean clear upper room
  exact ⟨u,a,b,c,d,e,f,g,h,j⟩

theorem wait (policy : Gap.Policy) (s : State B) (ready : Ready s) (d : Nat) (bound : d ≤ 2^32)
    (room : s.pc + (Gap.emit policy d).length < ichCapacity) :
    ∃ u, runBody s (Gap.emit policy d) = some u ∧ Ready u ∧
      u.pc = s.pc+(Gap.emit policy d).length ∧ u.wallClock = s.wallClock+d ∧
      u.ext.board = s.ext.board ∧ u.ext.sent = s.ext.sent ∧ u.cursor = s.cursor ∧
      u.tcsMem = s.tcsMem ∧ u.tcsReady = s.tcsReady ∧ Frame s u := by
  unfold Gap.emit at room ⊢
  split at room <;> rename_i h <;> simp only [h,↓reduceIte]
  · rw [timWait_length] at room ⊢
    obtain ⟨_,u,run,pc,clock,free,fetch,idle,view,aligned,clear,mask,clean⟩ :=
      wait_tim_sound s d (Gap.legal h) bound ready.toQuiet (by omega) ready.clear
    have board := congrArg (fun z => z.2.2.2.2.2.2.board) view
    change u.ext.board = s.ext.board at board
    refine ⟨u,run,⟨⟨⟨free,aligned,fetch.symm,by omega⟩,idle⟩,mask,clear,clean⟩,
      pc,clock,board,?_,?_,congrArg Prod.fst view,congrArg (fun z => z.2.1) view,?_⟩
    · exact congrArg (fun z => z.2.2.2.2.2.2.sent) view
    · exact congrArg (fun z => z.2.2.2.2.1) view
    · simp only [waitView,Prod.mk.injEq] at view
      exact ⟨view.2.2.1,view.2.2.2.1,view.2.2.2.2.2.1,fun _ _ => by rw [view.1,view.2.1];simp⟩
  · obtain ⟨_,u,run,q,pc,clock,f⟩ := wait_linear_sound s d ready.toQuiet room
    refine ⟨u,run,⟨q,f.mask.trans ready.enabled,f.clear ready.clear,f.high ready.clean⟩,
      pc,clock,by rw [f.peripheral],by rw [f.peripheral],f.cursor,f.memory,f.ready,
      ⟨f.stack,f.link,f.switched,fun _ _ => by rw [f.memory,f.ready];simp⟩⟩

def maskValue (s : NodeState E) : AmkMask → Option Word
  | .xp x p => some (xpVal x p)
  | .reg r => readTcs s.toCoreState r

def sourceValue (s : NodeState E) : AmkSrc → Option Word
  | .xp x p => some (xpVal x p)
  | .reg r => readTcs s.toCoreState r
  | .imm n => some (n.signExtend 32)
  | .csr _ => none

end RTMQ.Lowering.Straight
