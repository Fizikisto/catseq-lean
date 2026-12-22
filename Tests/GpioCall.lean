import Conversion.CatSeqToRTMQ.Indexed.MasterPulse
import Conversion.CatSeqToRTMQ.Observation.Epoch
import RTMQ.Conversion.ProgramToMachine.GpioExecution

namespace Tests.GpioCall
open CatSeq RTMQ.Spec RTMQ.IR RTMQ.Lowering ProgramCFG

def prior : List Instr :=
  Straight.startup ++ [.amk ttlAddr (.xp 1 0) (.imm 1) .next] ++ linearWait 3 ++
    [.clo rsmAddr 128 .next,.nop .hold]
def after : List Instr :=
  [.amk ttlAddr (.xp 1 0) (.imm 0) .next] ++ linearWait 5

def board (pins : Nat → Word) : MasterState :=
  {ttl := 8, dio := #v[8,0,0,0], extTtlIn := pins}
def entry (pins : Nat → Word) : Master.State := {ext.board := board pins}
structure Setup where
  start : Master.State
  pins : Nat → Word
  low : Word
  ready : Straight.Launch start
  data : start.ext.board = {board pins with ttl := low}
  stack : start.stk = 0
  link : linkReadable start
  off : low &&& ~~~1 = low
  enabled : 8 &&& low = 8

def reset (pins : Nat → Word) : Setup :=
  ⟨entry pins,pins,8,⟨⟨⟨rfl,rfl,rfl,by change 0 < ichCapacity;decide⟩,rfl⟩,rfl,rfl,by change (0#32).extractLsb' 20 12 = 0;decide,rfl⟩,
    rfl,rfl,by simp [entry,linkReadable,Vector.getD,Peripherals.selector,BoardIO.selector],rfl,rfl⟩

def high (p : Setup) : MasterState :=
  {board p.pins with ttl := p.low ||| 1, trace := [⟨p.start.wallClock+2,ttlAddr,1,p.low ||| 1,none⟩]}

variable {im : Array Word} {p : Setup} {s : Master.State}
structure Held (p : Setup) (s : Master.State) : Prop where
  stopped : Straight.Suspended s 128
  pc : s.pc = 8
  time : s.wallClock = p.start.wallClock+8
  board : s.ext.board = high p
  link : linkReadable s
  stack : s.stk = 0
  frame : Straight.Frame p.start s

theorem prefix_run (placed : EncodedAt im 0 prior) (p : Setup) :
    ∃ v, runImage im 8 p.start = some v ∧ Held p v := by
  have ready := p.ready
  obtain ⟨a,run,q,pc,t,b,_,fa,_,_,_,_,lk⟩ := Straight.start_regs _ ready
  have start : Call.Ready a := ⟨q,lk p.link⟩
  obtain ⟨x,one,out⟩ := Call.Body.edge start (mask := 1) (value := 1) (a := .xp 1 0) (b := .imm 1)
    (by rw [b,p.data];exact (by decide : (#v[8,0,0,0] : Vector Word 4).getD 0 0 &&& 1 = 0)) (by rw [b,p.data];simp [board]) (by rw [pc];decide) (by decide) rfl rfl
  have xp : x.pc = a.pc+1 := one.pc
  obtain ⟨y,wait⟩ := one.next.linear 3 (by rw [xp,pc];decide)
  have yp : y.pc = x.pc+3 := wait.pc
  obtain ⟨v,hold,stop,vp,vt,vb,_,_,_,fv,_,link⟩ :=
    Straight.suspend y 128 (.inr rfl) wait.next.toQuiet wait.next.clean wait.next.clear (by rw [wait.next.enabled]; rfl) (by rw [yp,xp,pc];decide)
  refine ⟨v,runBody_fetch prior _ _ _ (by rw [p.ready.pc];exact placed)
    (by simp +ground [prior,Straight.startup,linearWait,Instr.pcIndependent,Instr.nop])
    (by rw [p.ready.pc];decide) ?_,stop,by omega,?_,?_,link wait.next.link,?_,?_⟩
  · unfold prior
    rw [List.append_assoc Straight.startup]
    simp only [runBody,List.foldlM_append]
    unfold runBody at run hold
    have op := (one.thenDo wait.body).run
    unfold runBody at op
    rw [run]
    change ((List.foldlM _ a _ >>= _) >>= _) = _
    rw [List.foldlM_append] at op
    rw [op]
    exact hold
  · rw [vt,wait.time,one.clock,t]
  · rw [vb,wait.board,out]
    simp only [Master.write,b,t]
    rw [p.data]
    simp [high,masked,board]
    exact congrArg (fun x => x ||| 1) p.off
  · rw [fv.stack,wait.held.stack,one.held.stack,fa.stack,p.stack]
  · have changeFrame : Straight.Frame a y := by
      have h := one.thenDo wait.body
      exact ⟨h.held.stack,h.link,h.held.read,fun _ _ => by rw [h.held.values,h.held.ready];simp⟩
    exact (fa.trans changeFrame).trans fv


variable {r : Rig}
def abi (i : BoardId r) (kind : r.boards[i].kind = .master) : Source.MasterPulse r :=
  ⟨`pulse,i,kind,0,10,100,124⟩

structure Linked (i : BoardId r) (kind : r.boards[i].kind = .master) (im : Array Word) : Prop where
  delay : r.boards[i].issueDelay 0 = 0
  priorCode : EncodedAt im 0 prior
  restore : im[8]? = some (encode runningRsm)
  second : EncodedAt im 9 after
  callSite : im[15]? = some (encode (.clo ptrAddr 18 .pause))
  provider : (abi i kind).Installed im 18
  stop : EncodedAt im 16 Straight.shutdown

def down (p : Setup) (a : Arrival) : MasterState :=
  {tag (high p) a.atTick with
    ttl := p.low
    trace := ⟨a.next,ttlAddr,1,p.low,none⟩ :: (high p).trace}

variable {i : BoardId r} {kind : r.boards[i].kind = .master} {a : Arrival}

private theorem before_call (h : Linked i kind im)
    (q : Call.Ready s) (pc : s.pc = 9) (clock : s.wallClock = a.next)
    (data : s.ext.board = tag (high p) a.atTick) (stack : s.stk = 0) (early : p.start.wallClock+9 ≤ a.atTick) :
    ∃ v, runImage im 6 s = some v ∧ v.pc = 15 ∧
      v.wallClock = a.next+6 ∧ v.ext.board = down p a ∧
      (abi i kind).acceptsEntry v 0 ∧ Straight.Frame s v := by
  have later : p.start.wallClock+2 < a.next := by
    unfold Arrival.next
    omega
  obtain ⟨x,edge,out⟩ := Call.Body.edge q (mask := 1) (value := 0) (a := .xp 1 0) (b := .imm 0)
    (by rw [data];unfold tag; split <;>
      exact (by decide : (#v[8,0,0,0] : Vector Word 4).getD 0 0 &&& 1 = 0))
    (by rw [data,clock];unfold tag;split <;> simp [high,later]) (by rw [pc];decide) (by decide) rfl rfl
  obtain ⟨v,wait⟩ := edge.next.linear 5 (by rw [edge.pc,pc];decide)
  have prog := edge.thenDo wait.body
  have loc : v.pc = 15 := by rw [prog.pc,pc];rfl
  have time : v.wallClock = a.next+6 := by rw [prog.clock,clock]
  have b : v.ext.board = down p a := by
    rw [wait.board,out]
    simp only [Master.write,data,clock,down]
    unfold tag
    split <;> simp [high,masked,BitVec.and_or_distrib_right] <;> exact p.off
  refine ⟨v,runBody_fetch after _ _ _ (pc.symm ▸ h.second)
    (by simp +ground [after,linearWait,Instr.pcIndependent,Instr.nop])
    (by rw [pc];decide) prog.run,loc,time,b,?_,
    ⟨prog.held.stack,prog.link,prog.held.read,fun _ _ => by rw [prog.held.values,prog.held.ready];simp⟩⟩
  have link := prog.next.link
  have low : v.gloStaged = none := by
    obtain ⟨y,d⟩ := edge.next.linear 4 (by rw [edge.pc,pc];decide)
    have z : runBody x (linearWait 4 ++ [.nop .next]) = some v := wait.run
    have w := d.run
    unfold runBody at w z
    rw [List.foldlM_append,w] at z
    change (stepInstr y (.nop .next) >>= some) = some v at z
    rw [nop_next_step _ d.next.toIssueReady d.next.idle] at z
    exact (show v = afterNop y from (Option.some.inj z).symm) ▸ (by rfl : (afterNop y).gloStaged = none)
  simp only [Source.MasterPulse.acceptsEntry,Bool.and_eq_true,Option.isNone_iff_eq_none,
    Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq]
  rw [prog.held.stack,stack,loc]
  refine ⟨?_,link⟩
  refine ⟨?_,by rw [b,time];simp [down]⟩
  refine ⟨?_,?_⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨prog.next.free,prog.next.aligned⟩,prog.next.clock.symm⟩,prog.next.idle⟩,
      by decide⟩,by decide⟩,prog.next.enabled⟩,prog.next.clear⟩,prog.next.clean⟩,low⟩
  · rw [b]
    unfold down tag
    split <;> exact (by decide : (#v[8,0,0,0] : Vector Word 4).getD 0 0 &&& 1 = 0)

def complete (p : Setup) (a : Arrival) : MasterState :=
  {down p a with trace :=
    ⟨a.next+116,ttlAddr,1,p.low,none⟩ :: ⟨a.next+16,ttlAddr,1,p.low ||| 1,none⟩ :: (down p a).trace}

structure Exit (p : Setup) (a : Arrival) (u : Master.State) : Prop where
  stopped : Straight.Stopped u
  pc : u.pc = 18
  time : u.wallClock = a.next + 132
  board : u.ext.board = complete p a
  stack : u.stk = 0
  read : u.stkReadReadyAt = p.start.stkReadReadyAt
  data : ∀ j : Fin 4096, fixedGprLimit ≤ j.val →
    u.tcsMem[j] = p.start.tcsMem[j] ∧ u.tcsReady[j] = p.start.tcsReady[j]

theorem Linked.progress (h : Linked i kind im) (w : Held p s)
    (wake : First (high p) (p.start.wallClock+9) (some a)) :
    ∃ v u n, triggerGpioWakeup s a.atTick 0 a.release = some v ∧
      v.wallClock = a.atTick+a.release ∧ runImage im n v = some u ∧ Exit p a u := by
  obtain ⟨v,z,restart,vp,vt,exec,q,zp,zt,zb,_,_,_,_,f⟩ :=
    gpio_progress w.stopped a (by rw [w.board,w.time];exact wake) (by rw [w.pc];decide) w.link
  have first := fetchOne v z runningRsm (im := im) (by rw [vp,w.pc];exact h.restore)
    (by rw [vp,w.pc];decide) exec
  obtain ⟨c,pre,cp,ct,cb,ok,g⟩ := before_call h q (by rw [zp,w.pc]) zt
    (by rw [zb,w.board]) (by rw [f.stack,w.stack]) wake.1
  obtain ⟨x,rtn,xboard⟩ := h.provider.run c 0 ok (by rw [cp];exact h.callSite)
  have xp : x.pc = 16 := by rw [rtn.resume,cp]
  obtain ⟨u,stop,done,place,t,b,_,_,_,k⟩ :=
    Straight.stop x rtn.next.toQuiet rtn.next.clean rtn.next.clear (by rw [rtn.next.enabled]; rfl) (by rw [xp];decide)
  have last := runBody_fetch Straight.shutdown im x u (by rw [xp];exact h.stop)
    (by simp +ground [Straight.shutdown,Instr.pcIndependent,Instr.nop]) (by rw [xp];decide) stop
  obtain ⟨n,run⟩ := rtn.fetched
  have fr := (w.frame.trans f).trans g
  refine ⟨v,u,1+(6+(n+2)),restart,vt,?_,done,by rw [place,xp],?_,?_,?_,?_,?_⟩
  · rw [runImage_add,first,Option.bind_some,runImage_add,pre,Option.bind_some,runImage_add,run]
    exact last
  · rw [t,rtn.clock,ct];rfl
  · rw [b,xboard];simp only [Source.MasterPulse.resultBoard,Source.MasterPulse.expected,ct,cb]
    have cal : (abi i kind).first = 10 := by
      change ((10 : Int) - (r.boards[i].issueDelay 0 : Int)).toNat = 10
      rw [h.delay];rfl
    rw [cal,show (abi i kind).mask = 1 by rfl,show (down p a).ttl = p.low by rfl,p.off]
    rfl
  · rw [k.stack,rtn.frame.stack,fr.stack,p.stack]
  · rw [k.switched,rtn.frame.read,fr.switched]
  · intro j hj
    rw [(k.data j hj).1,(k.data j hj).2,rtn.frame.values,rtn.frame.ready]
    exact fr.data j hj

end Tests.GpioCall
