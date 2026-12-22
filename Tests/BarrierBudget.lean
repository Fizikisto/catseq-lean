import Tests.MachineFixture
import RTMQ.Conversion.ProgramToMachine.Broadcast
import Pipeline.RTMQ

namespace Tests.BarrierBudget
open CatSeq RTMQ.IR RTMQ.Spec RTMQ.Lowering RTProgramCompiler Barrier
abbrev rig : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.rsp,0,fun _ => 0⟩]⟩
def route (lag transit : Nat) : BarrierRoute := ⟨.rtlink,{},lag,0,transit,0⟩
def plan (path : BarrierRoute) : BroadcastPlan rig := ⟨0,rfl,fun _ _ => path,65535,7,16⟩
def fabric := plan (route 25 21)
def first := Tests.MachineFixture.link fabric (CompileM.resyncBarrier .initial .wake)
def obj := (first.toOption.map Prod.snd).get (by decide +kernel)
def images := obj.imagesAt 0

def accepts (lag transit : Nat) (p : BarrierPhase) :=
  (fragment (plan (route lag transit)) 1 p .wake).isOk

theorem boundaries :
    accepts 34 30 .initial ∧ ¬ accepts 34 30 .steady ∧ ¬ accepts 35 31 .initial ∧
    accepts 25 21 .steady ∧ ¬ accepts 26 22 .steady ∧ ¬ accepts 25 20 .steady := by decide +kernel

def whole (lag transit : Nat) :=
  (Tests.MachineFixture.link (plan (route lag transit)) (CompileM.resyncBarrier .initial .wake)).isOk

/-- The mandatory terminal barrier is steady even after an initial resync. -/
theorem whole_boundaries :
    whole 25 21 ∧ ¬whole 34 30 ∧ ¬whole 26 22 ∧ ¬whole 25 20 := by decide +kernel

theorem admitted (phase : BarrierPhase) : Admission (route 25 21) phase .wake := by
  have layout : checkLayout fabric obj.env (.resyncBarrier .initial .wake) = .ok obj.plans := by
    have f : obj.fab = fabric := by rfl'
    have k : obj.rtProgram = .resyncBarrier .initial .wake := by rfl'
    rw [← f,← k]
    exact obj.ok
  have proof := resync_budgets (fab := fabric) (i := 1) (route := route 25 21) layout (by decide) rfl rfl
  cases phase
  · exact proof.1
  · exact proof.2

abbrev M := NodeState MasterExt
abbrev R := NodeState RspExt

def states (m : M) (r : R) : BoardStates rig
  | ⟨0,_⟩ => m
  | ⟨1,_⟩ => r

private theorem each {P : BoardId rig → Prop} (a : P 0) (b : P 1) : ∀ i, P i := by
  intro i
  have h : i.val < 2 := i.isLt
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with h|h
  · exact (show i = 0 from Fin.ext h).symm ▸ a
  · exact (show i = 1 from Fin.ext h).symm ▸ b

def Pair (m : M) (r : R) (m' : M) (r' : R) :=
  MachineRTProgramRun fabric images (states m r) (states m' r')

variable {m m' : M} {r r' : R}

theorem pairLocal {a b : Nat} (tx : runImage (images 0) a m = some m')
    (rx : runImage (images 1) b r = some r') : Pair m r m' r' :=
  ⟨.localRun (fun i => if i.val = 0 then a else b) (each tx rx)⟩

structure Effect {B : Type} [BoardIO B] (s u : Straight.State B) (delta : Nat) : Prop where
  ready : Straight.Ready u
  pc : u.pc = s.pc+delta
  board : u.ext.board = s.ext.board
  keep : Straight.Frame s u

structure Packet (a b : Nat) : Prop where
  send : EncodedAt (images 0) a (sendRt 65535 7 .wake)
  fill : EncodedAt (images 0) (a+11) (Gap.emit .minWords 21)
  park : EncodedAt (images 1) b (Barrier.park 7)
  wake : EncodedAt (images 1) (b+5) (postWake 7 .wake)


theorem Packet.run {a b : Nat} (pkt : Packet a b) (phase : BarrierPhase)
    (lead : Straight.Ready m) (follower : Straight.Ready r)
    (skew : r.wallClock ≤ m.wallClock+25) (tx : m.pc = a) (rx : r.pc = b)
    (txSpace : a+14 < ichCapacity) (rxSpace : b+6 < ichCapacity) :
    ∃ y u, Pair m r y u ∧ Effect m y 14 ∧ Effect r u 6 ∧
      y.wallClock = m.wallClock+32 ∧ u.wallClock = y.wallClock ∧
      y.ext.sent = (m.wallClock+10,message 65535 7)::m.ext.sent ∧ u.ext.sent = r.ext.sent := by
  obtain ⟨x,p,v,u,send,q,xp,xt,xb,frame,sent,pre,_,_,_,delivered,post,
    ok,pc,time,out,f,quiet⟩ :=
    (admitted phase).fetched rfl 7 65535 (by decide) m.wallClock m r skew (Nat.le_refl _)
      lead follower (by omega) (by omega) rfl (images 0) (images 1)
      (by rw [tx];exact pkt.send) (by rw [rx];exact pkt.park) (by rw [rx];exact pkt.wake)
  obtain ⟨y,run,ready,yp,yt,yb,log,_,_,_,fr⟩ := Straight.wait .minWords x q 21 (by decide)
    (by change x.pc+3 < _;omega)
  have gap := runBody_fetch (Gap.emit .minWords 21) (images 0) x y (by rw [xp,tx];exact pkt.fill)
    (by simp +ground [Gap.emit,Gap.useTimer,linearWait,Instr.pcIndependent,Instr.nop])
    (by change x.pc+3 ≤ _;omega) run
  obtain ⟨initial⟩ := pairLocal send pre
  obtain ⟨final⟩ := pairLocal gap post
  have mid : MachinePath fabric images (states x p) (states x v) :=
    .broadcast (each (.sender rfl) (.frame (by decide) _ (by change _ ∈ x.ext.sent;rw [sent];simp) delivered))
  refine ⟨y,u,⟨initial.trans (mid.trans final)⟩,⟨ready,by rw [yp,xp];rfl,yb.trans xb,frame.trans fr⟩,
    ⟨ok,pc,out,f⟩,by rw [yt,xt],?_,log.trans sent,quiet⟩
  rw [time,yt,xt];rfl


private theorem slice {im : Array Word} {pc : Nat} {ws : List Instr}
    (code : (List.range ws.length).map (fun j => im[pc+j]?) =
      ws.map (fun x => some (encode x))) : EncodedAt im pc ws := by
  intro j h
  have eq := congrArg (fun xs => xs[j]?) code
  simpa [h] using eq

private theorem initial : Packet 2 2 :=
  ⟨slice (by decide +kernel),slice (by decide +kernel),slice (by decide +kernel),slice (by decide +kernel)⟩

private theorem terminal : Packet 16 8 :=
  ⟨slice (by decide +kernel),slice (by decide +kernel),slice (by decide +kernel),slice (by decide +kernel)⟩

private theorem launch {B : Type} [BoardIO B] {s : Straight.State B} (h : Straight.Launch s)
    (im : Array Word) (word : EncodedAt im 0 Straight.startup) :
    ∃ u, runImage im 2 s = some u ∧ Effect s u 2 ∧ u.wallClock = s.wallClock+2 ∧ u.ext.sent = s.ext.sent := by
  obtain ⟨u,ex,q,pc,time,out,log,f⟩ := Straight.start s h
  exact ⟨u,runBody_fetch Straight.startup im s u (by rw [h.pc];exact word)
    (by simp +ground [Straight.startup,Instr.pcIndependent]) (by rw [h.pc];decide) ex,
    ⟨q,by rw [h.pc];exact pc,out,f⟩,time,log⟩

structure Ended {B : Type} [BoardIO B] (s u : Straight.State B) : Prop where
  stop : Straight.Stopped u
  data : u.ext.board = s.ext.board
  keep : Straight.Frame s u

private theorem shutdown {B : Type} [BoardIO B] {s : Straight.State B} (h : Straight.Ready s)
    (im : Array Word) {pc : Nat} (room : pc+2 < ichCapacity)
    (p : s.pc = pc) (word : EncodedAt im pc Straight.shutdown) :
    ∃ u, runImage im 2 s = some u ∧ Ended s u ∧ u.wallClock = s.wallClock+2 ∧ u.ext.sent = s.ext.sent := by
  obtain ⟨u,ex,q,_,time,out,log,_,_,f⟩ := Straight.stop s h.toQuiet h.clean h.clear (by rw [h.enabled]; rfl) (by omega)
  exact ⟨u,runBody_fetch Straight.shutdown im s u (by rw [p];exact word)
    (by simp +ground [Straight.shutdown,Instr.pcIndependent,Instr.nop]) (by change s.pc+2 ≤ _;omega) ex,
    ⟨q,out,f⟩,time,log⟩


theorem aligned (lead : Straight.Launch m) (worker : Straight.Launch r)
    (skew : r.wallClock ≤ m.wallClock+25) :
    first = .ok ((),obj) ∧ ∃ y u, Pair m r y u ∧ Ended m y ∧ Ended r u ∧
      y.wallClock = m.wallClock+68 ∧ u.wallClock = y.wallClock ∧
      y.ext.sent = (m.wallClock+44,message 65535 7)::(m.wallClock+12,message 65535 7)::m.ext.sent ∧
      u.ext.sent = r.ext.sent := by
  constructor
  · have ok : first.toOption.map Prod.snd = some obj := (Option.some_get _).symm
    cases eq : first with
    | error => rw [eq] at ok;contradiction
    | ok x =>
      rw [eq] at ok
      exact congrArg (fun x => Except.ok ((),x)) (show x.2 = obj from Option.some.inj ok)
  obtain ⟨x,a,xq,xt,xlog⟩ := launch lead (images 0) (slice (by decide +kernel))
  obtain ⟨v,b,vq,vt,vlog⟩ := launch worker (images 1) (slice (by decide +kernel))
  obtain ⟨init⟩ := pairLocal a b
  obtain ⟨d,e,⟨start⟩,dq,eqn,dt,et,ds,es⟩ := initial.run .initial xq.ready vq.ready
    (by omega) (by rw [xq.pc,lead.pc]) (by rw [vq.pc,worker.pc]) (by decide) (by decide)
  obtain ⟨f,g,⟨last⟩,fq,gq,ft,gt,fs,gs⟩ := terminal.run .steady dq.ready eqn.ready
    (by omega) (by rw [dq.pc,xq.pc,lead.pc]) (by rw [eqn.pc,vq.pc,worker.pc]) (by decide) (by decide)
  obtain ⟨y,c,ye,yt,ys⟩ := shutdown fq.ready (images 0) (pc := 30) (by decide)
    (by rw [fq.pc,dq.pc,xq.pc,lead.pc]) (slice (by decide +kernel))
  obtain ⟨u,h,ue,ut,us⟩ := shutdown gq.ready (images 1) (pc := 14) (by decide)
    (by rw [gq.pc,eqn.pc,vq.pc,worker.pc]) (slice (by decide +kernel))
  obtain ⟨halt⟩ := pairLocal c h
  exact ⟨y,u,⟨init.trans (start.trans (last.trans halt))⟩,
    ⟨ye.stop,by rw [ye.data,fq.board,dq.board,xq.board],xq.keep.trans (dq.keep.trans (fq.keep.trans ye.keep))⟩,
    ⟨ue.stop,by rw [ue.data,gq.board,eqn.board,vq.board],vq.keep.trans (eqn.keep.trans (gq.keep.trans ue.keep))⟩,
    by omega,by omega,by rw [ys,fs,ds,xlog,dt,xt],by rw [us,gs,es,vlog]⟩


/-- The latest admitted follower reaches HOLD exactly when the first frame arrives.
The second release starts aligned and uses the steady budget. -/
theorem latest (t : Nat) :
    let m : M := {ext.board := {}, wallClock := t, fetchAt := t}
    let r : R := {ext.board := {}, wallClock := t+25, fetchAt := t+25}
    ∃ y u, Pair m r y u ∧ Ended m y ∧ Ended r u ∧
      y.wallClock = t+68 ∧ u.wallClock = t+68 := by
  intro m r
  obtain ⟨_,y,u,path,tx,rx,a,b,_⟩ := aligned (m := m) (r := r)
    ⟨⟨⟨rfl,rfl,rfl,by change 0 < ichCapacity;decide⟩,rfl⟩,rfl,rfl,by change (0#32).extractLsb' 20 12 = 0;decide,rfl⟩
    ⟨⟨⟨rfl,rfl,rfl,by change 0 < ichCapacity;decide⟩,rfl⟩,rfl,rfl,by change (0#32).extractLsb' 20 12 = 0;decide,rfl⟩ (Nat.le_refl _)
  exact ⟨_,_,path,tx,rx,a,b.trans a⟩
