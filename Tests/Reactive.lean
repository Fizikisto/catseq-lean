import Pipeline.RTMQ
import Tests.GpioCall
namespace Tests.Reactive
open CatSeq RTMQ.IR RTMQ.Spec RTMQ.Lowering RTProgramCompiler
abbrev r : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
def fab : BroadcastPlan r := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
def gate : TtlOut r := .master 0 rfl 0
def input : TrigIn r := {board := 0, source := .gpio 3}
rtdef pulse := do gate.pulse (400·ns)
def program : ProgramM r Unit := do
  par
  | gate.high
  | wait (16·ns)
  (Source.EventSource.trigger input).await
  gate.low
  wait (64·ns)
  call pulse ()

def domain := CatSeq.compile (.single (0 : BoardId r)) program
def indexed := compileWithResult fab program


private theorem image_slice {im : Array Word} {pc : Nat} {ws : List Instr}
    (code : (List.range ws.length).map (fun j => im[pc+j]?) =
      ws.map (fun x => some (encode x))) : EncodedAt im pc ws := by
  intro j h
  have eq := congrArg (fun xs => xs[j]?) code
  simpa [h] using eq


open Tests.GpioCall CatSeq.Observation
private def image := (domain.toOption.map (fun x => x.2.primary)).get (by decide +kernel)
private def localCode : Option (IsoBody .master) := do
  let (contract,s) ← pulse.install.run {} |>.toOption
  let [member] := contract.family.members | none
  let (fn,_) ← (CompileM.registeredCode (rig := r) 0 member.handle.id).run s |>.toOption
  fn.isoBody?
private def body := localCode.get (by decide +kernel)
private theorem linked : Linked (r := r) 0 rfl image := by
  refine ⟨rfl,image_slice (by decide +kernel),by decide +kernel,image_slice (by decide +kernel),
    by decide +kernel,?_,image_slice (by decide +kernel)⟩
  apply (abi (r := r) 0 rfl).local_refines body (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact image_slice (by decide +kernel)

def spec : Inputs r (UserOp r) where
  invoke
    | .invoke (.wired req) _ => do
      let body ← req.callee.body.toOption
      execute Template.Schema.empty.lowerBinding {} 0 [] 0 0 body.region
    | _ => none

def source (z : Setup) := observe program Template.Schema.empty.lowerBinding spec (masterLevels 0 z.low)

open ProgramCFG

def events (b : MasterState) : List ImageReplay.Event :=
  b.trace.reverse.map fun e => ⟨e.cycle,.ttl e.value⟩

def post : Region r :=
  ⟨464·ns,[⟨0,gate,false⟩,⟨64·ns,gate,true⟩,⟨464·ns,gate,false⟩]⟩

private theorem low (z : Setup) : (z.low ||| 1#32) &&& ~~~1 = z.low := by
    rw [BitVec.and_or_distrib_right,show 1#32 &&& ~~~1 = 0#32 by decide,BitVec.or_zero]
    exact z.off

private theorem mask : (((1:Nat) <<< (0 : Fin 32).val) : Word) = (1:Word) := rfl

private theorem zero (l h : Word) (clear : h &&& ~~~1 = l) (t : Nat) :
    Latch.apply {level := h} ⟨t,0,false⟩ = some ⟨l,1,[⟨t,.ttl l⟩]⟩ := by
  simp only [Latch.apply,guard,Bool.false_eq_true,ite_false]
  rw [mask,clear];simp

private theorem rise (l h : Word) (set : l ||| 1#32 = h) (t u : Nat) (tu : t < u) :
    Latch.apply ⟨l,1,[⟨t,.ttl l⟩]⟩ ⟨u,0,true⟩ = some ⟨h,1,[⟨u,.ttl h⟩,⟨t,.ttl l⟩]⟩ := by
  simp [Latch.apply,guard,Nat.le_of_lt tu,Nat.ne_of_lt tu];exact set

private theorem fall (l h : Word) (clear : h &&& ~~~1 = l) (t u v : Nat) (uv : u < v) :
    Latch.apply ⟨h,1,[⟨u,.ttl h⟩,⟨t,.ttl l⟩]⟩ ⟨v,0,false⟩ =
    some ⟨l,1,[⟨v,.ttl l⟩,⟨u,.ttl h⟩,⟨t,.ttl l⟩]⟩ := by
  simp only [Latch.apply,guard,Bool.false_eq_true,ite_false,Nat.le_of_lt uv,
    beq_iff_eq,Nat.ne_of_lt uv]
  rw [mask,clear];simp

theorem latch (l h : Word) (clear : h &&& ~~~1 = l) (set : l ||| 1#32 = h)
    (t u v : Nat) (tu : t < u) (uv : u < v) :
    latchTrace h [⟨t,0,false⟩,⟨u,0,true⟩,⟨v,0,false⟩] =
    some [⟨t,.ttl l⟩,⟨u,.ttl h⟩,⟨v,.ttl l⟩] := by
  simp only [latchTrace,List.foldlM_cons,zero l h clear t,Option.bind_eq_bind,Option.bind_some,
    rise l h set t u tu,fall l h clear t u v uv,List.foldlM_nil,Option.pure_def]
  rfl

def tailExposure (z : Setup) (t : Nat) : Exposure :=
  ⟨⟨t,t+117,t+117⟩,[⟨t,.ttl z.low⟩,⟨t+16,.ttl (z.low ||| 1#32)⟩,⟨t+116,.ttl z.low⟩]⟩

theorem post_project (z : Setup) (a : Arrival) :
    projectMaster (r := r) 0 (.resume a.atTick (a.release+1)) (z.low ||| 1#32) post =
      some (tailExposure z a.next) := by
  have clk : clock (.resume a.atTick (a.release+1)) ⟨116⟩ [⟨116,2,117⟩,⟨16,1,17⟩,⟨0,0,1⟩] =
      ⟨a.next,a.next+117,a.next+117⟩ := by
    simp [clock,Start.ready,Arrival.next];omega
  unfold projectMaster
  simp +ground [Region.ordered,Region.ordered.insert,MasterScan.add,post,gate,pinOffset,BoardDescriptor.issueOffset,
    BoardDescriptor.issueDelay,TtlPin.index,guard]
  rw [clk]
  have m : ((a.next : Int)+16).toNat = a.next + 16 := by omega
  have n : ((a.next : Int)+116).toNat = a.next + 116 := by omega
  simp only [m,n]
  exact congrArg (fun xs => xs.bind fun ys => some (Exposure.mk ⟨a.next,a.next+117,a.next+117⟩ ys))
    (latch _ _ (low z) rfl a.next (a.next+16) (a.next+116) (by omega) (by omega))


def plan (z : Setup) (a : Arrival) := do
  let (_,es@(.sync x _ _)) ← source z | none
  let before ← projectMaster (r := r) 0 (.shot z.start.wallClock) z.low x.region
  -- RSM write, HOLD issue, then the first legal arrival.
  guard (before.timing.finish + 3 ≤ a.atTick)
  timeline (r := r) 0 (.shot z.start.wallClock) z.low [⟨.trigger input,a.atTick,a.release+1⟩] es

def segments (z : Setup) : Option (Epoch r × Epoch r) := do
  let (_, .sync x cut (.last y)) ← source z | none
  guard (cut == .trigger input)
  return (x,y)
private def xs (z : Setup) := (segments z).get (by rfl)
private theorem layout (z : Setup) : source z = some ((),.sync (xs z).1 (.trigger input) (.last (xs z).2)) := by rfl
private theorem prefix_time (z : Setup) : projectMaster (r := r) 0 (.shot z.start.wallClock) z.low (xs z).1.region =
    some ⟨⟨z.start.wallClock+2,z.start.wallClock+3,z.start.wallClock+6⟩,[⟨z.start.wallClock+2,.ttl (z.low ||| 1#32)⟩]⟩ := by
  have one : (xs z).1.region = ⟨16·ns,[⟨0,gate,true⟩]⟩ := by rfl
  rw [one]
  simp +ground [projectMaster,Region.ordered,Region.ordered.insert,MasterScan.add,gate,pinOffset,
    BoardDescriptor.issueOffset,BoardDescriptor.issueDelay,TtlPin.index,guard,clock,Start.ready,latchTrace,Latch.apply]
  <;> omega

theorem plan_ok (z : Setup) (a : Arrival) (early : z.start.wallClock+9 ≤ a.atTick) :
    plan z a = some [(0,⟨⟨z.start.wallClock+2,z.start.wallClock+3,z.start.wallClock+6⟩,[⟨z.start.wallClock+2,.ttl (z.low ||| 1#32)⟩]⟩),(1,tailExposure z a.next)] := by
  unfold plan
  rw [layout]
  have eq : (xs z).2.region = post := by rfl
  simp [timeline,prefix_time,guard,early,show z.start.wallClock+6 ≤ a.atTick by omega,eq,post_project,show (xs z).1.number = 0 from rfl,show (xs z).2.number = 1 from rfl]

def Supports (im : Array Word) : Prop :=
  ∀ z : Setup, ∃ s, runImage im 8 z.start = some s ∧ Held z s ∧
    (∃ x y, source z = some ((),.sync x (.trigger input) (.last y)) ∧
      projectMaster (r := r) 0 (.shot z.start.wallClock) z.low x.region = some ⟨⟨z.start.wallClock+2,z.start.wallClock+3,z.start.wallClock+6⟩,events s.ext.board⟩) ∧
    Silent s s ∧
    (∀ x, Silent s x → ∀ t release, x.wallClock ≤ t → z.start.wallClock+9 ≤ t →
      (∀ j, x.wallClock < j → j ≤ t → gpioEvents (high z) j = 0) →
      ∃ v, triggerGpioWakeup x t 0 release = some v ∧ Silent s v ∧ v.holdAt = some (z.start.wallClock+9) ∧
        v.ext.board = high z ∧ v.pc = 8 ∧ ∀ n, runImage im (n+1) v = none) ∧
    (∀ x, Silent s x → ∀ a, First (high z) (z.start.wallClock+9) (some a) →
      ∃ v u n before after, triggerGpioWakeup x a.atTick 0 a.release = some v ∧
        v.wallClock = a.atTick+a.release ∧ runImage im n v = some u ∧ Exit z a u ∧
        plan z a = some [(0,before),(1,after)] ∧ events s.ext.board = before.events ∧
        events u.ext.board = before.events ++ after.events ∧
        after.timing.origin = a.next ∧ u.wallClock = after.timing.finish + 15)

theorem realizes {im : Array Word} (h : Linked (r := r) 0 rfl im) : Supports im := by
  intro z
  obtain ⟨s,run,w⟩ := prefix_run h.priorCode z
  refine ⟨s,run,w,⟨_,_,layout z,?_⟩,Silent.start w.stopped,?_,?_⟩
  · rw [w.board];exact prefix_time z
  · intro x h t release later armed no
    obtain ⟨v,a,_,b⟩ := h.extend t release later (by rw [w.board];exact no) (by rw [w.time];exact armed)
    obtain ⟨p,d,c,f⟩ := b.blocked
    exact ⟨v,a,b,by rw [c,w.time],d.trans w.board,p.trans w.pc,f im⟩
  · intro x quiet a first
    have later : x.wallClock ≤ a.atTick := by
      by_cases late : x.wallClock ≤ a.atTick
      · exact late
      have no := quiet.quiet a.atTick (by rw [w.time];exact first.1) (by omega)
      rw [w.board] at no
      exact False.elim (first.2.1 no)
    rw [quiet.sameWake _ _ later]
    obtain ⟨v,u,n,wake,t,f,k⟩ := h.progress w first
    refine ⟨v,u,n,_,_,wake,t,f,k,plan_ok z a first.1,?_,?_,rfl,k.time⟩
    · rw [w.board];rfl
    · rw [k.board];rfl

theorem both :
    (∃ x : DomainArtifact (.single (0 : BoardId r)), domain = .ok ((),x) ∧
      (∃ env k, x.info = .scheduled env k) ∧ Supports x.primary) ∧
    (∃ y : PointArtifact r, indexed = .ok ((),y) ∧ Supports (y.imagesAt 0 0)) := by
  have pos : (domain.toOption.map fun x => x.2.primary) = some image := (Option.some_get _).symm
  have tag : domain.toOption.map (fun x => match x.2.info with | .scheduled .. => true | _ => false) =
      some true := by decide +kernel
  have same : (indexed.toOption.map fun y => y.2.imagesAt 0 0) = some image := by decide +kernel
  constructor
  · cases hd : domain with
    | error => rw [hd] at pos;contradiction
    | ok x =>
      rw [hd] at pos tag
      have eq : x.2.primary = image := Option.some.inj pos
      refine ⟨x.2,rfl,?_,by rw [eq];exact realizes linked⟩
      change some (match x.2.info with | .scheduled .. => true | _ => false) = some true at tag
      cases h : x.2.info <;> rw [h] at tag <;> simp at tag <;> exact ⟨_,_,rfl⟩
  · cases hm : indexed with
    | error => rw [hm] at same;contradiction
    | ok y =>
      rw [hm] at same
      refine ⟨y.2,rfl,?_⟩
      have eq : y.2.imagesAt 0 0 = image := Option.some.inj same
      rw [eq];exact realizes linked

theorem scheduled_sites :
    ∃ x : DomainArtifact (.single (0 : BoardId r)), domain = .ok ((),x) ∧
      ∃ env k, x.info = .scheduled env k ∧ ∀ i : (SyncFabric.single (0 : BoardId r)).Member,
        ∃ stop, ControlSites (Placed (x.plans i) 0) (env i.val).callerWidth k 0 1 stop := by
  obtain ⟨x,ok,⟨env,k,info⟩,_⟩ := both.1
  exact ⟨x,ok,env,k,info,compile_control_sites (program := program) (deployment := {}) ok info⟩

theorem pre_arm {z} {s : Master.State} (q : Held z s) (a : Arrival)
    (early : a.atTick < z.start.wallClock+9) :
    ∀ u, triggerGpioWakeup s a.atTick 0 a.release = some u →
      u.holdAt = s.holdAt ∧ u.pc = s.pc ∧
      (gpioEvents s.ext.board a.atTick ≠ 0 → u.pendingResume ∧ u.resumeMisaligned) :=
  before_arm q.stopped _ _ (by rw [q.time];exact early)

theorem level (z : Setup) (t : Nat) :
    gpioEvents (high z) t = 8 &&& z.pins t := by
  simp +ground [gpioEvents,Tests.GpioCall.high,Tests.GpioCall.board,Vector.getD]
  have enabled : 8#32 &&& (z.low ||| 1#32) = 8#32 := by
    rw [BitVec.and_or_distrib_left, show 8#32 &&& 1#32 = 0#32 by decide,BitVec.or_zero]
    exact z.enabled
  rw [enabled,← BitVec.and_assoc,show 8#32 &&& 4294967295#32 = 8#32 by decide]

theorem pin_isolated (pins : Nat → Word) (t : Nat) (no : 8 &&& pins t = 0) :
    gpioEvents (high (reset pins)) t = 0 := (level (reset pins) _).trans no

theorem quiet_wire : First (high (reset (fun _ => 0))) 9 none := fun _ _ => pin_isolated _ _ (by decide)

theorem delayed (t release : Nat) (later : 9 ≤ t) :
    First (high (reset (fun j => if j < t then 0 else 8))) 9 (some ⟨t,release⟩) := by
  refine ⟨later,?_,?_⟩
  · rw [level];change 8#32 &&& (if t < t then 0 else 8) ≠ 0;rw [ite_eq_right (Nat.lt_irrefl t)];decide
  · intro j _ before
    rw [level];change 8#32 &&& (if j < t then 0 else 8) = 0;rw [ite_eq_left before];decide

theorem early_rejected (z : Setup) (a : Arrival) (early : a.atTick < z.start.wallClock+9) : plan z a = none := by
  unfold plan
  rw [layout]
  simp [prefix_time,guard,Nat.not_le_of_lt early]
