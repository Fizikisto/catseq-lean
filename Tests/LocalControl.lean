import RTMQ.Checker.FlexTimer
import Conversion.CatSeqToRTMQ.Observation.Dac
import Pipeline.RTMQ
import Tests.Flex
import CatSeq.DSL.RTDef
import CatSeq.DSL.Buffer

#check_failure fun {r : RTMQ.IR.Rig} (f : RTMQ.IR.SyncFabric r) =>
  RTMQ.Lowering.RTProgramCompiler.linkMembers (d := CatSeq.pointDomain) f (fun _ => [])

namespace Tests.LocalControl
open RTMQ.IR RTMQ.Spec CatSeq CatSeq.Source

abbrev rack : Rig := ⟨#[⟨.flex Flex.installed,0,fun _ => 0⟩,⟨.master,0,fun _ => 0⟩]⟩
def pin : TrigIn rack := {board := 0, source := .gpio 0}
def box : Mailbox.In rack Mailbox.Pair := ⟨⟨0,10⟩⟩
def out : DA8Out rack := ⟨0,0,rfl⟩
abbrev Machine := NodeState Flex.Ext
def demand : RTMQ.Dac20.Microvolts := ⟨0,by decide⟩
def input : Buffer rack .input 1 := ⟨0,1⟩
def dest : Mailbox.Out rack Mailbox.Pair := ⟨0,⟨⟨1,13⟩⟩⟩
def placement : Deployment rack := ⟨[(1,43)],[⟨input.object,.scp 12⟩]⟩
rtdef delayed : Callable rack [("x",.index)] [.index] := fun (x : .index) => do
  wait 1·us
  return x
def write : ProgramM rack Unit := DA8Out.commitAfter 2·us [(out,.lit (RTMQ.Dac20.code demand))]

def sample : ProgramM rack Unit := do
  let gen ← wordVar 0 "generation"
  let src ← wordVar 0 "src"
  let dst ← wordVar 0 "dst"
  src.store (← input.load 0)
  callInto delayed src dst
  wait 1·us
  dest.send ⟨.lit 9,← dst.read⟩
  awaitAny gen
    | pin.rising => write
    | box.arrived => wait (4·us)
    | conflict => haltRT

def domain : SyncFabric rack := .single 0
def program := CatSeq.compile domain sample placement
def start : Machine := {Tests.Flex.entry with
  ext.node.scratch := Tests.Flex.entry.ext.node.scratch.set! 24 27
  ext.node.board.gpio.extTtlIn := fun t => if t == 1000 then 1 else 0}

open RTMQ.Lowering RTMQ.Assembly.FlexSelect CatSeq.Observation

def image := (program.toOption.map (·.2.primary)).get (by decide +kernel)
def initial := Iter (Flex.fetch image) 92 start
def armed := initial.get (by decide +kernel)

theorem armed_at : Armed armed 575 := by
  have h : armed.holdAt = some 575 ∧ armed.resumeMisaligned = false ∧
      armed.pc < Flex.ichLimit ∧ armed.lastIchPc < Flex.ichLimit ∧
      armed.rsm = mask.zeroExtend 32 ∧ armed.ext.node.deadline = none ∧
      armed.ext.node.board.tags = #[] ∧ drained armed.ext.node.board := by decide +kernel
  obtain ⟨a,b,c,d,e,f,g,i⟩ := h
  exact ⟨a,b,c,d,e,f,g,drained_idle i⟩

theorem ready :
    armed.pc = 81 ∧ armed.wallClock = 574 ∧ armed.stk = 0 ∧
    armed.ext.node.sent = [(513,#v[27,9,13,43])] ∧ armed.ext.node.board.trace = #[] ∧
    armed.ext.node.scp.getD 1 0 = 0x8000000a := by decide +kernel

def edge := (Flex.gpioArrival armed 1000).bind (Iter (Flex.fetch image) 140)
def frame := Flex.receive armed 1000 10 1 0
def message := (Flex.receive armed 800 10 1 0).bind (Iter (Flex.fetch image) 28)
def conflict := (frame.bind (Flex.gpioArrival · 1000)).bind (Iter (Flex.fetch image) 38)
def reverse := (Flex.gpioArrival armed 1000).bind (Flex.receive · 1000 10 1 0)

structure Result where
  pc : Nat
  clock : Nat
  hold : Option Nat
  rsm : Word
  stk : Word
  sends : List (Nat × Frame)
  log : Array (Nat × Flex.Event)
  deriving DecidableEq

def result (s : Machine) : Result :=
  ⟨s.pc,s.wallClock,s.holdAt,s.rsm,s.stk,s.ext.node.sent,s.ext.node.board.trace⟩

theorem latched : edge.map result = some ⟨176,1531,some 1532,0,0,[(513,#v[27,9,13,43])],
    #[(1118,.launch 0 (RTMQ.Dac20.msbWord demand) RTMQ.DA8.frameBits),
      (1358,.complete 0 (RTMQ.Dac20.msbWord demand)),(1358,.idleRequest),
      (1500,.latch 0 (RTMQ.Dac20.code demand))]⟩ := by decide +kernel

theorem no_latch :
    message.map result = some ⟨176,1812,some 1813,0,0,[(513,#v[27,9,13,43])],#[]⟩ ∧
    conflict.map result = some ⟨174,1065,some 1066,0,0,[(513,#v[27,9,13,43])],#[]⟩ ∧
    reverse.map (·.resumeMisaligned) = some true := by decide +kernel

theorem response :
    ∃ u, edge = some u ∧ u.holdAt = some 1532 ∧
      dacProjection (r := rack) 0 u.ext.node.board.trace.toList = dacWrites write 1000 ∧
      dacWrites write 1000 = some [⟨0,0,1500,0x80000⟩] ∧
      ∀ im, Flex.fetch im u = none := by
  obtain ⟨u,h,outcome⟩ := Option.map_eq_some_iff.mp latched
  have hold := congrArg Result.hold outcome
  have trace := congrArg Result.log outcome
  change u.holdAt = some 1532 at hold
  refine ⟨u,h,hold,?_,by decide +kernel,fun im => blocked im u (.inl (by simp [hold]))⟩
  change u.ext.node.board.trace = _ at trace
  rw [trace]
  decide +kernel

theorem bad_deployment :
    (CatSeq.compile domain sample {placement with routes := []}).isOk = false ∧
    (CatSeq.compile domain sample {placement with placements := []}).isOk = false ∧
    (CatSeq.compile domain sample {placement with placements := [⟨input.object,.scp 10⟩]}).isOk =
      false := by decide +kernel

theorem deployment :
    ∃ (a : DomainArtifact domain) (c : Entry.Compiled rack),
      CatSeq.compile domain sample placement = .ok ((),a) ∧ a.info = .control c ∧
      a.primary = image ∧ c.image.words = image ∧ c.routes = placement.routes ∧
      c.placements = placement.placements ∧
      Memory.checkLayout placement.placements c.mailboxes = .ok () ∧
      Iter (Flex.fetch c.image.words) 92 start = some armed ∧ Armed armed 575 := by
  have pos : (program.toOption.map (·.2.primary)) = some image := (Option.some_get _).symm
  have tag : program.toOption.map (fun x => match x.2.info with | .control _ => true | _ => false) =
      some true := by decide +kernel
  have evidence : ∃ (a : DomainArtifact domain) (c : Entry.Compiled rack), program = .ok ((),a) ∧
      a.info = .control c ∧ a.primary = image := by
    generalize program = v at pos tag ⊢
    cases v with
    | error => contradiction
    | ok x =>
      have eq : x.2.primary = image := Option.some.inj pos
      change some (match x.2.info with | .control _ => true | _ => false) = some true at tag
      cases h : x.2.info with
      | scheduled => simp [h] at tag
      | control c => exact ⟨x.2,c,rfl,h,eq⟩
  obtain ⟨a,c,hp,h,eq⟩ := evidence
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,im,r,p,_,checked⟩ := compile_control_result
    (program := sample) (d := placement) hp h
  refine ⟨a,c,hp,h,eq,im.trans eq,r,p,checked,?_,armed_at⟩
  rw [im,eq]; exact (Option.some_get _).symm

def entered := (Iter (Flex.fetch image) 24 start).get (by decide +kernel)

/-- The timed portion of the local call starts after its argument moves. -/
theorem service (width : Nat) :
    Iter (Flex.fetch image) 24 start = some entered ∧
    ∃ u, Iter (Flex.fetch image) 3 entered = some u ∧ u.pc = 186 ∧
      u.wallClock = entered.wallClock + (1·us : Duration).cycles.toNat ∧
      CallerFrame entered.stk.toNat width entered u ∧ kernelValues u = kernelValues entered := by
  have facts : entered.pc = 183 ∧ entered.holdAt = none ∧ entered.resumeMisaligned = false ∧
      entered.wallClock = entered.fetchAt ∧ entered.ext.node.deadline = none ∧
      entered.rsm = 4 ∧ entered.pendingResume = false ∧ image.size ≤ Flex.ichLimit ∧
      image[183]? = some (encode (.chi timAddr 0)) ∧
      image[184]? = some (encode (.clo timAddr 249 .next)) ∧
      image[185]? = some (encode timerHold) := by decide +kernel
  refine ⟨(Option.some_get (show (Iter (Flex.fetch image) 24 start).isSome from by decide +kernel)).symm,?_⟩
  generalize entered = v at facts ⊢
  generalize image = table at facts ⊢
  obtain ⟨pc,hold,align,clock,idle,enable,clear,size,w0,w1,w2⟩ := facts
  have code : EncodedAt table v.pc (timerWords 0 249) := by
    rw [pc]
    intro j bound
    change j < 3 at bound
    match j with
    | 0 => exact w0
    | 1 => exact w1
    | 2 => exact w2
    | n+3 => omega
  obtain ⟨u,exec,clean,stop,time,_⟩ := FlexTimer.wait_frame (s := v) size code
    (by rw [pc];decide) ⟨hold,align,clock,by rw [pc];decide⟩ idle enable clear (by decide)
  exact ⟨u,exec,by rw [stop,pc],time,clean.frame width⟩

theorem history {u : Machine} (h : Listening armed u) :
    (∀ im, Flex.fetch im u = none) ∧ u.ext.node.board.trace = #[] ∧
    ∀ t, u.wallClock ≤ t → 575 ≤ t → ∀ hi lo,
      ∃ v, Flex.receive u t 10 hi lo = some v ∧ v.holdAt = none ∧ v.wallClock = t ∧
        v.pc = 81 ∧ v.ext.node.board.trace = #[] ∧
        v.ext.node.scratch = (armed.ext.node.scratch.set! 20 hi).set! 21 lo := by
  obtain ⟨pc,_,_,_,hist,monitor⟩ := ready
  obtain ⟨q,_,_,_,_,tr,_⟩ := h.frame armed_at
  refine ⟨fun im => blocked im u (.inl (by simp [q.held])),tr.trans hist,?_⟩
  intro t clock later hi lo
  obtain ⟨v,run,x,y,z,w,mem,_⟩ := h.message armed_at clock later ⟨10,by decide⟩
    (by decide) (by rw [monitor];decide) hi lo
  exact ⟨v,run,x,y,z.trans pc,w.trans hist,mem⟩

/-- The two serializations at the same tick have different machine
contracts. Only message-first reaches the source conflict arm. -/
theorem simultaneous :
    selectResult true 0 (some 1) = some .conflict ∧
    (∃ u, conflict = some u ∧ u.pc = 174 ∧ u.ext.node.board.trace = #[] ∧
      Flex.fetch image u = none) ∧
    (∃ u, reverse = some u ∧ u.resumeMisaligned ∧ Flex.fetch image u = none) := by
  obtain ⟨_,failed,misaligned⟩ := no_latch
  obtain ⟨u,hu,outcome⟩ := Option.map_eq_some_iff.mp failed
  obtain ⟨v,hv,fault⟩ := Option.map_eq_some_iff.mp misaligned
  have hold : u.holdAt = some 1066 := congrArg Result.hold outcome
  exact ⟨rfl,⟨u,hu,congrArg Result.pc outcome,congrArg Result.log outcome,
    blocked _ _ (.inl (by simp [hold]))⟩,⟨v,hv,fault,blocked _ _ (.inr fault)⟩⟩

theorem pin_wakes {u : Machine} (h : Listening armed u) (before : u.wallClock ≤ 1000)
    (delay : Nat) :
    selectResult true 0 none = some .edge ∧
    ∃ v, Flex.gpioArrival u 1000 delay = some v ∧ v.holdAt = none ∧
      v.wallClock = 1000 + delay ∧ v.pc = 81 ∧ v.ext.node.board.trace = #[] ∧
      v.ext.node.board.tags = #[(u.ext.node.board.stampOffset + 1000,1)] := by
  obtain ⟨pc,_,_,_,hist,_⟩ := ready
  have sample : sampled armed.ext.node.board 1000 = 1 := by decide +kernel
  obtain ⟨v,run,x,y,_,z,w,mem,_⟩ := h.edge armed_at before (by decide) (by rw [sample];decide) delay
  rw [sample] at mem
  exact ⟨rfl,v,run,x,y,z.trans pc,w.trans hist,mem⟩

theorem mail_wins :
    selectResult false 0 (some 1) = some .message ∧
    ∃ u, message = some u ∧ u.wallClock = 1812 ∧
      dacProjection (r := rack) 0 u.ext.node.board.trace.toList =
        dacWrites (wait (4·us)) 800 ∧
      u.holdAt = some 1813 ∧ Flex.fetch image u = none := by
  obtain ⟨u,hu,outcome⟩ := Option.map_eq_some_iff.mp no_latch.1
  have hold : u.holdAt = some 1813 := congrArg Result.hold outcome
  have tr : u.ext.node.board.trace = #[] := congrArg Result.log outcome
  refine ⟨rfl,u,hu,congrArg Result.clock outcome,?_,hold,blocked _ _ (.inl (by simp [hold]))⟩
  rw [tr]; decide +kernel

theorem after_polls {u : Machine} (h : Listening armed u) (before : u.wallClock ≤ 1000) :
    ∃ v, (Flex.gpioArrival u 1000).bind (Iter (Flex.fetch image) 140) = some v ∧
      v.holdAt = some 1532 ∧
      dacProjection (r := rack) 0 v.ext.node.board.trace.toList = dacWrites write 1000 ∧
      dacWrites write 1000 = some [⟨0,0,1500,0x80000⟩] ∧
      ∀ im, Flex.fetch im v = none := by
  have stable : armed.ext.node.board.ena = 0 ∧
      armed.ext.node.board.lastCycle = armed.wallClock ∧ armed.fetchAt = armed.wallClock := by
    decide +kernel
  rw [h.same_edge armed_at stable.1 stable.2.1 stable.2.2 before 0]
  exact response

theorem wrong_generation :
    selectResult false 0 (some 2) = some .conflict ∧
    ((Flex.receive armed 800 10 2 0).bind (Iter (Flex.fetch image) 29)).map result =
      some ⟨174,865,some 866,0,0,[(513,#v[27,9,13,43])],#[]⟩ := by decide +kernel

theorem no_control_as_silence :
    dacWrites (ifRT (.nonzero (⟨0,"gen"⟩ : Cell rack)) write write) 1000 = none := by
  decide +kernel

end Tests.LocalControl
