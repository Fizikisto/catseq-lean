import RTMQ.Machine.LinkClock
import Pipeline.RTMQ.Onboard.Egress

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Preparation Straight CoreDefs
variable {s : Schema} {k : BoardKind} {p : Plan s} {b : Binding s} {args : List Reg}
variable {B : Type} [BoardIO B] {u : State B}

open ImageReplay CommitLog Host.Coherent
variable [Logged B] [Observer B]
variable {im : Image s} {sym : SymTab} {blocks : Array LinkBlock}

variable {r : Rig} {fab : SyncFabric r} {i : BoardId r} {send : List Instr}
variable {barrier calls lib : Array LinkBlock}

variable {v : State B} {xs : List Word} {back : Word} {words : Array Word}


variable {base j : Nat} {g : FetchGap s} {z : LinkBlock}

structure Armed (v : State B) (xs : List Word) (back : Word) : Prop extends Prepared v xs where
  past : Fresh v
  saved : Preparation.Cell v.toCoreState 30 back v.wallClock
  ones : v.tcsReady.getD 1 0 ≤ v.wallClock

omit [Observer B] in
theorem Armed.wake (h : Armed v xs back) {t} (after : v.wallClock+holdArmCycles ≤ t) :
    ∃ w, resumeAt v t = some w ∧ Running w xs back ∧ w.pc = v.pc ∧
      w.ext = v.ext ∧ w.wallClock = t := by
  let w := {v with holdAt := none,pendingResume := false,wallClock := t,fetchAt := t}
  have later : v.wallClock ≤ t := by omega
  have live : Live w.toCoreState xs :=
    h.slots.later (v := w) ⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩ later
  refine ⟨w,?_,⟨⟨⟨⟨rfl,h.aligned,rfl,h.valid⟩,h.idle⟩,h.enabled,rfl,h.clean⟩,
    h.past.after rfl later,live,⟨h.saved.1,Nat.le_trans h.saved.2 later⟩,
    Nat.le_trans h.ones later⟩,rfl,rfl,rfl⟩
  simp [resumeAt,h.parked,h.aligned,w,guard,later,show v.wallClock-1+holdArmCycles ≤ t by omega]

structure Dispatch (im : Image s) (u v : State B) (b : Binding s) : Prop where
  prepare : Silent im.words u v
  ready : Armed v (im.plan.values b) (BitVec.ofNat 32 (u.pc+1))
  pc : v.pc = im.ready
  readback : readyValues v.toCoreState (im.plan.inputs.size+im.plan.timers.size) =
    some (im.plan.values b)
  clock : u.wallClock+12 ≤ v.wallClock
  ext : v.ext = u.ext

structure Result (im : Image s) (v z : State B) (t endTick : Nat) (y : B)
    (es : List ImageReplay.Event) : Prop where
  path : ∃ a w, resumeAt v t = some a ∧ a.pc = im.start ∧ a.wallClock = t ∧
    Fetch im.words a w es ∧ w.pc = im.finish ∧ w.wallClock = endTick ∧ Silent im.words w z
  clock : z.wallClock = endTick+28
  stop : Stopped z
  parked : z.pc = 2
  bank : bankReady z.toCoreState 0
  ones : z.tcsReady.getD 1 0 ≤ z.wallClock
  board : z.ext.board = y
  sent : z.ext.sent = v.ext.sent

theorem Result.link {z : State B} {t finish y es} (h : Result im v z t finish y es)
    (prep : Dispatch im u v b)
    (sel : ∀ x : CohExt B, Peripherals.selector x lnkAddr = lnkAddr)
    (later : u.wallClock ≤ z.wallClock) (read : linkReadable u) : linkReadable z := by
  obtain ⟨a,w,wake,_,_,body,_,_,park⟩ := h.path
  obtain ⟨_,first,_⟩ := prep.prepare.trace
  obtain ⟨_,last,_⟩ := park.trace
  have clock : LinkClock.deadlines a = LinkClock.deadlines v :=
    post_resume v t 0 (fun x => LinkClock.deadlines x = LinkClock.deadlines v) rfl a wake
  apply LinkClock.readable sel _ later read
  rw [LinkClock.run last,LinkClock.run body.run,clock,LinkClock.run first]

structure Returned (im : Image s) (a z : State B) (endTick : Nat) (y : B)
    (es : List ImageReplay.Event) : Prop where
  path : ∃ w, Fetch im.words a w es ∧ w.pc = im.finish ∧ w.wallClock = endTick ∧ Silent im.words w z
  clock : z.wallClock = endTick+28
  stop : Stopped z
  parked : z.pc = 2
  bank : bankReady z.toCoreState 0
  ones : z.tcsReady.getD 1 0 ≤ z.wallClock
  board : z.ext.board = y
  sent : z.ext.sent = a.ext.sent

theorem Linked.stage (h : Linked fab i p send im barrier calls lib sym)
    (entry : Ingress sym u (p.payload b))
    (small : p.inputs.size ≤ liveLimit)
    (width : p.inputs.size+p.timers.size ≤ RTMQ.RegisterWindow.driverWidth) :
    ∃ v, Dispatch im u v b ∧ sym.entryPc[3]? = some (u.pc+1) ∧ u.pc+1 < ichCapacity := by
  obtain ⟨v,prep,ready,pc,rb,clock,ext,_,retPc,cap,saved,one⟩ := h.prepared entry small width
  have armed : Armed v (p.values b) (BitVec.ofNat 32 (u.pc+1)) :=
    ⟨ready,prep.fresh,saved,one⟩
  exact ⟨v,⟨prep,by rw [h.plan];exact armed,pc,by rw [h.plan];exact rb,clock,ext⟩,retPc,cap⟩

theorem Linked.retire {steps drain zero finish arm x y es retPc}
    (h : Linked fab i p send im barrier calls lib sym)
    (target : sym.entryPc[3]? = some retPc) (cap : retPc < ichCapacity)
    (body : Body (r := r) p b drain 0 steps p.blocks.toList)
    (actions : Actions (p.values b) b zero finish drain arm steps (B := B) x free y es)
    (loc : u.pc = im.start) (q : Running u (p.values b) (BitVec.ofNat 32 retPc))
    (bd : u.ext.board = x) (time : (u.wallClock:Int) = zero+arm) :
    ∃ z, Returned im u z (zero+finish).toNat y es := by
  obtain ⟨w,run,done,last,tick,out,sent⟩ := h.run_body body actions loc q bd time
  obtain ⟨z,park,hold,at2,endTime,board,quiet,stk,one⟩ := h.park target cap last done
  have eq : w.wallClock = (zero+finish).toNat := by omega
  exact ⟨z,⟨w,run,last,eq,park⟩,by rw [endTime,eq],hold,at2,stk,one,board.trans out,quiet.trans sent⟩

theorem Linked.single {steps drain}
    (h : Linked (.single i) i p send im barrier calls lib sym)
    (body : Body (r := r) p b drain 0 steps p.blocks.toList)
    (entry : Ingress sym u (p.payload b))
    (small : p.inputs.size ≤ liveLimit)
    (width : p.inputs.size+p.timers.size ≤ RTMQ.RegisterWindow.driverWidth) :
    ∃ v, Dispatch im u v b ∧
      ∀ t, v.wallClock+holdArmCycles ≤ t → ∀ (zero finish arm : Int) y es,
        (t : Int) = zero+arm →
        Actions (p.values b) b zero finish drain arm steps u.ext.board free y es →
        ∃ z, Result im v z t (zero+finish).toNat y es := by
  have empty := h.release
  rw [Barrier.single_empty] at empty
  cases empty
  have start : im.ready = im.start := Option.some.inj (h.ready.symm.trans h.start)
  obtain ⟨v,stage,retPc,cap⟩ := h.stage entry small width
  refine ⟨v,stage,?_⟩
  intro t after zero finish arm y es atT actions
  have armed := stage.ready
  rw [h.plan] at armed
  obtain ⟨a,wake,q,addr,bd,time⟩ := armed.wake after
  have loc := addr.trans (stage.pc.trans start)
  obtain ⟨z,result⟩ := h.retire retPc cap body actions loc q
    (by rw [bd,stage.ext]) (by rw [time,atT])
  obtain ⟨w,run,last,eq,park⟩ := result.path
  exact ⟨z,⟨a,w,wake,loc,time,run,last,eq,park⟩,result.clock,result.stop,result.parked,result.bank,
    result.ones,result.board,by rw [result.sent,bd]⟩

end Pipeline.RTMQ.Onboard
