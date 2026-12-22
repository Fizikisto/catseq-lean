import Pipeline.RTMQ.Onboard.Release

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

variable {caps : RwgCaps}

abbrev pair (k : RwgCaps) := rfRack k []

def releasePlan (k : RwgCaps) : BroadcastPlan (pair k) :=
  ⟨0,rfl,fun _ _ => route,65535,7,16⟩

def bus (caps : RwgCaps) := (SyncFabric.coordinated (r := pair caps)
  ⟨0,rfl,[(1,route)],65535,7,16,by simp,of_decide_eq_true rfl,rfl⟩)

theorem bus_ok : domainOf (releasePlan caps) = .ok (bus caps) := by rfl

open RTMQ.Lowering.Barrier
theorem start_leader : Barrier.domain (bus caps) 0 .initial .wake = .ok #[
  ⟨sendRt 65535 7 .wake,.fallthrough 1⟩,⟨alignment,.fallthrough 2⟩] := by rfl

theorem start_follower {w : BoardId (pair caps)} (hw : w ≠ 0) :
    Barrier.domain (bus caps) w .initial .wake = .ok #[
  ⟨arm 7 .rtlink,.barrierHold 1⟩,⟨postWake 7 .wake,.fallthrough 2⟩,⟨[],.fallthrough 3⟩] := by
  have bound : w.val < 2 := w.isLt
  have ne : w.val ≠ 0 := fun eq => hw (Fin.ext eq)
  have eq : w = 1 := Fin.ext (by change w.val = 1;omega)
  subst w;rfl'

theorem Linked.barrier_rows (h : Linked fab i p send im barrier calls lib sym) :
    Mapped (assembled p send calls barrier lib) (6+p.timers.size) 0 barrier.toList := by
  intro n z pos
  rw [Array.getElem?_toList] at pos
  have lt := (Array.getElem?_eq_some_iff.mp pos).choose
  have sz : (prologue p.inputs.size send).size = 5 := rfl
  rw [site_iff]
  unfold assembled
  dsimp only
  have count := h.count
  rw [Array.getElem?_append_left,Array.getElem?_append_left,Array.getElem?_push,ite_eq_right,
    Array.getElem?_append_left,Array.getElem?_append_right] <;>
    simp only [relocate,Array.size_push,Array.size_append,sz,Array.size_map] <;> try omega
  rw [Array.getElem?_map,show 6+p.timers.size+(0+n)-(5+calls.size+1) = n by omega,pos,count]
  rfl


private theorem windows {im : Array Word} {pc : Nat} {xs ys : List Instr}
    (left : Window im pc xs) (right : Window im (pc+xs.length) ys) :
    Window im pc (xs ++ ys) := by
  refine ⟨?_,by rw [List.length_append,← Nat.add_assoc];exact right.room,
    by rw [List.all_append,left.safe,right.safe];rfl⟩
  intro j hj
  by_cases side : j < xs.length
  · rw [List.getElem_append_left side]
    exact left.placed j side
  · rw [List.length_append] at hj
    rw [List.getElem_append_right (by omega),show pc+j = pc+xs.length+(j-xs.length) by omega]
    exact right.placed _ (by omega)

theorem Linked.leader_start
    (h : Linked (bus caps) 0 p send im barrier calls lib sym) :
    Window im.words im.ready dispatch ∧ im.start = im.ready + 15 ∧ im.ready+15 < ichCapacity := by
  have arr := h.release
  rw [start_leader] at arr
  cases arr
  have head := placed_next h.image (site_iff.mp h.barrier_rows.head) h.ready
  have last := placed_next h.image (site_iff.mp h.barrier_rows.tail.head) head.2.1
  exact ⟨windows head.1 last.1,Option.some.inj (h.start.symm.trans last.2.1),last.2.2⟩

theorem Linked.worker_start {w : BoardId (pair caps)}
    (h : Linked (bus caps) w p send im barrier calls lib sym) (worker : w ≠ 0) :
    Window im.words im.ready (resume 7) ∧ im.start = im.ready + 6 ∧ im.ready+6 < ichCapacity := by
  have arr := h.release
  rw [start_follower worker] at arr
  cases arr
  have head := placed_hold h.image (site_iff.mp h.barrier_rows.head) h.ready
  have next := placed_next h.image (site_iff.mp h.barrier_rows.tail.head) head.2.1
  have last := placed_next h.image (site_iff.mp h.barrier_rows.tail.tail.head) next.2.1
  have arm : Window im.words im.ready (Barrier.park 7) :=
    ⟨head.1,Nat.le_of_lt head.2.2,rfl⟩
  exact ⟨windows arm next.1,Option.some.inj (h.start.symm.trans last.2.1),last.2.2⟩


variable {v a : State B} {t sender : Nat}
open ProgramCFG

/-- Release is part of the fetched image. A worker only resumes from the
frame actually emitted by the leader and consumed by the modeled link. -/
def Sync (im : Image s) (v a : State B) (lead : Bool) (t sender : Nat) :=
  ∃ w, resumeAt v t = some w ∧
  if lead then t = sender ∧ Fetch im.words w a ∧ a.ext.sent = stamp sender :: v.ext.sent
  else t ≤ sender ∧ ∃ p q, Fetch im.words w p ∧
    deliverFrame 7 65535 route (stamp sender) p = some q ∧
    Fetch im.words q a ∧ a.ext.sent = v.ext.sent

omit [Logged B] [Observer B] [BoardIO B] in
private theorem deadlines {w x : State B} {frm : Nat × RTMQ.Spec.Frame}
    (h : deliverFrame 7 65535 route frm w = some x) :
    LinkClock.deadlines x = LinkClock.deadlines w := by
  obtain ⟨_,_⟩ := frm
  unfold deliverFrame at h
  dsimp only at h
  split at h <;> try contradiction
  exact LinkClock.delivered h

theorem Sync.clocks {lead} (h : Sync im v a lead t sender) :
    LinkClock.deadlines a = LinkClock.deadlines v := by
  obtain ⟨w,wake,run⟩ := h
  have next : LinkClock.deadlines w = LinkClock.deadlines v :=
    post_resume v t 0 (fun x => LinkClock.deadlines x = LinkClock.deadlines v) rfl w wake
  split at run
  · exact (LinkClock.run run.2.1.run).trans next
  · obtain ⟨_,p,q,first,delivery,last,_⟩ := run
    rw [LinkClock.run last.run,deadlines delivery,LinkClock.run first.run,next]

structure Started (im : Image s) (u v a : State B) (b : Binding s) (lead : Bool) (t sender : Nat) : Prop where
  path : Sync im v a lead t sender
  pc : a.pc = im.start
  clock : a.wallClock = sender+15
  board : a.ext.board = u.ext.board
  running : Running a (im.plan.values b) (BitVec.ofNat 32 (u.pc+1))

theorem Linked.send_start {u v : NodeState MasterExt}
    (h : Linked (bus caps) 0 p send im barrier calls lib sym)
    (d : Dispatch im u v b) (after : v.wallClock+holdArmCycles ≤ t) :
    ∃ a, Started im u v a b true t t := by
  obtain ⟨w,wake,q,addr,ext,atT⟩ := d.ready.wake after
  obtain ⟨code,loc,room⟩ := h.leader_start
  rw [← d.pc,← addr] at code loc room
  obtain ⟨a,run,_,ready,pc,clock,board,sent,frame,mem,raw⟩ :=
    Host.Coherent.send (ys := []) (by rw [List.append_nil];exact code) (.inr room) q.ready q.fresh
  have go := q.next ready run.fresh (by omega) frame (by rw [mem]) (by rw [raw]) (by rw [raw])
  refine ⟨a,⟨w,wake,rfl,run,?_⟩,pc.trans loc.symm,by omega,by rw [board,ext,d.ext],go⟩
  rw [sent,atT,ext]

theorem Linked.receive_start {w : BoardId (pair caps)}
    (h : Linked (bus caps) w p send im barrier calls lib sym) (worker : w ≠ 0)
    (d : Dispatch im u v b) (after : v.wallClock+holdArmCycles ≤ t) (earlier : t ≤ sender)
    (sel : BoardIO.selector u.ext.board scpAddr = scpAddr) :
    ∃ a, Started im u v a b false t sender := by
  obtain ⟨x,wake,q,addr,ext,atT⟩ := d.ready.wake after
  obtain ⟨code,loc,room⟩ := h.worker_start worker
  rw [← d.pc,← addr] at code loc room
  obtain ⟨f,g,a,first,delivery,last,_,ready,pc,clock,board,frame,mem,raw,sent⟩ :=
    Host.Coherent.receive (ys := []) sender (by rw [List.append_nil];exact code)
      (.inr room) (by rw [ext,d.ext];exact sel) q.ready (by omega) q.fresh
  have go := q.next ready last.fresh (by omega) frame (by rw [mem]) (by rw [raw]) (by rw [raw])
  refine ⟨a,⟨x,wake,earlier,f,g,first,delivery,last,?_⟩,pc.trans loc.symm,clock,by rw [board,ext,d.ext],go⟩
  rw [sent,ext]


/-- The worker and leader reuse the same timed execution and real
epilogue, including the saved return address and the next CALL deadline. -/
structure Cycle (im : Image s) (u v z : State B) (b : Binding s)
    (lead : Bool) (t sender finish : Nat) (y : B) (es : List ImageReplay.Event) : Prop where
  prepared : Dispatch im u v b
  path : ∃ a, Started im u v a b lead t sender ∧ Returned im a z finish y es
  next : linkReadable z

theorem Linked.cycle {lead steps drain zero finish arm y es}
    (h : Linked fab i p send im barrier calls lib sym)
    (prep : Dispatch im u v b)
    (target : sym.entryPc[3]? = some (u.pc+1)) (cap : u.pc+1 < ichCapacity)
    (start : Started im u v a b lead t sender)
    (time : (↑(sender+15) : Int) = zero+arm)
    (after : v.wallClock+holdArmCycles ≤ t)
    (order : t ≤ sender)
    (body : Body (r := r) p b drain 0 steps p.blocks.toList)
    (actions : Actions (p.values b) b zero finish drain arm steps (B := B) u.ext.board free y es)
    (endTime : arm ≤ finish)
    (sel : ∀ x : CohExt B, Peripherals.selector x lnkAddr = lnkAddr)
    (read : linkReadable u) :
    ∃ z, Cycle im u v z b lead t sender (zero+finish).toNat y es := by
  have q := start.running
  rw [h.plan] at q
  obtain ⟨z,done⟩ := h.retire target cap body actions start.pc q start.board (by rw [start.clock,time])
  refine ⟨z,prep,⟨a,start,done⟩,?_⟩
  obtain ⟨w,run,_,_,park⟩ := done.path
  obtain ⟨_,first,_⟩ := prep.prepare.trace
  obtain ⟨_,last,_⟩ := park.trace
  apply LinkClock.readable sel _ _ read
  · rw [LinkClock.run last,LinkClock.run run.run,start.path.clocks,LinkClock.run first]
  · have := done.clock
    have := prep.clock
    omega

end Pipeline.RTMQ.Onboard
