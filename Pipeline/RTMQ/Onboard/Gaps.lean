import Pipeline.RTMQ.Onboard.Ingress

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

structure Running (u : State B) (xs : List Word) (back : Word) : Prop where
  ready : Ready u
  fresh : Fresh u
  live : Live u.toCoreState xs
  saved : Preparation.Cell u.toCoreState 30 back u.wallClock
  ones : u.tcsReady.getD 1 0 ≤ u.wallClock

omit [Observer B] in
theorem Running.next (h : Running u xs back) (ready : Ready v) (past : Fresh v)
    (later : u.wallClock ≤ v.wallClock) (frame : Frame u v)
    (mem : v.tcsMem[30] = u.tcsMem[30]) (raw : v.tcsReady[30] = u.tcsReady[30])
    (one : v.tcsReady[1] = u.tcsReady[1]) : Running v xs back := by
  refine ⟨ready,past,h.live.later frame later,?_,?_⟩
  · have a := h.saved
    simp [Preparation.Cell,Vector.getD,mem,raw] at a ⊢
    exact ⟨a.1,Nat.le_trans a.2 later⟩
  · have a := h.ones
    simp [Vector.getD,one] at a ⊢
    exact Nat.le_trans a later

omit [Observer B] in
theorem Running.packet {body out} (h : Running u xs back) (step : Transfer u v body out)
    (safe : body.all packetWord) (past : Fresh v) : Running v xs back := by
  have ok : ∀ r l, Instr.glo r l ∈ body → 2 ≤ r.toNat ∧ r.toNat < 28 := by
    intro r l eq
    have hh := List.all_eq_true.mp safe _ eq
    simpa [packetWord,Instr.isLinearBody,Instr.pcIndependent,Instr.flow,RTMQ.RegisterWindow.reservedBase] using hh
  have a := step.keep 30 (by intro r l e; have := ok _ _ e;change _ ≠ 30;omega)
  have c := step.keep 1 (by intro r l e; have := ok _ _ e;change _ ≠ 1;omega)
  exact h.next step.ready past (by rw [step.clock];omega) step.frame a.1 a.2 c.2


structure Advance (words : Array Word) (u v : State B) (xs : List Word) (back : Word) : Prop where
  run : Fetch words u v
  next : Running v xs back
  board : v.ext.board = u.ext.board
  sent : v.ext.sent = u.ext.sent
  cursor : v.cursor = u.cursor
  mem : v.tcsMem = u.tcsMem
  raw : v.tcsReady = u.tcsReady

theorem Running.fixed (h : Running u xs back) {n : Nat}
    (atPc : Window words u.pc (Gap.emit .fixed n)) (bound : n ≤ 2^32)
    (fit : u.pc + (Gap.emit .fixed n).length < ichCapacity) :
    ∃ v, Advance words u v xs back ∧ v.wallClock = u.wallClock+n ∧
      v.pc = u.pc+(Gap.emit .fixed n).length := by
  obtain ⟨v,run,ready,pc,clock,bd,sent,cur,mem,raw,frame⟩ :=
    Straight.wait .fixed u h.ready n bound fit
  have step := atPc.quiet run pc h.fresh bd (gap_clean _ _)
  exact ⟨v,⟨step,h.next ready step.fresh (by omega) frame
    (by simp [mem]) (by simp [raw]) (by simp [raw]),bd,sent,cur,mem,raw⟩,clock,pc⟩

theorem Running.dynamic (h : Running u (p.values b) back) (a : Arm s) {j : Nat}
    (slot : a.slot = p.inputs.size+j) (selected : p.timers[j]? = some a.timer)
    (origin : Int) (atArm : (u.wallClock : Int) = origin + (a.arm.eval b).cycles)
    (atPc : EncodedAt words u.pc [a.instr,timerHold]) (fit : u.pc+2 < ichCapacity) :
    ∃ v, Advance words u v (p.values b) back ∧
      (v.wallClock : Int) = origin + (a.nextFetch.eval b).cycles ∧ v.pc = u.pc+2 := by
  obtain ⟨v,view,aligned,clear,mask,clean,run,pc,free,clock,fetch,idle⟩ :=
    h.live.timer a slot selected origin atArm h.ready (by omega)
  have ready : Ready v := ⟨⟨⟨free,aligned,fetch.symm,by omega⟩,idle⟩,mask,clear,clean⟩
  have w : Window words u.pc [a.instr,timerHold] := ⟨atPc,by simp;omega,rfl⟩
  have bd : v.ext.board = u.ext.board := congrArg (fun z => z.2.2.2.2.2.2.board) view
  have sent : v.ext.sent = u.ext.sent := congrArg (fun z => z.2.2.2.2.2.2.sent) view
  have cur : v.cursor = u.cursor := congrArg (fun z => z.2.2.2.2.1) view
  have step := w.quiet run pc h.fresh bd (by
    intro i hi pre
    simp at hi
    rcases hi with rfl|rfl <;> rfl)
  simp only [waitView,Prod.mk.injEq] at view
  have frame : Frame u v := ⟨view.2.2.1,view.2.2.2.1,view.2.2.2.2.2.1,
    fun _ _ => by rw [view.1,view.2.1];simp⟩
  exact ⟨v,⟨step,h.next ready step.fresh (body_log run).1 frame
    (by simp [view.1]) (by simp [view.2.1]) (by simp [view.2.1]),bd,sent,cur,view.1,view.2.1⟩,clock,pc⟩

end Pipeline.RTMQ.Onboard
