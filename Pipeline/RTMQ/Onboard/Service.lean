import Pipeline.RTMQ.Onboard.Execution
import RTMQ.Checker.Pulse

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Conversion.CatSeqToRTMQ.Host
open Preparation Straight CoreDefs
variable {s : Schema} {p q : Plan s} {b : Binding s}
variable {words : Array Word} {sym : SymTab} {blocks : Array LinkBlock}
variable {r : Rig} {base j : Nat} {g : FetchGap s} {z : LinkBlock}
variable {u v : Master.State} {m : Word}


/-- The same slot remains live across CALL. It belongs to the caller and
the leaf has no local register window. -/
theorem heldLive {xs} (h : Live u.toCoreState xs) (keep : Call.Untouched u v)
    (later : u.wallClock ≤ v.wallClock) : Live v.toCoreState xs := by
  refine ⟨h.room,keep.stack.trans h.base,by rw [keep.read];exact Nat.le_trans h.switched later,?_⟩
  intro i w hi
  obtain ⟨value,raw⟩ := h.cells _ _ hi
  rw [keep.values,keep.ready]
  exact ⟨value,Nat.le_trans raw later⟩

theorem Delay.inside (d : Delay p b g j z)
    (h : Call.Pulse.Input m u) (live : Live u.toCoreState (p.values b))
    (linked : linkProgram blocks = some (sym,words))
    (row : Site blocks (base+j) z.body (z.term.relocate base))
    (addr : sym.entryPc[base+j]? = some u.pc) :
    ∃ v n, Call.Segment words u v n ∧ Call.Pulse.Input m v ∧
      sym.entryPc[base+(j+1)]? = some v.pc ∧
      (g.delay.eval b).cycles = n ∧ v.ext.board = u.ext.board := by
  cases d with
  | fixed n ticks fit =>
    obtain ⟨win,pos,room⟩ := placed_next linked (site_iff.mp row) addr
    obtain ⟨v,step⟩ := h.core.fixed n fit room
    exact ⟨v,n,step.body.segment win.placed (List.all_eq_true.mp win.safe),
      h.delay step,step.pc.symm ▸ pos,ticks,step.board⟩
  | armed a k slot timer arm fetch =>
    obtain ⟨atPc,pos,room⟩ := placed_timer linked (site_iff.mp row) addr
    change u.pc+2 < ichCapacity at room
    obtain ⟨v,_,aligned,clear,mask,clean,run,pc,free,clock,fetchAt,idle⟩ :=
      live.timer a slot timer (u.wallClock - (a.arm.eval b).cycles) (by omega)
        h.toReady (by omega)
    have ready : Ready v := ⟨⟨⟨free,aligned,fetchAt.symm,by omega⟩,idle⟩,mask,clear,clean⟩
    have late := (CommitLog.body_log run).1
    have duration := (a.timer.load_range b).1
    rw [a.exact,Time.eval_sub] at duration
    change 10 ≤ (a.nextFetch.eval b).cycles - (a.arm.eval b).cycles at duration
    have step := h.core.dynamic (n := v.wallClock-u.wallClock) ready run (by unfold timMinLoad; omega) pc (by omega)
    have safe : ∀ i ∈ [a.instr,timerHold], i.pcIndependent = true := by
      intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl
    refine ⟨v,_,step.body.segment atPc safe,h.delay step,by rw [pc];exact pos,?_,step.board⟩
    rw [arm,fetch] at clock
    rw [FetchGap.delay,Time.eval_sub]
    change (g.fetch.eval b).cycles - (g.arm.eval b).cycles = _
    omega

/-- One Master capture, independent of the current register contents. -/
def Edge (m v : Word) (code : List Instr) :=
  ∃ a src, code = [.amk ttlAddr a src .next] ∧ m ≠ 0 ∧
    (∀ st : Master.State, maskValue st a = some m) ∧
    ∀ st : Master.State, sourceValue st src = some v

theorem Edge.step {code value} (e : Edge m value code)
    (q : Call.Pulse.Input m u) (room : u.pc+code.length < ichCapacity) :
    ∃ v, Call.Body u v code 1 ∧ Call.Pulse.Input m v ∧
      v.ext.board = (Master.write u m value).ext.board := by
  obtain ⟨a,src,rfl,nz,mask,data⟩ := e
  obtain ⟨v,d,out⟩ := Call.Body.edge q.core q.direction q.past room nz (mask u) (data u)
  exact ⟨v,d,⟨d.next,by rw [out];exact q.direction,by rw [out,d.clock]; simp [Master.write]⟩,out⟩

theorem Edge.first {code} (e : Edge m m code) (h : Call.Pulse.Input m u)
    (live : Live u.toCoreState (p.values b))
    (link : linkProgram blocks = some (sym,words)) (pos : sym.entryPc[j]? = some u.pc)
    (high : Site blocks j code (.fallthrough (j+1))) :
    ∃ v, Call.Segment words u v 1 ∧ Call.Pulse.Input m v ∧
      Live v.toCoreState (p.values b) ∧ sym.entryPc[j+1]? = some v.pc ∧
      v.ext.board = (Master.write u m m).ext.board := by
  obtain ⟨win,target,room⟩ := placed_next link (site_iff.mp high) pos
  obtain ⟨v,d,input,out⟩ := e.step h room
  exact ⟨v,d.segment win.placed (List.all_eq_true.mp win.safe),input,
    heldLive live d.held (by rw [d.clock];omega),d.pc.symm ▸ target,out⟩

theorem Edge.last {code pad} (e : Edge m 0 code) (h : Call.Pulse.Input m u)
    (link : linkProgram blocks = some (sym,words)) (pos : sym.entryPc[j]? = some u.pc)
    (low : Site blocks j (code ++ linearWait pad) .retLnk) :
    ∃ v, Call.Segment words u v (1+pad) ∧
      words[v.pc]? = some (encode ret) ∧
      v.ext.board = (Master.write u m 0).ext.board := by
  obtain ⟨room,placed,last⟩ := linked_return link pos (site_iff.mp low)
  obtain ⟨block⟩ := linkProgram_slice link (site_iff.mp low)
  rw [List.length_append] at room
  obtain ⟨v,d,input,out⟩ := e.step h (by omega)
  obtain ⟨w,delay⟩ := input.core.linear pad (by rw [d.pc]; omega)
  have both := d.thenDo delay.body
  exact ⟨w,both.segment placed (List.all_eq_true.mp block.independent),by rw [both.pc];exact last,
    delay.board.trans out⟩


/-- Exact three-block leaf produced for a single reservation. -/
structure Service (p : Plan s) (b : Binding s) (blocks : Array LinkBlock) (base j : Nat)
    (m : Word) (g : FetchGap s) (pad : Nat) : Prop where
  code : ∃ high z low, Edge m m high ∧ Delay p b g (j+1) z ∧ Edge m 0 low ∧
    Site blocks (base+j) high (.fallthrough (base+j+1)) ∧
    Site blocks (base+(j+1)) z.body (z.term.relocate base) ∧
    Site blocks (base+(j+1+1)) (low ++ servicePad pad) .retLnk

variable {pad : Nat}

theorem Service.exec (d : Service p b blocks base j m g pad)
    (link : linkProgram blocks = some (sym,words)) (pos : sym.entryPc[base+j]? = some u.pc)
    (input : Call.Pulse.Input m u) (live : Live u.toCoreState (p.values b)) :
    ∃ v n, Call.Segment words u v (1+n+(1+pad)) ∧
      words[v.pc]? = some (encode ret) ∧ (g.delay.eval b).cycles = n ∧
      v.ext.board = (Call.Pulse.edges m 0 (1+n)).foldl (Call.Pulse.drive m u.wallClock) u.ext.board := by
  obtain ⟨high,z,low,rise,delay,fall,first,inside,last⟩ := d.code
  obtain ⟨x,start,h,live',atDelay,out⟩ := rise.first input live link pos first
  rw [Nat.add_assoc base j] at atDelay
  obtain ⟨y,n,gap,q,atEnd,ticks,still⟩ := delay.inside h live' link inside atDelay
  simp [servicePad,Gap.emit,Gap.useTimer] at last
  obtain ⟨v,stop,retWord,board⟩ := fall.last q link atEnd last
  refine ⟨v,n,(start.thenDo gap).thenDo stop,retWord,ticks,?_⟩
  rw [board]
  simp [Call.Pulse.edges,Call.Pulse.drive,Master.write,gap.clock,start.clock,still,out,Nat.add_assoc]


theorem Service.roundtrip {site next}
    (d : Service p b blocks base j m g pad)
    (link : linkProgram blocks = some (sym,words)) (pos : sym.entryPc[site]? = some u.pc)
    (caller : Site blocks site [] (.call (base+j) next))
    (input : Call.Pulse.Input m u) (live : Live u.toCoreState (p.values b)) :
    ∃ v n, Call.Return words u v (20+(1+n+(1+pad))) ∧
      sym.entryPc[next]? = some v.pc ∧ (g.delay.eval b).cycles = n ∧
      v.ext.board = (Call.Pulse.edges m 10 (1+n)).foldl (Call.Pulse.drive m u.wallClock) u.ext.board ∧
      Live v.toCoreState (p.values b) := by
  obtain ⟨addr,target,back,room,_,_,callWord⟩ :=
    linked_call (args := []) (pending := []) link pos (site_iff.mp caller)
  obtain ⟨_,_,_,_,_,_,first,_⟩ := d.code
  have bound : addr.toNat < ichCapacity := by
    obtain ⟨win,_,strict⟩ := placed_next link (site_iff.mp first) target
    omega
  let x := jumpState u addr.toNat
  have h : Call.Pulse.Input m x :=
    ⟨input.core.jump bound,input.direction,fun e he =>
      Nat.lt_of_lt_of_le (input.past e he) (Nat.le_add_right _ 10)⟩
  have cells : Live x.toCoreState (p.values b) :=
    heldLive (u := u) (v := x) live ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (Nat.le_add_right _ 10)
  obtain ⟨y,n,exec,last,ticks,out⟩ := d.exec link target h cells
  obtain ⟨v,ret,board⟩ := Call.Segment.returned input.core bound room callWord exec last
  refine ⟨v,n,ret,by rw [ret.resume];exact back,ticks,?_,heldLive live ret.frame (by rw [ret.clock];omega)⟩
  rw [board,out]
  simp [x,jumpState,Call.Pulse.edges,Call.Pulse.drive,Nat.add_assoc]


end Pipeline.RTMQ.Onboard
