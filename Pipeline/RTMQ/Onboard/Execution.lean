import Pipeline.RTMQ.Onboard.Rows
import Pipeline.RTMQ.Host.RowStream

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Conversion.CatSeqToRTMQ.Host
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

/-- Address translation for an entire slice including empty blocks. -/
def Mapped (blocks : Array LinkBlock) (base j : Nat) (xs : List LinkBlock) :=
  ∀ k z, xs[k]? = some z → Site blocks (base+(j+k)) z.body (z.term.relocate base)

theorem Mapped.head {zs} (h : Mapped blocks base j (z::zs)) :
    Site blocks (base+j) z.body (z.term.relocate base) :=
  h 0 z rfl

theorem Mapped.tail {zs} (h : Mapped blocks base j (z::zs)) :
    Mapped blocks base (j+1) zs := by
  intro k w pos
  rw [Nat.add_assoc j,Nat.add_comm 1]
  exact h (k+1) w pos

theorem Linked.mapped (h : Linked fab i p send im barrier calls lib sym) :
    Mapped (assembled p send calls barrier lib)
      (6+p.timers.size+barrier.size) 0 p.blocks.toList := by
  intro n z pos
  rw [Array.getElem?_toList] at pos
  have lt := (Array.getElem?_eq_some_iff.mp pos).choose
  have sz : (prologue p.inputs.size send).size = 5 := rfl
  rw [site_iff]
  unfold assembled
  dsimp only
  have count := h.count
  rw [Array.getElem?_append_left,Array.getElem?_append_left,Array.getElem?_push,ite_eq_right,
    Array.getElem?_append_right] <;>
    simp only [relocate,Array.size_push,Array.size_append,sz,Array.size_map] <;> try omega
  rw [Array.getElem?_map,show 6+p.timers.size+barrier.size+(0+n)-(5+calls.size+1+barrier.size) = n
    by omega,pos,count]
  rfl

theorem Delay.advance (d : Delay p b g j z) (h : Running u (p.values b) back)
    (linked : linkProgram blocks = some (sym,words))
    (row : Site blocks (base+j) z.body (z.term.relocate base))
    (addr : sym.entryPc[base+j]? = some u.pc) :
    ∃ v, Advance words u v (p.values b) back ∧ sym.entryPc[base+(j+1)]? = some v.pc ∧
      (v.wallClock : Int) = u.wallClock + (g.delay.eval b).cycles := by
  cases d with
  | fixed n ticks fit =>
    obtain ⟨win,pos,room⟩ := placed_next linked (site_iff.mp row) addr
    obtain ⟨v,adv,clock,pc⟩ := h.fixed win fit room
    exact ⟨v,adv,pc.symm ▸ pos,by rw [ticks,clock,Int.natCast_add]⟩
  | armed a k slot timer arm fetch =>
    obtain ⟨atPc,pos,room⟩ := placed_timer linked (site_iff.mp row) addr
    obtain ⟨v,adv,clock,pc⟩ := h.dynamic a slot timer
      (u.wallClock - (a.arm.eval b).cycles) (by omega) atPc room
    refine ⟨v,adv,?_,?_⟩
    · rw [pc];exact pos
    · rw [clock,arm,fetch,FetchGap.delay,Time.eval_sub]
      change _ = _ + ((g.fetch.eval b).cycles - (g.arm.eval b).cycles)
      omega


/-- The placed packet action is parametric in its operand encoding. Only
the statement about a single packet is device-specific. -/
def Applied (xs : List Word) (b : Binding s) (time : Int) (op : List (Materialization s)) (x y : B)
    (a c : Host.Coherent.Live) (es : List ImageReplay.Event) :=
  ∀ code, Relocated b xs op code → code.all packetWord → ∀ (v : State B), Ready v → Fresh v → v.ext.board = x →
    (v.wallClock : Int) = time → a.holds v → Live v.toCoreState xs →
    v.tcsReady.getD 1 0 ≤ v.wallClock → v.pc + code.length < ichCapacity →
    ∃ w, Transfer v w code y ∧ Fresh w ∧ c.holds w ∧ bodyTrace code v = some (w,es)

theorem Applied.fixed {t a c x y es ws}
    (h : Action t ws (B := B) x y a c es) :
    Applied xs b t (ws.map .fixed) x y a c es := by
  intro code r _
  rw [r.literal]
  intro s q fresh board clock hold _ _
  exact h s q fresh board clock hold

theorem Applied.append {t a c d x y z es fs left right}
    (h : Applied xs b t left (B := B) x y a c es)
    (k : Applied xs b (t + (left.map Materialization.cost).sum) right y z c d fs) :
    Applied xs b t (left ++ right) x z a d (es ++ fs) := by
  intro code r safe v q fresh board clock hold live ones room
  obtain ⟨u,w,rfl,l,m⟩ := r.split
  rw [List.all_append,Bool.and_eq_true] at safe
  rw [List.length_append] at room
  obtain ⟨mid,tr,past,hld,log⟩ := h u l safe.1 v q fresh board clock hold live ones (by omega)
  have keep := tr.keep 1 (by
    intro reg lo mem
    have hh := List.all_eq_true.mp safe.1 _ mem
    have ok : 2 ≤ reg.toNat ∧ reg.toNat < 28 := by
      simpa [packetWord,Instr.isLinearBody,Instr.pcIndependent,Instr.flow,RTMQ.RegisterWindow.reservedBase] using hh
    change _ ≠ 1;omega)
  obtain ⟨out,step,done,held,last⟩ := k w m safe.2 mid tr.ready past tr.board
    (by rw [tr.clock,l.width];omega) hld (live.later tr.frame (by rw [tr.clock];omega))
    (by rw [tr.clock];have e : mid.tcsReady[1] = v.tcsReady[1] := keep.2; simp [Vector.getD,e] at ones ⊢;omega)
    (by rw [tr.pc];omega)
  exact ⟨out,tr.append step,done,held,body_append log last⟩

inductive Actions (xs : List Word) (b : Binding s) (zero finish : Int) (drain : FetchGap s) :
    Int → List (FetchGap s × Packet r s) → B → Host.Coherent.Live → B → List ImageReplay.Event → Prop
  | done {arm x a} (gap : (drain.delay.eval b).cycles = finish-arm) :
      Actions xs b zero finish drain arm [] x a x []
  | step {arm g pkt steps x y z a c es fs}
      (gap : (FetchGap.delay g |>.eval b).cycles = (pkt.start.eval b).cycles-arm)
      (op : Applied xs b (zero+(pkt.start.eval b).cycles) pkt.work x y a c es)
      (tail : Actions xs b zero finish drain ((pkt.issue.eval b).cycles+1) steps y c z fs) :
      Actions xs b zero finish drain arm ((g,pkt)::steps) x a z (es ++ fs)

theorem Body.run {j steps drain zs} (body : Body (r := r) p b drain j steps zs)
    {zero finish arm x y a es}
    (act : Actions (p.values b) b zero finish drain arm steps (B := B) x a y es)
    (linked : linkProgram blocks = some (sym,words))
    (span : Mapped blocks base j zs)
    (addr : sym.entryPc[base+j]? = some u.pc)
    (start : Running u (p.values b) back) (board : u.ext.board = x)
    (clock : (u.wallClock : Int) = zero+arm) (hold : a.holds u) :
    ∃ v, Fetch words u v es ∧ Running v (p.values b) back ∧
      sym.entryPc[base+(j+zs.length)]? = some v.pc ∧
      (v.wallClock : Int) = zero+finish ∧ v.ext.board = y ∧ v.ext.sent = u.ext.sent := by
  induction body generalizing u arm x a es with
  | done delay =>
    cases act with
    | done gap =>
      obtain ⟨v,h,pc,t⟩ := delay.advance start linked span.head addr
      exact ⟨v,h.run,h.next,pc,by omega,h.board.trans board,h.sent⟩
  | @step j z g pkt ps rest op delay dst moves safe _ ih =>
    cases act with
    | step gap first tail =>
      obtain ⟨v,h,pc,t⟩ := delay.advance start linked span.head addr
      have opSite := span.tail.head
      rw [dst] at opSite
      obtain ⟨win,next,room⟩ := placed_next linked (site_iff.mp opSite) pc
      have keep : a.holds v := by
        unfold Host.Coherent.Live.holds
        rw [h.cursor,h.mem,h.raw]
        exact hold
      obtain ⟨w,tr,fresh,more,trace⟩ := first _ moves safe v h.next.ready h.run.fresh
        (h.board.trans board) (by omega) keep h.next.live h.next.ones room
      have run := win.exec trace tr.pc fresh
      rw [← tr.pc] at next
      have atW : (w.wallClock : Int) = zero + ((pkt.issue.eval b).cycles + 1) := by
        have hh := pkt.span b
        rw [tr.clock,moves.width]
        omega
      obtain ⟨endState,run',done,loc,time,out,sent⟩ :=
        ih tail span.tail.tail next (h.next.packet tr safe fresh) tr.board atW more
      refine ⟨endState,h.run.thenDo (run.thenDo run'),done,?_,time,out,?_⟩
      · rw [List.length_cons,List.length_cons,show j+(rest.length+1+1) = j+2+rest.length by omega]
        exact loc
      · rw [sent,tr.sent,h.sent]


theorem Linked.run_body (h : Linked fab i p send im barrier calls lib sym) {steps drain}
    (body : Body (r := r) p b drain 0 steps p.blocks.toList) {zero finish arm x y es}
    (act : Actions (p.values b) b zero finish drain arm steps (B := B) x free y es)
    (addr : u.pc = im.start)
    (start : Running u (p.values b) back) (board : u.ext.board = x)
    (clock : (u.wallClock : Int) = zero+arm) :
    ∃ v, Fetch im.words u v es ∧ Running v (p.values b) back ∧ v.pc = im.finish ∧
      (v.wallClock : Int) = zero+finish ∧ v.ext.board = y ∧ v.ext.sent = u.ext.sent := by
  obtain ⟨v,run,done,loc,time,out,sent⟩ := body.run act h.image h.mapped
    (by rw [addr,Nat.add_zero];exact h.start) start board clock trivial
  rw [Nat.zero_add,Array.length_toList,h.finish] at loc
  exact ⟨v,run,done,(Option.some.inj loc).symm,time,out,sent⟩

end Pipeline.RTMQ.Onboard
