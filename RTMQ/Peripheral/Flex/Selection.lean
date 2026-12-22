import RTMQ.Assembly.Communication
import RTMQ.Conversion.ProgramToMachine.ProgramCFG

/-! Flex selection evidence at the external event boundary. The generic
coherent-node proof handles the mailbox deposit. GPIO samples the board
after settling, with no assumption about the preceding SPI activity. -/
namespace RTMQ.Assembly.FlexSelect
open RTMQ.Spec RTMQ.Lowering

open Lean in
run_cmd do
  for id in [`request, `settle, `dioMask, `carrier, `wrap, `nextDue] do
    modifyEnv fun e => addAlias e (`RTMQ.Assembly.FlexSelect ++ id)
      (mkPrivateNameCore `RTMQ.Spec.Boards.Flex (`RTMQ.Spec.Flex ++ id))

abbrev Machine := NodeState Spec.Flex.Ext

theorem mask_channels :
    (mask.zeroExtend 32).getLsbD 7 ∧ (mask.zeroExtend 32).getLsbD 1 ∧
    (mask.zeroExtend 32 &&& ~~~(0x82 : Word)) = 0 := by decide

theorem message_wakes (s : Machine) (tag : Storage.FrameTag) (hi lo : Word)
    (t arm : Nat) (fits : tag.val < Spec.Flex.scratchFrames)
    (held : s.holdAt = some arm) (aligned : s.resumeMisaligned = false)
    (clear : s.ext.node.deadline = none) (clock : s.wallClock ≤ t) (ready : arm ≤ t)
    (enabled : s.rsm = mask.zeroExtend 32)
    (monitor : s.ext.node.scp.getD 1 0 = 0x80000000 ||| BitVec.ofNat 32 tag.val) :
    let mem := (s.ext.node.scratch.set! (2*tag.val) hi).set! (2*tag.val+1) lo
    Spec.Flex.receive s t (BitVec.ofNat 20 tag.val) hi lo =
      some {s with ext.node.scratch := mem, holdAt := none, pendingResume := false, wallClock := t, fetchAt := t} := by
  have val : (BitVec.ofNat 20 tag.val).toNat = tag.val := Nat.mod_eq_of_lt (by
    unfold Spec.Flex.scratchFrames at fits
    omega)
  have h := ProgramCFG.receiveData_armed (carrier s) tag hi lo t 0 arm held aligned
    clear clock ready (enabled.symm ▸ mask_channels.2.1) monitor
  simp [Spec.Flex.receive, val, fits, guard, h]
  rfl

theorem wrong_tag_silent (s : Machine) (tag other : BitVec 20) (hi lo : Word)
    (t arm : Nat) (fits : other.toNat < Spec.Flex.scratchFrames)
    (held : s.holdAt = some arm) (clear : s.ext.node.deadline = none)
    (clock : s.wallClock ≤ t) (different : tag ≠ other)
    (monitor : s.ext.node.scp.getD 1 0 = 0x80000000 ||| tag.zeroExtend 32) :
    ∃ v, Spec.Flex.receive s t other hi lo = some v ∧ v.holdAt = some arm := by
  have bound : other.toNat < 8192 := by unfold Spec.Flex.scratchFrames at fits; omega
  have no : ProgramCFG.matchesMonitor (0x80000000 ||| tag.zeroExtend 32)
      (other.zeroExtend 32) = false := by
    unfold ProgramCFG.matchesMonitor
    simp +ground [BitVec.msb_or, BitVec.extractLsb'_or,
      BitVec.extractLsb'_setWidth_of_le (by decide : 0+20 ≤ 32), different]
  simp at monitor no
  simp [Spec.Flex.receive, fits, guard, receiveData, carrier, bound, externalArrival,
    clock, held, settleTimer, clear, Id.run, pure, CoreDefs.codedEvent, monitor, no, wrap]

theorem fifo_empty (s : CoreState) (b : Spec.Flex.State) (h : b.tags = #[]) :
    BoardIO.get s b 0x1a true = some 0x80000000 ∧ BoardIO.get s b 0x1b true = none := by
  simp [BoardIO.get, h]

theorem fifo_one (s : CoreState) (b : Spec.Flex.State) (stamp : Spec.Flex.Stamp) (pins : Word)
    (h : b.tags = #[(stamp,pins)]) :
    BoardIO.get s b 0x1a true = some (stamp.zeroExtend 32) ∧
    BoardIO.onRead b 0x1a = some b ∧ BoardIO.get s b 0x1b true = some pins ∧
    BoardIO.onRead b 0x1b = some {b with tags := #[]} := by
  simp [BoardIO.get, BoardIO.onRead, h]

theorem empty_flag (stamp : Spec.Flex.Stamp) :
    aluValue .lst 0x80000000 0 = -1 ∧ aluValue .lst (stamp.zeroExtend 32) 0 = 0 := by
  simp +ground [aluValue, BitVec.slt_zero_eq_msb, BitVec.msb_setWidth]

/-- The exact signed test and mask operations used by validateEdge. -/
theorem edge_gate (pins expected tail received generation : Word) :
    aluValue .and_ (aluValue .and_ (aluValue .equ pins expected) (aluValue .lst tail 0))
        (aluValue .equ received generation) =
      if pins = expected ∧ tail.msb ∧ received = generation then -1 else 0 := by
  simp [aluValue, BitVec.slt_zero_eq_msb]
  by_cases h : pins = expected <;> cases ht : tail.msb <;> by_cases hr : received = generation <;> simp [h,hr]

theorem message_gate (received generation : Word) :
    aluValue .equ received (aluValue .add generation 1) =
      if received = generation + 1 then -1 else 0 := by simp [aluValue]

/-- Even a valid next frame cannot authorize a step when an edge
was also sampled. This assumes dispatch is reachable after the wake. -/
theorem collision (pins expected tail generation : Word) :
    aluValue .and_ (aluValue .and_ (aluValue .equ pins expected) (aluValue .lst tail 0))
        (aluValue .equ (generation + 1) generation) = 0 := by
  rw [edge_gate]
  simp

def sampled (e : Spec.Flex.State) (t : Nat) : Word :=
  let g := e.gpio
  let prev := (if t == 0 then 0 else g.extTtlIn (t-1)) ^^^ g.dio[1]
  let cur := g.extTtlIn t ^^^ g.dio[1]
  BitVec.ofNat 32 (2^(min e.caps.nDio 32)-1) &&& g.dio[0] &&& g.ttl &&&
    ((~~~g.dio[2] &&& ~~~g.dio[3] &&& cur) ||| (g.dio[2] &&& ~~~prev &&& cur) |||
      (g.dio[3] &&& prev &&& ~~~cur))

theorem edge_wakes (s u : Machine) (t release arm : Nat)
    (arrival : (externalArrival s t >>= fun a => Peripherals.settle a false) = some u)
    (held : u.holdAt = some arm) (aligned : u.resumeMisaligned = false)
    (ready : arm ≤ t) (enabled : u.rsm = mask.zeroExtend 32)
    (clean : u.ext.node.board.tags = #[]) (event : sampled u.ext.node.board t ≠ 0) :
    let stamp := u.ext.node.board.stampOffset + BitVec.ofNat 24 t
    ∃ v, Spec.Flex.gpioArrival s t release = some v ∧ v.holdAt = none ∧
      v.wallClock = t+release ∧ v.pendingResume = false ∧
      v.ext.node.board.tags = #[(stamp,sampled u.ext.node.board t)] := by
  obtain ⟨a,ha,hu⟩ := Option.bind_eq_some_iff.mp arrival
  change settle a false = some u at hu
  have bit := enabled.symm ▸ mask_channels.1
  simp [sampled] at event
  simp [Spec.Flex.gpioArrival, ha, hu, dioMask, event, clean, bit, request, held, aligned, ready, sampled]

/-- Neither a held node nor an alignment fault can fetch. -/
theorem blocked (im : Array Word) (s : Machine)
    (h : s.holdAt.isSome ∨ s.resumeMisaligned = true) : Spec.Flex.fetch im s = none := by
  have off : (s.holdAt.isNone && !s.resumeMisaligned) = false := by
    rcases h with h|h
    · cases e : s.holdAt <;> simp_all
    · simp [h]
  simp only [Spec.Flex.fetch,bind,Option.bind_eq_none_iff]
  intros
  simp [stepInstr,stepLocal,off,guard]

def drained (b : Spec.Flex.State) : Bool := (nextDue b).isNone

theorem drained_idle {b : Spec.Flex.State} (h : drained b) (t : Nat) :
    Spec.Flex.NoCompletionThrough b t := by
  simp only [drained, Option.isNone_iff_eq_none] at h
  simp [Spec.Flex.NoCompletionThrough,h]

/-- A Flex select is parked with no SPI work left or timer pending.
The FIFO starts empty. Wall clock, earlier history and SPI data are free. -/
structure Armed (s : Machine) (arm : Nat) (mail : Bool := true) : Prop where
  held : s.holdAt = some arm
  aligned : s.resumeMisaligned = false
  room : s.pc < Spec.Flex.ichLimit
  previous : s.lastIchPc < Spec.Flex.ichLimit
  source : s.rsm = if mail then mask.zeroExtend 32 else 0x80
  clear : s.ext.node.deadline = none
  fifo : s.ext.node.board.tags = #[]
  idle : ∀ t, Spec.Flex.NoCompletionThrough s.ext.node.board t

variable {s : Machine} {arm t : Nat} {mail : Bool}

private theorem parked (h : Armed s arm mail) (clock : s.wallClock ≤ t) :
    (externalArrival s t >>= fun a => Peripherals.settle a false) =
      some {s with wallClock := t, fetchAt := max t s.fetchAt,
                   ext.node.board := Spec.Flex.advance s.ext.node.board t} := by
  change (externalArrival s t >>= fun a => settle a false) = _
  simp [externalArrival,clock,h.held,guard,settle,h.room,h.previous,h.clear,h.source]
  split <;> cases mail <;> simp +ground

/-- With no completion due, the only moving data are DDS phases and
the board time. This equality includes all pins and exception-independent I/O. -/
theorem advanced (b : Spec.Flex.State) (t : Nat) (quiet : Spec.Flex.NoCompletionThrough b t) :
    Spec.Flex.advance b t = {b with lastCycle := t, dds := Vector.ofFn (fun (i : Fin 8) =>
      let d := b.dds[i]
      if b.ena.getLsbD i then
        {d with phase := d.phase + d.ftw * BitVec.ofNat 32 (t-b.lastCycle)}
      else d)} := by
  unfold Spec.Flex.advance
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = indices
  cases indices with
  | nil => rfl
  | cons i rest =>
    cases due : nextDue b with
    | none => simp [List.forIn_cons, due, Id.run]; rfl
    | some n =>
      have later : t < n := by simpa [Spec.Flex.NoCompletionThrough, due] using quiet
      simp [List.forIn_cons, due, later, Id.run]
      rfl

theorem no_dds (b : Spec.Flex.State) (t : Nat) (quiet : Spec.Flex.NoCompletionThrough b t)
    (off : b.ena = 0) :
    Spec.Flex.advance b t = {b with lastCycle := t} := by
  rw [advanced b t quiet]
  congr 1
  ext i
  simp [off]

theorem before {b : Spec.Flex.State} {k : Nat} (q : Spec.Flex.NoCompletionThrough b t)
    (earlier : k ≤ t) : Spec.Flex.NoCompletionThrough b k := by
  unfold Spec.Flex.NoCompletionThrough at *
  cases e : nextDue b <;> simp [e] at * <;> omega

/-- During an armed wait, observation advances the DDS clock but cannot
finish a DAC transfer or append an event. -/
theorem Armed.quiet (h : Armed s arm mail) (t : Nat) :
    let b := s.ext.node.board
    let e := Spec.Flex.advance b t
    e.spi = b.spi ∧ e.cou = b.cou ∧ e.iou = b.iou ∧ e.trace = b.trace ∧
    e.tags = #[] ∧ e.gpio = b.gpio ∧ e.caps = b.caps ∧ e.stampOffset = b.stampOffset := by
  dsimp only
  rw [advanced _ _ (h.idle t)]
  exact ⟨rfl,rfl,rfl,rfl,h.fifo,rfl,rfl,rfl⟩

def waiting (s : Machine) (t : Nat) : Machine :=
  {s with wallClock := t, fetchAt := max t s.fetchAt,
          ext.node.board := Spec.Flex.advance s.ext.node.board t}

private theorem sampling (h : Armed s arm mail) (t : Nat) :
    sampled (waiting s t).ext.node.board = sampled s.ext.node.board := by
  obtain ⟨_,_,_,_,_,pins,caps,_⟩ := h.quiet t
  funext
  simp only [sampled,waiting,pins,caps]

/-- Any number of quiet polls can be inserted before the first wake.
The original arm time, local state, SPI contents and history are retained. -/
theorem Armed.silent (h : Armed s arm mail) (later : s.wallClock ≤ t)
    (none : sampled s.ext.node.board t = 0) (delay : Nat) :
    ∃ u, Spec.Flex.gpioArrival s t delay = some u ∧ Armed u arm mail ∧
      u.wallClock = t ∧ u.pc = s.pc ∧ u.tcsMem = s.tcsMem ∧
      u.ext.node.scratch = s.ext.node.scratch ∧ u.ext.node.scp = s.ext.node.scp ∧
      u.ext.node.board.trace = s.ext.node.board.trace ∧ u.ext.node.board.spi = s.ext.node.board.spi ∧
      sampled u.ext.node.board = sampled s.ext.node.board ∧ u = waiting s t := by
  obtain ⟨spi,_,_,hist,tags,_⟩ := h.quiet t
  have sample := sampling h t
  have done := parked h later
  obtain ⟨a,ha,hu⟩ := Option.bind_eq_some_iff.mp done
  change settle a false = some (waiting s t) at hu
  refine ⟨waiting s t,?_,⟨h.held,h.aligned,h.room,h.previous,h.source,h.clear,tags,?_⟩,
    rfl,rfl,rfl,rfl,rfl,hist,spi,sample,rfl⟩
  · have zero := (congrFun sample t).trans none
    simp [sampled] at zero
    simp [Spec.Flex.gpioArrival,ha,hu,dioMask,zero]
  · intro k
    simpa only [Spec.Flex.NoCompletionThrough,nextDue,waiting,spi] using h.idle k

/-- The closure is over observations, not a bounded retry counter. -/
inductive Listening (start : Machine) : Machine → Prop
  | init : Listening start start
  | poll {u v t d} : Listening start u → u.wallClock ≤ t → sampled start.ext.node.board t = 0 →
      Spec.Flex.gpioArrival u t d = some v → Listening start v

theorem Listening.frame {u : Machine} (path : Listening s u) (h : Armed s arm mail) :
    Armed u arm mail ∧ u.pc = s.pc ∧ u.tcsMem = s.tcsMem ∧
    u.ext.node.scratch = s.ext.node.scratch ∧ u.ext.node.scp = s.ext.node.scp ∧
    u.ext.node.board.trace = s.ext.node.board.trace ∧ u.ext.node.board.spi = s.ext.node.board.spi ∧
    sampled u.ext.node.board = sampled s.ext.node.board := by
  induction path with
  | init => exact ⟨h,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | @poll u v t d _ clock zero observed ih =>
    obtain ⟨ready,pc,mem,scratch,scp,hist,spi,pins⟩ := ih
    obtain ⟨w,hw,ok,_,a,b,c,e,f,g,k,_⟩ := ready.silent clock (by rw [pins];exact zero) d
    rw [observed] at hw
    cases hw
    exact ⟨ok,a.trans pc,b.trans mem,c.trans scratch,e.trans scp,f.trans hist,g.trans spi,k.trans pins⟩

theorem Listening.edge {u : Machine} (path : Listening s u) (h : Armed s arm mail)
    (clock : u.wallClock ≤ t) (ready : arm ≤ t) (edge : sampled s.ext.node.board t ≠ 0)
    (delay : Nat) :
    ∃ v, Spec.Flex.gpioArrival u t delay = some v ∧ v.holdAt = none ∧
      v.wallClock = t+delay ∧ v.pendingResume = false ∧ v.pc = s.pc ∧
      v.ext.node.board.trace = s.ext.node.board.trace ∧
      v.ext.node.board.tags = #[(u.ext.node.board.stampOffset + BitVec.ofNat 24 t,
        sampled s.ext.node.board t)] ∧
      v = {waiting u t with
           holdAt := none, pendingResume := false, wallClock := t+delay,
           fetchAt := t+delay, ext.node.board.tags :=
                             #[(u.ext.node.board.stampOffset + BitVec.ofNat 24 t,
                                sampled s.ext.node.board t)]} := by
  obtain ⟨q,pc,_,_,_,hist,_,pins⟩ := path.frame h
  obtain ⟨_,_,_,tr,tags,_,_,stamp⟩ := q.quiet t
  have sample := (sampling q t).trans pins
  obtain ⟨a,ha,hu⟩ := Option.bind_eq_some_iff.mp (parked q clock)
  change settle a false = some (waiting u t) at hu
  have nonzero : sampled (waiting u t).ext.node.board t ≠ 0 := by rw [sample];exact edge
  simp [sampled] at nonzero
  have bit : u.rsm.getLsbD 7 := by rw [q.source]; cases mail <;> decide
  have fifo : (waiting u t).ext.node.board.tags = #[] := tags
  simp [Spec.Flex.gpioArrival,ha,hu,dioMask,nonzero,fifo,request,
    show (waiting u t).rsm.getLsbD 7 from bit,
    show (waiting u t).resumeMisaligned = false from q.aligned,
    show (waiting u t).holdAt = some arm from q.held,ready]
  exact ⟨pc,tr.trans hist,stamp,by simpa [sampled] using congrFun sample t⟩

theorem Listening.message {u : Machine} (path : Listening s u) (h : Armed s arm)
    (clock : u.wallClock ≤ t) (ready : arm ≤ t) (tag : Storage.FrameTag)
    (fits : tag.val < Spec.Flex.scratchFrames)
    (monitor : s.ext.node.scp.getD 1 0 = 0x80000000 ||| BitVec.ofNat 32 tag.val)
    (hi lo : Word) :
    ∃ v, Spec.Flex.receive u t (BitVec.ofNat 20 tag.val) hi lo = some v ∧
      v.holdAt = none ∧ v.wallClock = t ∧ v.pc = s.pc ∧
      v.ext.node.board.trace = s.ext.node.board.trace ∧
      v.ext.node.scratch = (s.ext.node.scratch.set! (2*tag.val) hi).set! (2*tag.val+1) lo ∧
      v.ext.node.board.tags = #[] ∧ v.resumeMisaligned = false ∧
      v = {u with holdAt := none, fetchAt := t, wallClock := t, pendingResume := false,
                  ext.node.scratch := (u.ext.node.scratch.set! (2*tag.val) hi).set! (2*tag.val+1) lo} := by
  obtain ⟨q,pc,_,scratch,scp,hist,_⟩ := path.frame h
  rw [message_wakes u tag hi lo t arm fits q.held q.aligned q.clear clock ready q.source
    (by rw [scp];exact monitor)]
  exact ⟨_,rfl,rfl,rfl,pc,hist,by simp only [scratch],q.fifo,q.aligned,rfl⟩

/-- With DDS off, silent prefixes only advance the two clocks. -/
theorem Listening.snapshot {u : Machine} (path : Listening s u) (h : Armed s arm)
    (off : s.ext.node.board.ena = 0) (synced : s.ext.node.board.lastCycle = s.wallClock)
    (clock : s.fetchAt = s.wallClock) :
    s.wallClock ≤ u.wallClock ∧
    u = {s with wallClock := u.wallClock, fetchAt := u.wallClock,
                ext.node.board.lastCycle := u.wallClock} := by
  induction path with
  | init =>
    refine ⟨Nat.le_refl _,?_⟩
    exact congrArg (fun p : Nat × Nat => ({s with fetchAt := p.1, ext.node.board.lastCycle := p.2} : Machine))
      (show (s.fetchAt,s.ext.node.board.lastCycle) = (s.wallClock,s.wallClock) by rw [clock,synced])
  | @poll u v t d prev later zero arrived ih =>
    obtain ⟨q,_,_,_,_,_,_,sample⟩ := prev.frame h
    obtain ⟨w,e,_,_,_,_,_,_,_,_,_,eq⟩ := q.silent later (by rw [sample];exact zero) d
    rw [arrived] at e
    cases e
    have disable : u.ext.node.board.ena = 0 := by rw [ih.2];exact off
    have same : u.fetchAt = u.wallClock := congrArg (·.fetchAt) ih.2
    rw [eq]
    unfold waiting
    rw [no_dds _ _ (q.idle _) disable,same,Nat.max_eq_left later]
    refine ⟨Nat.le_trans ih.1 later,?_⟩
    rw [ih.2]

theorem Listening.same_edge {u : Machine} (path : Listening s u) (h : Armed s arm)
    (off : s.ext.node.board.ena = 0) (synced : s.ext.node.board.lastCycle = s.wallClock)
    (clock : s.fetchAt = s.wallClock) (later : u.wallClock ≤ t) (d : Nat) :
    Spec.Flex.gpioArrival u t d = Spec.Flex.gpioArrival s t d := by
  obtain ⟨le,eq⟩ := path.snapshot h off synced clock
  have q := (path.frame h).1
  have disable : u.ext.node.board.ena = 0 := by rw [eq];exact off
  have same : u.fetchAt = u.wallClock := congrArg (·.fetchAt) eq
  obtain ⟨a,ha,xa⟩ := Option.bind_eq_some_iff.mp (parked q later)
  obtain ⟨b,hb,xb⟩ := Option.bind_eq_some_iff.mp (parked h (Nat.le_trans le later))
  change settle a false = some (waiting u t) at xa
  change settle b false = some (waiting s t) at xb
  have w : waiting u t = waiting s t := by
    unfold waiting
    rw [no_dds _ _ (q.idle _) disable,no_dds _ _ (h.idle _) off,same,clock,
      Nat.max_eq_left later,Nat.max_eq_left (Nat.le_trans le later),eq]
  rw [w] at xa
  simp only [Spec.Flex.gpioArrival,ha,hb,bind,Option.bind_some,xa,xb]

end RTMQ.Assembly.FlexSelect
