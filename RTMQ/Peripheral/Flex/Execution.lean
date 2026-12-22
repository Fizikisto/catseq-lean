import RTMQ.Machine.Flex
import RTMQ.Machine.SpecLemmas

namespace RTMQ.Flex.Execution
open RTMQ.Spec RTMQ.Spec.Flex RTMQ.Lowering RTMQ.Lowering.CoreDefs

abbrev Machine := NodeState RTMQ.Spec.Flex.Ext

private theorem below_port {a c : CsrAddr} (port : 0x25 ≤ a) (lo : c < 0x25) :
    (a == c) = false := by
  simp only [beq_eq_false_iff_ne]
  intro h
  subst a
  exact Nat.not_lt_of_ge port lo

/-- Machine commit goes to the physical board at the current issue cycle. -/
theorem board_commit (s : Machine) (a : CsrAddr) (mask v : Word) (port : 0x25 ≤ a) :
    Peripherals.put s a mask v 0 = (BoardIO.put s.toCoreState s.ext.node.board a mask v).map
      (fun board => {s with ext.node.board := board}) := by
  rw [put_resident_node s a mask v port]
  simp (disch := decide) [Peripherals.put, cohPut, below_port port, Option.map_eq_bind]
  cases BoardIO.put s.toCoreState s.ext.node.board a mask v <;> rfl

/-- The instructions used by a direct resident write. All are one issue slot. -/
inductive Slot where
  | select (addr : CsrAddr) (bank : Reg)
  | high (addr : CsrAddr) (bits : BitVec 12)
  | low (addr : CsrAddr) (bits : BitVec 20)
  | masked (addr : CsrAddr) (mask : AmkMask) (src : Reg)

def Slot.addr : Slot → CsrAddr
  | .select a _ | .high a _ | .low a _ | .masked a .. => a

def Slot.instr : Slot → Instr
  | .select a b => .sfs a (.direct b)
  | .high a v => .chi a v
  | .low a v => .clo a v .next
  | .masked a m r => .amk a m (.reg r) .next

private theorem fetch_slot (im : Array Word) (s : Machine) (slot : Slot)
    (size : im.size ≤ ichLimit) (room : s.pc < ichLimit)
    (word : im[s.pc]? = some (encode slot.instr)) :
    fetch im s = stepInstr s slot.instr := by
  simp [fetch, size, room, guard, word, decode_encode]

private theorem bind_post (x : Option α) (f : α → Option β) (P : β → Prop)
    (h : ∀ a, Post (f a) P) : Post (x.bind f) P := by
  intro b hb
  obtain ⟨a, _, hf⟩ := Option.bind_eq_some_iff.mp hb
  exact h a b hf

private theorem ite_post (cond : Prop) [Decidable cond] (x y : Option α) (P : α → Prop)
    (left : cond → Post x P) (right : ¬cond → Post y P) : Post (if cond then x else y) P := by
  split <;> simp_all

private theorem pure_post (v : α) (P : α → Prop) (h : P v) : Post (some v) P := by
  intro _ hv
  cases hv
  exact h

private theorem no_jump_write (s : Machine) (a : CsrAddr) (mask : Option Word) (v : Word)
    (port : 0x25 ≤ a) : Post (writeCsr s a .next mask v 0) (fun p => p.2 = false) := by
  unfold writeCsr
  apply bind_post; intro kind
  apply bind_post; intro
  repeat' first
    | exact pure_post _ _ rfl
    | exact pure_post _ _ (below_port port (by decide))
    | (apply ite_post <;> intro)
    | (apply bind_post; intro)

private theorem slot_no_jump (s : Machine) (slot : Slot) (port : 0x25 ≤ slot.addr) :
    Post (issue s slot.instr) (fun p => p.2 = false) := by
  cases slot with
  | select a b =>
    unfold Slot.instr issue
    apply bind_post; intro
    apply bind_post; intro
    intro p h; cases h; rfl
  | high a v =>
    unfold Slot.instr issue
    repeat' first | exact pure_post _ _ rfl | (apply bind_post; intro)
  | low a v => exact no_jump_write _ _ _ _ port
  | masked a m r =>
    have hn : Instr.amk a m (.reg r) .next ≠ .nop .next := by simp [Instr.nop]
    simp only [Slot.instr, issue, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, ite_false]
    cases m <;> apply bind_post <;> intro mask
    all_goals
      apply bind_post; intro pair
      exact no_jump_write _ _ _ _ port

private theorem slot_progress (s u : Machine) (slot : Slot) (port : 0x25 ≤ slot.addr)
    (room : s.pc + 1 < ichLimit) (h : stepInstr s slot.instr = some u) :
    u.pc = s.pc + 1 ∧ u.wallClock = s.wallClock + 1 := by
  unfold stepInstr stepLocal at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨v,j⟩, issued, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl : j = false := slot_no_jump s slot port _ issued
  have flow : slot.instr.flow = .next := by cases slot <;> rfl
  change Peripherals.settle (finish s v slot.instr false) true = some u at h
  have free : (finish s v slot.instr false).holdAt = none := by simp [finish, flow]
  obtain ⟨out, hout, core, _⟩ := settle_running _ free room (by change s.pc < ichLimit; omega)
  rw [h] at hout
  cases hout
  exact ⟨congrArg CoreState.pc core, (congrArg CoreState.wallClock core).trans (by simp [finish, flow])⟩

/-- A matching resident image has the same result (including failure) as issuing
    the decoded slots. The exit PC must still lie in the Flex ICH partition. -/
theorem fetch_slots (slots : List Slot) (im : Array Word) (s : Machine)
    (image : im.size ≤ ichLimit) (encoded : EncodedAt im s.pc (slots.map Slot.instr))
    (ports : ∀ slot ∈ slots, 0x25 ≤ slot.addr) (room : s.pc + slots.length < ichLimit) :
    Iter (fetch im) slots.length s = runBody s (slots.map Slot.instr) ∧
      ∀ u, Iter (fetch im) slots.length s = some u →
        u.pc = s.pc + slots.length ∧ u.wallClock = s.wallClock + slots.length := by
  induction slots generalizing s with
  | nil =>
    exact ⟨rfl, fun u h => by cases h; exact ⟨rfl,rfl⟩⟩
  | cons slot tail ih =>
    have head := encoded 0 (by simp)
    have port := ports slot (by simp)
    simp only [List.length_cons] at room ⊢
    have room' : s.pc + 1 < ichLimit := by omega
    have hf := fetch_slot im s slot image (by omega) (by simpa using head)
    simp only [Iter, hf, List.map_cons, runBody, List.foldlM_cons]
    cases step : stepInstr s slot.instr with
    | none => simp
    | some v =>
      have ⟨pc, clock⟩ := slot_progress s v slot port room' step
      have code : EncodedAt im v.pc (tail.map Slot.instr) := by
        intro j hj
        have hw := encoded (j+1) (by simpa using hj)
        simpa [pc, Nat.add_assoc, Nat.add_comm 1 j] using hw
      have ⟨run, endAt⟩ := ih v code (fun i h => ports i (by simp [h])) (by omega)
      refine ⟨run, fun u h => ?_⟩
      have ⟨ep, et⟩ := endAt u h
      omega

/-- A packet has one direct bank selection and one final write. A full literal
    occupies an extra issue slot even when its high twelve bits are zero. -/
inductive Payload where
  | full (word : Word)
  | low (word : BitVec 20)
  | masked (mask : AmkMask) (reg : Reg)

structure Packet where
  addr : CsrAddr
  selector : Reg
  payload : Payload

def Packet.slots (p : Packet) : List Slot :=
  .select p.addr p.selector :: (match p.payload with
    | .full w => [.high p.addr (w.extractLsb' 20 12), .low p.addr (w.extractLsb' 0 20)]
    | .low w => [.low p.addr w]
    | .masked mask reg => [.masked p.addr mask reg])

private def spi (lane bank : Nat) (payload : Payload) : Packet :=
  ⟨BitVec.ofNat 8 (0x28 + lane), BitVec.ofNat 8 bank, payload⟩

def packet (caps : FlexCaps) : Write → Packet
  | .cou pin high =>
    let (x,p) := xpFields pin.bit
    ⟨0x25, BitVec.ofNat 8 pin.port, .masked (.xp x p) (if high then 1 else 0)⟩
  | .control lane v => spi lane caps.nSpiSeg (.full (v.zeroExtend 32))
  | .segment lane dest src =>
    spi lane (dest.bank caps.nSpiSeg) (match src with
      | .literal v => .full v | .register r => .masked (.reg 1) r)
  | .start lane bits mosi form =>
    let w := countWord (BitVec.ofNat 10 bits) (BitVec.ofNat 10 mosi)
    spi lane (caps.nSpiSeg + 1) (match form with | .fullWord => .full w | .low20 => .low (w.truncate 20))

private def legalLane (caps : FlexCaps) (lane : Nat) :=
  lane < caps.nSpi ∧ 0x28 + lane < 256 ∧ 0 < caps.nSpiSeg

def Legal (caps : FlexCaps) : Write → Prop
  | .cou p _ => p.port < caps.nCou ∧ p.port < 256
  | .control lane _ => legalLane caps lane ∧ caps.nSpiSeg < 256
  | .segment lane dest _ =>
    legalLane caps lane ∧ dest.bank caps.nSpiSeg < caps.nSpiSeg ∧ dest.bank caps.nSpiSeg < 256
  | .start lane bits mosi _ =>
    legalLane caps lane ∧ caps.nSpiSeg + 1 < 256 ∧ 0 < bits ∧ bits < 1024 ∧
      bits ≤ 32 * caps.nSpiSeg ∧ mosi ≤ bits

theorem packet_encoded (caps : FlexCaps) (op : Write) (ok : Legal caps op) :
    op.instructions caps = .ok ((packet caps op).slots.map Slot.instr) ∧
    0x25 ≤ (packet caps op).addr := by
  have addrBound (n : Nat) (hn : n < 256) (lo : 37 ≤ n) : 0x25 ≤ BitVec.ofNat 8 n := by
    change 37 ≤ n % 256
    rwa [Nat.mod_eq_of_lt hn]
  cases op with
  | cou pin high =>
    obtain ⟨valid, fits⟩ := ok
    simp [Write.instructions, valid, packet, Packet.slots, Slot.instr]
    rw [(direct_bank 37#8 pin.port fits).1]
    rfl
  | control lane value =>
    obtain ⟨⟨hl, ha, hn⟩, fits⟩ := ok
    refine ⟨?_, addrBound _ ha (by omega)⟩
    simp [Write.instructions, spiAddr_valid _ _ hl ha hn, (direct_bank _ _ fits).1,
      packet, spi, Packet.slots, Slot.instr, RTMQ.IR.writeWord]
    rfl
  | segment lane dest src =>
    obtain ⟨⟨hl, ha, hn⟩, valid, fits⟩ := ok
    refine ⟨?_, addrBound _ ha (by omega)⟩
    cases src <;> simp [Write.instructions, spiAddr_valid _ _ hl ha hn, (direct_bank _ _ fits).1,
      valid, packet, spi, Packet.slots, Slot.instr, RTMQ.IR.writeWord, amkWriteSubfile] <;> rfl
  | start lane bits mosi form =>
    obtain ⟨⟨hl, ha, hn⟩, fits, pos, width, capacity, sent⟩ := ok
    refine ⟨?_, addrBound _ ha (by omega)⟩
    cases form <;> simp [Write.instructions, spiAddr_valid _ _ hl ha hn, (direct_bank _ _ fits).1,
      pos, width, capacity, sent, packet, spi, Packet.slots, Slot.instr, RTMQ.IR.writeWord] <;> rfl

/-- Fetch the actual emitter output at any matching ICH address. Successful
    execution advances the PC and the clock by two or three slots. -/
theorem fetch_write (caps : FlexCaps) (op : Write) (ok : Legal caps op) (xs : List Instr)
    (emitted : op.instructions caps = .ok xs) (im : Array Word) (s : Machine)
    (image : im.size ≤ ichLimit) (encoded : EncodedAt im s.pc xs)
    (room : s.pc + xs.length < ichLimit) :
    Iter (fetch im) xs.length s = runBody s xs ∧
      ∀ u, Iter (fetch im) xs.length s = some u →
        u.pc = s.pc + xs.length ∧ u.wallClock = s.wallClock + xs.length := by
  obtain ⟨shape, addr⟩ := packet_encoded caps op ok
  rw [shape] at emitted
  cases emitted
  have ports : ∀ sl ∈ (packet caps op).slots, 0x25 ≤ sl.addr := by
    generalize packet caps op = p at addr ⊢
    obtain ⟨a,b,v⟩ := p
    cases v <;> simp_all [Packet.slots, Slot.addr]
  simpa using fetch_slots _ im s image encoded ports (by simpa using room)

/-- End one running issue slot, including autonomous board events. -/
private def clocked (s v : Machine) : Machine :=
  {v with
    lastIchPc := s.pc, pc := s.pc + 1, wallClock := s.wallClock + 1,
    fetchAt := s.wallClock + 1, holdAt := none}

private def tick (s v : Machine) := Peripherals.settle (clocked s v) true

private theorem slot_finish (s v : Machine) (slot : Slot) :
    Peripherals.settle (finish s v slot.instr false) true = tick s v := by
  have flow : slot.instr.flow = .next := by cases slot <;> rfl
  simp [finish, flow, tick, clocked]

private def selectBank (s : Machine) (a : CsrAddr) (b : Reg) : Machine :=
  {s with
    gloStaged := none, chiStaged := none, cursor := s.cursor.set! a.toNat b,
    selectorReady := s.selectorReady.set! a.toNat (s.wallClock + 1 + subfileReadGap)}

private def stageHigh (s : Machine) (a : CsrAddr) (hi : BitVec 12) : Machine :=
  {s with gloStaged := none, chiStaged := some (a, hi)}

/-- Commit one supplied mask/value pair at the physical pre-commit state.
    A rejected board write (for example, CNT on a busy lane) returns none. -/
def commitResult (s : Machine) (a : CsrAddr) (mask word : Word) : Option Machine := do
  let v := {s with
    gloStaged := none, chiStaged := none,
    csrReady := s.csrReady.set! a.toNat (s.wallClock + 1 + subfileReadGap)}
  let board ← BoardIO.put v.toCoreState v.ext.node.board a mask word
  tick s {v with ext.node.board := board}

private theorem port_commit_eq (s : Machine) (a : CsrAddr) (mask word : Word) (port : 0x25 ≤ a) :
    ((commit {s with gloStaged := none, chiStaged := none} a mask word .subfile 0).bind
      (tick s)) = commitResult s a mask word := by
  have hp := below_port port (c := ptrAddr) (by decide)
  have hs := below_port port (c := stkAddr) (by decide)
  have hr := below_port port (c := rsmAddr) (by decide)
  have he := below_port port (c := excAddr) (by decide)
  simp only [commit, hp, hs, hr, he, Bool.false_eq_true, ite_false, board_commit _ _ _ _ port]
  simp [commitResult, Option.map_eq_bind, Function.comp_def, Option.bind_assoc]

private theorem ready_step (s : Machine) (slot : Slot) (ready : IssueReady s)
    (ok : 0x25 ≤ slot.addr) :
    stepInstr s slot.instr = (issue s slot.instr).bind (fun p => tick s p.1) := by
  cases eqn : issue s slot.instr with
  | none => simp [stepInstr, stepLocal, ready.free, ready.aligned, ready.clock, ready.bound, guard, eqn]
  | some y =>
    obtain ⟨u,j⟩ := y
    obtain rfl : j = false := slot_no_jump s slot ok _ eqn
    exact (step_of_issue ready eqn (by cases slot <;> rfl)).trans (slot_finish ..)

private theorem select_step (s : Machine) (a : CsrAddr) (b : Reg)
    (ready : IssueReady s) (port : 0x25 ≤ a) (kind : csrClass s a = some .subfile)
    (self : Peripherals.selector s.ext a = a) :
    stepInstr s (.sfs a (.direct b)) = tick s (selectBank s a b) := by
  change stepInstr s (Slot.select a b).instr = _
  rw [ready_step s (.select a b) ready port]
  simp [Slot.instr, issue, kind, self, guard, selectBank]

private theorem high_step (s : Machine) (a : CsrAddr) (hi : BitVec 12)
    (ready : IssueReady s) (port : 0x25 ≤ a) (kind : csrClass s a = some .subfile) :
    stepInstr s (.chi a hi) = tick s (stageHigh s a hi) := by
  change stepInstr s (Slot.high a hi).instr = _
  rw [ready_step s (.high a hi) ready port]
  simp (disch := decide) [Slot.instr, issue, kind, guard, below_port port, stageHigh,RTMQ.Spec.stageHigh, Peripherals.stage, BoardIO.stage,
    BitVec.not_lt.mpr (BitVec.le_trans (by decide : 0x16#8 ≤ 0x25) port)]

private theorem low_step (s : Machine) (a : CsrAddr) (lo : BitVec 20) (hi : BitVec 12)
    (ready : IssueReady s) (port : 0x25 ≤ a) (kind : csrClass s a = some .subfile)
    (staged : (match s.chiStaged with
      | some (dest, v) => if dest == a then v else retainedHigh s a | none => retainedHigh s a) = hi) :
    stepInstr s (.clo a lo .next) = commitResult s a (-1) (hi ++ lo) := by
  change stepInstr s (Slot.low a lo).instr = _
  rw [ready_step s (.low a lo) ready port, ← port_commit_eq _ _ _ _ port]
  have hk : csrClass {s with gloStaged := none, chiStaged := none} a = some .subfile := kind
  have ne : a ≠ 3#8 := beq_eq_false_iff_ne.mp (below_port port (by decide))
  have nonzero : a ≠ 0#8 := beq_eq_false_iff_ne.mp (below_port port (by decide))
  simp only [beq_iff_eq] at staged
  simp [Slot.instr, issue, writeCsr, hk, nonzero, ne, guard, Option.bind_assoc]
  cases choice : s.chiStaged with
  | none => simp [choice] at staged ⊢; rw [← staged]
  | some pair => obtain ⟨dest, v⟩ := pair; simp [choice] at staged ⊢; rw [staged]

private def maskValue (s : Machine) : AmkMask → Option Word
  | .xp x p => some (x.zeroExtend 32 <<< (2 * p.toNat))
  | .reg r => readTcs s.toCoreState r

private theorem masked_step (s : Machine) (a : CsrAddr) (m : AmkMask) (r : Reg)
    (ready : IssueReady s) (port : 0x25 ≤ a) (kind : csrClass s a = some .subfile)
    (mask value old : Word) (hm : maskValue s m = some mask) (nz : mask ≠ 0)
    (read : readTcs s.toCoreState r = some value)
    (before : csrValue {s with gloStaged := none, chiStaged := none} a false = some old) :
    stepInstr s (.amk a m (.reg r) .next) = commitResult s a mask (masked old mask value) := by
  change stepInstr s (Slot.masked a m r).instr = _
  rw [ready_step s (.masked a m r) ready port, ← port_commit_eq _ _ _ _ port]
  have hk : csrClass {s with gloStaged := none, chiStaged := none} a = some .subfile := kind
  have ne : a ≠ 3#8 := beq_eq_false_iff_ne.mp (below_port port (by decide))
  have nonzero : a ≠ 0#8 := beq_eq_false_iff_ne.mp (below_port port (by decide))
  change _ ≠ 0#32 at nz
  have notNop : Instr.amk a m (.reg r) .next ≠ .nop .next := by simp [Instr.nop]
  simp only [Slot.instr, issue, beq_eq_false_iff_ne.mpr notNop, Bool.false_eq_true, ite_false]
  cases m with
  | xp x p =>
    cases hm
    change ¬ (x.zeroExtend 32 <<< (2*p.toNat)) = 0#32 at nz
    simp [read, writeCsr, hk, before, nonzero, ne, guard, xpVal]
    simp [nz, Option.bind_assoc]
  | reg maskReg =>
    change readTcs _ maskReg = some mask at hm
    simp [hm, read, writeCsr, hk, before, nonzero, ne, guard]
    simp [nz, Option.bind_assoc]

/-- The pre-commit part of a packet, evaluated with peripheral time advancement
    only. No instruction fetch or RT-Core execution enters this calculation. -/
def Packet.selected (p : Packet) (s : Machine) := tick s (selectBank s p.addr p.selector)

def Packet.prepared (p : Packet) (s : Machine) : Option Machine := do
  let v ← p.selected s
  match p.payload with
  | .full w => tick v (stageHigh v p.addr (w.extractLsb' 20 12))
  | _ => return v

private theorem tick_core {s v u : Machine} (room : s.pc + 1 < ichLimit)
    (doneTick : tick s v = some u) :
    u.toCoreState = {v.toCoreState with
      lastIchPc := s.pc, pc := s.pc + 1, wallClock := s.wallClock + 1, fetchAt := s.wallClock + 1,
      holdAt := none, pendingResume := u.pendingResume, resumeMisaligned := u.resumeMisaligned, excFlags := u.excFlags} ∧
    u.ext.node.board = advance v.ext.node.board (s.wallClock + 1) := by
  unfold tick at doneTick
  obtain ⟨out, ho, hc, hb⟩ := settle_running (clocked s v) rfl room (by change s.pc < ichLimit; omega)
  rw [doneTick] at ho
  cases ho
  exact ⟨hc, hb⟩

private theorem coreBank (s : Machine) (a : CsrAddr) (b : Reg) :
    bank (selectBank s a b).toCoreState a = b.toNat := by
  simp [bank, selectBank, Vector.getD, show a.toNat < 256 from a.isLt]

/-- Selection survives autonomous events at the issue boundary. -/
theorem selected_state (p : Packet) (s v : Machine) (room : s.pc + 1 < ichLimit)
    (h : p.selected s = some v) :
    bank v.toCoreState p.addr = p.selector.toNat ∧ v.chiStaged = none ∧
    v.pc = s.pc + 1 ∧ v.wallClock = s.wallClock + 1 ∧
    v.ext.node.board = advance s.ext.node.board (s.wallClock + 1) := by
  obtain ⟨core, board⟩ := tick_core room h
  exact ⟨(congrArg (fun c => bank c p.addr) core).trans (coreBank ..),
    congrArg CoreState.chiStaged core, congrArg CoreState.pc core,
    congrArg CoreState.wallClock core, board⟩

/-- Issue checks at a physical slot boundary. Enabled asynchronous wakeups may
    invalidate the alignment for the next slot. -/
def CanIssue (s : Machine) (a : CsrAddr) := IssueReady s ∧ csrClass s a = some .subfile

/-- Values consumed by the final board write. Literal payloads do not read the
    board latch. Masked writes use the register file and non-triggering latch
    read at commit time, including window translation and scoreboard checks. -/
inductive Operands (s : Machine) (a : CsrAddr) : Payload → Word → Word → Prop where
  | full (v : Word) : Operands s a (.full v) (-1) v
  | low (v : BitVec 20) : Operands s a (.low v) (-1) (0#12 ++ v)
  | masked (m r mask value old) (hm : maskValue s m = some mask) (nz : mask ≠ 0)
      (read : readTcs s.toCoreState r = some value)
      (before : csrValue {s with gloStaged := none, chiStaged := none} a false = some old) :
      Operands s a (.masked m r) mask (RTMQ.Spec.masked old mask value)

/-- A segment AMK uses the all-ones constant register as its mask, so a
    ready source register replaces the entire segment, regardless of its latch. -/
theorem segment_register_operands (s : Machine) (a : CsrAddr) (r : Reg) (val old : Word)
    (ones : readTcs s.toCoreState 1 = some (-1))
    (src : readTcs s.toCoreState r = some val)
    (latch : csrValue {s with gloStaged := none, chiStaged := none} a false = some old) :
    Operands s a (.masked (.reg 1) r) (-1) val := by
  have full : masked old (-1) val = val := by unfold masked; bv_decide
  exact full ▸ Operands.masked (.reg 1) r (-1) val old ones (by decide) src latch

theorem packet_commit (p : Packet) (s v u : Machine) (port : 0x25 ≤ p.addr)
    (room : s.pc + p.slots.length < ichLimit)
    (entry : CanIssue s p.addr) (self : Peripherals.selector s.ext p.addr = p.addr)
    (selects : p.selected s = some v) (selectedReady : CanIssue v p.addr)
    (prepares : p.prepared s = some u) (commitReady : CanIssue u p.addr)
    (mask value : Word) (data : Operands u p.addr p.payload mask value) :
    runBody s (p.slots.map Slot.instr) = commitResult u p.addr mask value ∧
    bank u.toCoreState p.addr = p.selector.toNat ∧
    u.pc + 1 = s.pc + p.slots.length ∧
    u.wallClock + 1 = s.wallClock + p.slots.length := by
  obtain ⟨a,b,payload⟩ := p
  have firstRoom : s.pc + 1 < ichLimit := by cases payload <;> simp_all [Packet.slots] <;> omega
  have ⟨bank₁, clear, pc₁, time₁, _⟩ := selected_state _ _ _ firstRoom selects
  have step₁ := (select_step s a b entry.1 port entry.2 self).trans selects
  change Operands u a payload mask value at data
  cases data with
  | low lo =>
    simp [Packet.prepared, selects] at prepares
    subst u
    have step₂ := low_step v a lo 0 commitReady.1 port commitReady.2 (by
      simp (disch := decide) [clear,retainedHigh,Peripherals.high,BoardIO.high,below_port port])
    exact ⟨by simpa [Packet.slots, Slot.instr, runBody, step₁] using step₂,
      bank₁, by simp [Packet.slots, pc₁, Nat.add_assoc], by simp [Packet.slots, time₁, Nat.add_assoc]⟩
  | masked m r mask value old hm nz read before =>
    simp [Packet.prepared, selects] at prepares
    subst u
    have step₂ := masked_step v a m r commitReady.1 port commitReady.2 mask value old hm nz read before
    exact ⟨by simpa [Packet.slots, Slot.instr, runBody, step₁] using step₂,
      bank₁, by simp [Packet.slots, pc₁, Nat.add_assoc], by simp [Packet.slots, time₁, Nat.add_assoc]⟩
  | full =>
    simp only [Packet.prepared, selects, Option.bind_some, Option.bind_eq_bind] at prepares
    have room₂ : v.pc + 1 < ichLimit := by simp [Packet.slots] at room; omega
    obtain ⟨core, _⟩ := tick_core room₂ prepares
    have staged := congrArg CoreState.chiStaged core
    have bank₂ := congrArg (fun c => bank c a) core
    have pc₂ : u.pc = v.pc + 1 := congrArg CoreState.pc core
    have time₂ := congrArg CoreState.wallClock core
    have step₂ := (high_step v a _ selectedReady.1 port selectedReady.2).trans prepares
    have step₃ := low_step u a (value.extractLsb' 0 20) (value.extractLsb' 20 12) commitReady.1 port
      commitReady.2 (by change u.chiStaged = some (a, _) at staged; simp [staged])
    have parts : value.extractLsb' 20 12 ++ value.extractLsb' 0 20 = value := by bv_decide
    rw [parts] at step₃
    exact ⟨by simpa [Packet.slots, Slot.instr, runBody, step₁, step₂] using step₃,
      bank₂.trans bank₁, by simp [Packet.slots, pc₂, pc₁, Nat.add_assoc], by change u.wallClock = v.wallClock + 1 at time₂; simp [Packet.slots, time₂, time₁, Nat.add_assoc]⟩

private theorem tick_exists (s v : Machine) (room : s.pc + 1 < ichLimit) :
    ∃ u, tick s v = some u := by
  obtain ⟨u, h, _⟩ := settle_running (clocked s v) rfl room (by change s.pc < ichLimit; omega)
  exact ⟨u,h⟩

theorem preparation_exists (p : Packet) (s : Machine) (room : s.pc + p.slots.length < ichLimit) :
    ∃ v u, p.selected s = some v ∧ p.prepared s = some u := by
  obtain ⟨a,b,payload⟩ := p
  have room₁ : s.pc + 1 < ichLimit := by cases payload <;> simp_all [Packet.slots] <;> omega
  obtain ⟨v, h⟩ := tick_exists s (selectBank s a b) room₁
  refine ⟨v, ?_⟩
  cases payload with
  | full w =>
    obtain ⟨core, _⟩ := tick_core room₁ h
    have pc : v.pc = s.pc + 1 := congrArg CoreState.pc core
    have room₂ : v.pc + 1 < ichLimit := by simp [Packet.slots] at room; omega
    obtain ⟨u, hu⟩ := tick_exists v (stageHigh v a (w.extractLsb' 20 12)) room₂
    exact ⟨u, h, by simpa [Packet.prepared, Packet.selected, h] using hu⟩
  | low | masked => exact ⟨v,h,by simp [Packet.prepared, Packet.selected, h]⟩

/-- The reference calculation inspects only elapsed physical slots, caller
    register readiness and the peripheral write latch. -/
structure Window (p : Packet) (s : Machine) : Prop where
  entry : CanIssue s p.addr
  selector : Peripherals.selector s.ext p.addr = p.addr
  afterSelect : ∀ v, p.selected s = some v → CanIssue v p.addr
  beforeCommit : ∀ u, p.prepared s = some u → CanIssue u p.addr

/-- Exact image-to-board reduction, for any starting PC and board state. The
    right hand side performs a single BoardIO write and advances peripheral time.
    A busy lane or invalid board operand propagates failure. -/
theorem fetch_write_commit (caps : FlexCaps) (op : Write) (ok : Legal caps op) (xs : List Instr)
    (emitted : op.instructions caps = .ok xs) (im : Array Word) (s : Machine)
    (image : im.size ≤ ichLimit) (encoded : EncodedAt im s.pc xs) (room : s.pc + xs.length < ichLimit)
    (window : Window (packet caps op) s) (mask value : Word)
    (operands : ∀ u, (packet caps op).prepared s = some u →
      Operands u (packet caps op).addr (packet caps op).payload mask value) :
    ∃ u, (packet caps op).prepared s = some u ∧
      bank u.toCoreState (packet caps op).addr = (packet caps op).selector.toNat ∧
      u.pc + 1 = s.pc + xs.length ∧
      u.wallClock + 1 = s.wallClock + xs.length ∧
      Iter (fetch im) xs.length s = commitResult u (packet caps op).addr mask value := by
  obtain ⟨raw,_⟩ := fetch_write caps op ok xs emitted im s image encoded room
  obtain ⟨shape, port⟩ := packet_encoded caps op ok
  rw [shape] at emitted
  cases emitted
  simp only [List.length_map] at raw room ⊢
  obtain ⟨v,u,hv,hu⟩ := preparation_exists _ s room
  obtain ⟨result, bank, pc, time⟩ := packet_commit _ s v u port room window.entry window.selector hv
    (window.afterSelect v hv) hu (window.beforeCommit u hu) mask value (operands u hu)
  exact ⟨u,hu,bank,pc,time,raw.trans result⟩

/-- On a successful write, observe the precise board returned by the PR 1
    equations, advanced through one more physical clock. -/
theorem commit_success (s : Machine) (a : CsrAddr) (mask value : Word) (board : State)
    (room : s.pc + 1 < ichLimit)
    (write : BoardIO.put s.toCoreState s.ext.node.board a mask value = some board) :
    ∃ out, commitResult s a mask value = some out ∧
      out.ext.node.board = advance board (s.wallClock + 1) ∧
      out.pc = s.pc + 1 ∧ out.wallClock = s.wallClock + 1 := by
  let next : Machine := {s with
    gloStaged := none, chiStaged := none,
    csrReady := s.csrReady.set! a.toNat (s.wallClock + 1 + subfileReadGap),
    ext.node.board := board}
  obtain ⟨out, doneTick⟩ := tick_exists s next room
  obtain ⟨core, hb⟩ := tick_core room doneTick
  refine ⟨out, ?_, hb, congrArg CoreState.pc core, congrArg CoreState.wallClock core⟩
  change ((BoardIO.put s.toCoreState s.ext.node.board a mask value).bind _) = _
  rw [write]
  exact doneTick

theorem commit_observation (s : Machine) (a : CsrAddr) (mask value : Word)
    (room : s.pc + 1 < ichLimit) :
    (commitResult s a mask value).map (·.ext.node.board) =
      (BoardIO.put s.toCoreState s.ext.node.board a mask value).map
        (fun board => advance board (s.wallClock + 1)) := by
  cases written : BoardIO.put s.toCoreState s.ext.node.board a mask value with
  | none =>
    change (((BoardIO.put s.toCoreState s.ext.node.board a mask value).bind _).map _) = none
    rw [written]; rfl
  | some board =>
    obtain ⟨out, h, state, _⟩ := commit_success s a mask value board room written
    simp [h,state]

/-- A resident image slice, at an arbitrary issuing PC. -/
structure Placement (op : Write) (im : Array Word) (s : Machine) where
  words : List Instr
  legal : Legal s.ext.node.board.caps op
  emitted : op.instructions s.ext.node.board.caps = .ok words
  size : im.size ≤ ichLimit
  encoded : EncodedAt im s.pc words
  room : s.pc + words.length < ichLimit

/-- Exact image footprint: selector plus commit, with an intervening CHI for
    CTL, literal segments and full-word CNT. -/
theorem Placement.length {op im s} (atPC : Placement op im s) :
    atPC.words.length = match op with
      | .control .. | .segment _ _ (.literal _) | .start _ _ _ .fullWord => 3
      | .cou .. | .segment _ _ (.register _) | .start _ _ _ .low20 => 2 := by
  have eq := (packet_encoded _ _ atPC.legal).1.symm.trans atPC.emitted
  have words := Except.ok.inj eq
  rw [← words,List.length_map]
  cases op with
  | cou | control => rfl
  | segment _ _ src => cases src <;> rfl
  | start _ _ _ form => cases form <;> rfl

/-- Architectural board observation, including failures and concurrent lane
    completions. Neither operand availability nor the window premises require
    executing the generated instructions. -/
theorem observe_write (op : Write) (im : Array Word) (s : Machine) (atPC : Placement op im s)
    (p : Packet) (hp : p = packet s.ext.node.board.caps op) (window : Window p s)
    (mask value : Word) (operands : ∀ u, p.prepared s = some u →
      Operands u p.addr p.payload mask value) :
    ∃ u, p.prepared s = some u ∧ bank u.toCoreState p.addr = p.selector.toNat ∧
      u.wallClock + 1 = s.wallClock + atPC.words.length ∧
      (Iter (fetch im) atPC.words.length s).map (·.ext.node.board) =
        (BoardIO.put u.toCoreState u.ext.node.board p.addr mask value).map
          (fun board => advance board (s.wallClock + atPC.words.length)) := by
  subst p
  obtain ⟨u,hu,bank,pc,time,h⟩ := fetch_write_commit _ op atPC.legal _ atPC.emitted im s atPC.size
    atPC.encoded atPC.room window mask value operands
  refine ⟨u,hu,bank,time,?_⟩
  rw [h, commit_observation _ _ _ _ (pc ▸ atPC.room), time]

/-- A segment write really reaches the selected lane and segment. Its last
    tick can complete a transfer on an active lane. When no SPI completion
    falls in that tick, the readback is also the final fetch observation. -/
theorem fetch_segment (im : Array Word) (s : Machine) (lane : Nat) (dest : Segment) (src : Source)
    (atPC : Placement (.segment lane dest src) im s)
    (p : Packet) (hp : p = packet s.ext.node.board.caps (.segment lane dest src))
    (window : Window p s) (mask value : Word)
    (operands : ∀ u, p.prepared s = some u → Operands u p.addr p.payload mask value)
    (layout : ∀ u, p.prepared s = some u →
      WellSized u.ext.node.board ∧ u.ext.node.board.caps = s.ext.node.board.caps) :
    ∃ u before written after out, p.prepared s = some u ∧
      u.ext.node.board.spi[lane]? = some before ∧
      Iter (fetch im) atPC.words.length s = some out ∧
      out.pc = s.pc + atPC.words.length ∧ out.wallClock = s.wallClock + atPC.words.length ∧
      out.ext.node.board = advance written out.wallClock ∧
      written.spi[lane]? = some after ∧ after.segments[dest.bank s.ext.node.board.caps.nSpiSeg]? = some value ∧
      after.cnt = before.cnt ∧ after.active = before.active ∧ written.trace = u.ext.node.board.trace ∧
      (NoCompletionThrough written out.wallClock →
        out.ext.node.board.spi[lane]? = some after ∧ out.ext.node.board.trace = written.trace) := by
  subst p
  let caps := s.ext.node.board.caps
  let p := packet caps (.segment lane dest src)
  have ok := atPC.legal
  change legalLane caps lane ∧ dest.bank caps.nSpiSeg < caps.nSpiSeg ∧ dest.bank caps.nSpiSeg < 256 at ok
  obtain ⟨u, hu, selectedBank, pc, time, run⟩ := fetch_write_commit _ _ atPC.legal _ atPC.emitted im s
    atPC.size atPC.encoded atPC.room window mask value operands
  obtain ⟨sized,hcaps⟩ := layout u hu
  have addr : p.addr.toNat = 0x28 + lane := Nat.mod_eq_of_lt ok.1.2.1
  have index : p.addr.toNat - 0x28 = lane := by omega
  have sel : bank u.toCoreState p.addr = dest.bank caps.nSpiSeg :=
    selectedBank.trans (Nat.mod_eq_of_lt ok.2.2)
  have existsLane : lane < u.ext.node.board.spi.size := by rw [sized.spi,hcaps]; exact ok.1.1
  have hl := Array.getElem?_eq_getElem existsLane
  have hl' : u.ext.node.board.spi[p.addr.toNat - 0x28]? = some u.ext.node.board.spi[lane] := by simpa only [index] using hl
  obtain ⟨written,after, write, readback, seg, cnt, active, trace⟩ :=
    segment_readback u.toCoreState u.ext.node.board sized p.addr
      (by change 40 ≤ p.addr.toNat; omega) mask value _ hl' (by rw [sel,hcaps]; exact ok.2.1)
  obtain ⟨out, finish, board, endPC, endTime⟩ := commit_success u p.addr mask value written (pc ▸ atPC.room) write
  rw [index] at readback
  refine ⟨u,_,written,after,out,hu,hl,run.trans finish,endPC.trans pc,endTime.trans time,?_,
    readback,sel ▸ seg,cnt,active,trace,?_⟩
  · rwa [endTime]
  · intro quiet
    rw [endTime] at quiet
    obtain ⟨spiEq,_,_,traceEq⟩ := advance_quiet _ _ quiet
    rw [board,spiEq,traceEq]
    exact ⟨readback,rfl⟩

/-- Both CNT encodings launch the top segment on an idle lane. The deadline
    and launch event use the commit clock, one slot before the exit clock. -/
theorem fetch_start (im : Array Word) (s : Machine) (lane bits mosi : Nat) (form : CountForm)
    (atPC : Placement (.start lane bits mosi form) im s)
    (p : Packet) (hp : p = packet s.ext.node.board.caps (.start lane bits mosi form))
    (window : Window p s) (frame : Word)
    (idle : ∀ u, p.prepared s = some u → u.ext.node.board.caps = s.ext.node.board.caps ∧
      ∃ spiLane, u.ext.node.board.spi[lane]? = some spiLane ∧ spiLane.active = none ∧
        spiLane.segments[u.ext.node.board.caps.nSpiSeg - 1]? = some frame) :
    ∃ u spiLane out, p.prepared s = some u ∧ u.ext.node.board.spi[lane]? = some spiLane ∧
      Iter (fetch im) atPC.words.length s = some out ∧
      out.pc = s.pc + atPC.words.length ∧ out.wallClock = s.wallClock + atPC.words.length ∧
      u.wallClock + 1 = out.wallClock ∧
      out.ext.node.board = advance {u.ext.node.board with
        spi := u.ext.node.board.spi.set! lane {spiLane with
          cnt := countWord (BitVec.ofNat 10 bits) (BitVec.ofNat 10 mosi) &&& 0xfffff
          active := some ⟨u.wallClock + bits * 2 * ((spiLane.ctl &&& 0xfff).toNat + 1), frame, bits⟩}
        trace := u.ext.node.board.trace.push (u.wallClock, .launch lane frame bits)} out.wallClock := by
  subst p
  let caps := s.ext.node.board.caps
  let p := packet caps (.start lane bits mosi form)
  let w := countWord (BitVec.ofNat 10 bits) (BitVec.ofNat 10 mosi)
  obtain ⟨laneOk, bankFits, pos, width, fits, sent⟩ := atPC.legal
  have trunc : 0#12 ++ w.truncate 20 = w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append]
    simp [w,countWord]
    omega
  have operands (u : Machine) : Operands u p.addr p.payload (-1) w := by
    cases form with
    | fullWord => exact .full _
    | low20 => exact trunc ▸ (Operands.low (s := u) (a := p.addr) (w.truncate 20))
  obtain ⟨u, hu, selectedBank, pc, time, run⟩ := fetch_write_commit _ _ atPC.legal _ atPC.emitted im s
    atPC.size atPC.encoded atPC.room window (-1) w (fun u _ => operands u)
  obtain ⟨hcaps, spiLane, hl, free, top⟩ := idle u hu
  have addr : p.addr.toNat = 0x28 + lane := Nat.mod_eq_of_lt laneOk.2.1
  have index : p.addr.toNat - 0x28 = lane := by omega
  have sel : bank u.toCoreState p.addr = u.ext.node.board.caps.nSpiSeg + 1 := by
    rw [hcaps]
    exact selectedBank.trans (Nat.mod_eq_of_lt bankFits)
  obtain ⟨lo,hi⟩ := countWord_nat_fields bits mosi width sent
  have written := put_count u.toCoreState u.ext.node.board p.addr (-1) w (by change 40 ≤ p.addr.toNat; omega)
    spiLane (by rwa [index]) sel free (by rw [hcaps]; exact laneOk.2.2) frame top bits lo pos
    (by rw [hi]; exact sent) (by rw [hcaps, Nat.mul_comm]; exact fits)
  rw [index] at written
  obtain ⟨out,finish,board,endPC,endTime⟩ := commit_success u p.addr (-1) w _ (pc ▸ atPC.room) written
  exact ⟨u, spiLane, out, hu, hl, run.trans finish, endPC.trans pc, endTime.trans time, endTime.symm,
    endTime ▸ board⟩

/-- The emitted CTL write replaces the selected lane's low 18 control bits.
    Peripheral advancement is kept even when the board is busy. -/
theorem fetch_control (im : Array Word) (s : Machine) (lane : Nat) (v : BitVec 18)
    (atPC : Placement (.control lane v) im s)
    (p : Packet) (hp : p = packet s.ext.node.board.caps (.control lane v)) (window : Window p s)
    (layout : ∀ u, p.prepared s = some u → u.ext.node.board.caps = s.ext.node.board.caps ∧
      ∃ spiLane, u.ext.node.board.spi[lane]? = some spiLane) :
    ∃ u spiLane, p.prepared s = some u ∧ u.ext.node.board.spi[lane]? = some spiLane ∧
      (Iter (fetch im) atPC.words.length s).map (·.ext.node.board) = some
        (advance {u.ext.node.board with
          spi := u.ext.node.board.spi.set! lane
            {spiLane with ctl := v.zeroExtend 32 &&& 0x3ffff}} (s.wallClock + atPC.words.length)) := by
  subst p
  let p := packet s.ext.node.board.caps (.control lane v)
  obtain ⟨laneOk, fits⟩ := atPC.legal
  obtain ⟨u,hu,bank,_,run⟩ := observe_write _ im s atPC p rfl window (-1) (v.zeroExtend 32)
    (fun _ _ => .full _)
  obtain ⟨caps,spiLane,hl⟩ := layout u hu
  have addr : p.addr.toNat = 0x28 + lane := Nat.mod_eq_of_lt laneOk.2.1
  have index : p.addr.toNat - 0x28 = lane := by omega
  have written := put_control u.toCoreState u.ext.node.board p.addr (-1) (v.zeroExtend 32)
    (by change 40 ≤ p.addr.toNat; omega) spiLane (by rwa [index])
    (by rw [caps]; exact bank.trans (Nat.mod_eq_of_lt fits))
  rw [written, index] at run
  exact ⟨u,spiLane,hu,hl,run⟩

/-- At a COU commit, only the selected output bit changes. The latch read
    and the constant-register scoreboard are checked at the physical slot. -/
theorem fetch_cou (im : Array Word) (s : Machine) (pin : Pin) (high : Bool)
    (atPC : Placement (.cou pin high) im s)
    (p : Packet) (hp : p = packet s.ext.node.board.caps (.cou pin high)) (window : Window p s)
    (old : Word)
    (latch : ∀ u, p.prepared s = some u → WellSized u.ext.node.board ∧
      pin.port < u.ext.node.board.caps.nCou ∧ u.ext.node.board.cou[pin.port]? = some old ∧
      csrValue {u with gloStaged := none, chiStaged := none} 0x25 false = some old ∧
      readTcs u.toCoreState (if high then 1 else 0) = some (if high then -1 else 0)) :
    let mask := (1 : Word) <<< pin.bit.val
    let word := masked old mask (if high then -1 else 0)
    ∃ u written, p.prepared s = some u ∧
      (Iter (fetch im) atPC.words.length s).map (·.ext.node.board) =
        some (advance written (s.wallClock + atPC.words.length)) ∧
      written.cou[pin.port]? = some word ∧ written.iou = u.ext.node.board.iou ∧
      (∀ i, i ≠ pin.port → written.cou[i]? = u.ext.node.board.cou[i]?) ∧
      word &&& ~~~mask = old &&& ~~~mask ∧ word &&& mask = (if high then -1 else 0) &&& mask := by
  dsimp only
  subst p
  let p := packet s.ext.node.board.caps (.cou pin high)
  let mask := (1 : Word) <<< pin.bit.val
  let value : Word := if high then -1 else 0
  have nz : mask ≠ 0 := by
    have bit := pin.bit.isLt
    intro h
    have hb := congrArg (fun w : Word => w.getLsbD pin.bit.val) h
    simp [mask, bit] at hb
  have inputs (u : Machine) (hu : p.prepared s = some u) :
      Operands u p.addr p.payload mask (masked old mask value) := by
    obtain ⟨_,_,_,readOld,readReg⟩ := latch u hu
    exact .masked _ _ _ _ _ (congrArg some (xpFields_mask pin.bit)) nz readReg readOld
  obtain ⟨u,hu,bank,_,run⟩ := observe_write _ im s atPC p rfl window mask _ inputs
  obtain ⟨sz,valid,arr,_,_⟩ := latch u hu
  obtain ⟨w, put, readback, iou, other, kept, bit⟩ := cou_readback u.toCoreState u.ext.node.board sz
    pin (bank.trans (Nat.mod_eq_of_lt atPC.legal.2)) valid value
  have arrOld := Option.some.inj ((Array.getElem?_eq_getElem (sz.cou ▸ valid)).symm.trans arr)
  rw [arrOld] at put readback kept bit
  change ((Iter (fetch im) atPC.words.length s).map _) = (BoardIO.put _ _ 0x25 mask _).map _ at run
  rw [put] at run
  exact ⟨u,w,hu,run,readback,iou,other,kept,bit⟩

end RTMQ.Flex.Execution
