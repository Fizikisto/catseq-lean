import RTMQ.Peripheral.Dac20
import RTMQ.Assembly.Communication
import RTMQ.Peripheral.Flex.Code
import RTMQ.Peripheral.Flex.Execution

namespace RTMQ.DA8
open RTMQ.Spec RTMQ.Assembly
open RTMQ.Flex (Write CountForm)

abbrev Channel := Fin 16

-- Connector positions in SPI lane order on the DA8-AA1-G8 assembly.
private def rstPins : Vector Nat 16 :=
  #v[0x41,0x51,0x71,0x81,0xa1,0xb1,0x4e,0x5e,0x7e,0x8e,0xae,0xbe,0x61,0x6e,0x91,0x9e]
private def clrPins : Vector Nat 16 :=
  #v[0x42,0x52,0x72,0x82,0xa2,0xb2,0x4d,0x5d,0x7d,0x8d,0xad,0xbd,0x62,0x6d,0x92,0x9d]
private def ldacPins : Vector Nat 16 :=
  #v[0x43,0x53,0x73,0x83,0xa3,0xb3,0x4c,0x5c,0x7c,0x8c,0xac,0xbc,0x63,0x6c,0x93,0x9c]

private def pin (pos : Nat) : Spec.Flex.Pin := ⟨pos / 32, ⟨pos % 32, by omega⟩⟩

def ldacPin (ch : Channel) : Spec.Flex.Pin := pin ldacPins[ch]

/-- COU mask for the selected channels routed to one physical output bank. -/
def ldacMask (bank : Fin 6) (channels : List Channel) : Word :=
  channels.foldl (init := 0) fun mask ch =>
    let p := ldacPin ch
    if p.port == bank.val then mask ||| (1 <<< p.bit.val) else mask

def spiControl : BitVec 18 := 0x2d004
def frameBits := 24

theorem transfer_clocks :
    frameBits * 2 * ((spiControl &&& 0xfff).toNat + 1) = 240 := by decide

inductive FrameSource where
  | literal (frame : BitVec 24)
  /-- The caller provides a ready register with the complete left-aligned word. -/
  | register (reg : Reg)

def FrameSource.segment : FrameSource → RTMQ.Flex.Source
  | .literal f => .literal (AD5791.msbWord f)
  | .register r => .register r

private def write (op : IR.BoardOp (.flex Spec.Flex.installed)) := Flex.emit Spec.Flex.installed op

private def transfer (ch : Channel) (src : FrameSource) (cnt : CountForm) : Code Unit := do
  write (.segment ch.val .top src.segment)
  write (.start ch.val frameBits frameBits cnt)

/-- Stage a frame and start the idle lane. Runtime CNT uses SFS; CLO. -/
def load (ch : Channel) (src : FrameSource) : Code Unit := transfer ch src .low20

theorem load_sequence (ch : Channel) (src : FrameSource) :
    load ch src = (do
      Flex.emit Spec.Flex.installed (.segment ch.val .top src.segment)
      Flex.emit Spec.Flex.installed (.start ch.val 24 24 .low20)) := rfl

open RTMQ.Flex.Execution RTMQ.Lowering RTMQ.Lowering.CoreDefs in
/-- The register path of a DA8 load writes the complete caller word to segment
    3, before CNT launches the transfer. PR #10 accounts for the final tick,
    including concurrent completions. -/
theorem fetch_register_segment (im : Array Word) (s : Machine) (ch : Channel) (r : Reg)
    (caps : s.ext.node.board.caps = Spec.Flex.installed)
    (atPC : Placement (.segment ch.val .top (FrameSource.register r).segment) im s)
    (p : Packet) (hp : p = packet s.ext.node.board.caps (.segment ch.val .top (.register r)))
    (window : Window p s) (word : Word)
    (ready : ∀ u, p.prepared s = some u →
      readTcs u.toCoreState 1 = some (-1) ∧ readTcs u.toCoreState r = some word ∧
      ∃ old, csrValue {u with gloStaged := none, chiStaged := none} p.addr false = some old)
    (layout : ∀ u, p.prepared s = some u →
      RTMQ.Flex.WellSized u.ext.node.board ∧ u.ext.node.board.caps = s.ext.node.board.caps) :
    ∃ (out : Machine) (written : Spec.Flex.State) (lane : Spec.Flex.Spi), Iter (Spec.Flex.fetch im) 2 s = some out ∧
      written.spi[ch.val]? = some lane ∧ lane.segments[3]? = some word ∧
      out.ext.node.board = Spec.Flex.advance written out.wallClock := by
  have operands (u : Machine) (h : p.prepared s = some u) :
      Operands u p.addr p.payload (-1) word := by
    obtain ⟨ones, src, old, latch⟩ := ready u h
    rw [hp] at latch ⊢
    exact segment_register_operands u _ r word old ones src latch
  obtain ⟨_, _, written, lane, out, _, _, fetched, _, _, board, hl, seg, _⟩ :=
    fetch_segment im s ch.val .top (.register r) atPC p hp window (-1) word operands layout
  rw [caps] at seg
  rw [atPC.length] at fetched
  exact ⟨out,written,lane,fetched,hl,seg,board⟩

/-- Arm the all-idle wake before a nonempty group of transfers, then wait.
    The group must keep a transfer outstanding until the last launch or avoid
    any earlier idle request. RSM is left at 0x40. The wrapper preserves the COU cursor. -/
def withLoads (loads : Code Unit) : Code Unit := do
  emit [IR.lowRsm 0x40]
  loads
  discard (awaitCut [] [])

/-- TIM is programmed with the delay in board clocks minus one. -/
private def bootWait (clocks : Nat) (align := false) : Code Unit := do
  let v := BitVec.ofNat 32 (clocks - 1)
  emit [.chi timAddr (v.extractLsb' 20 12), .clo timAddr (v.extractLsb' 0 20) .next,
        .amk excAddr (.xp 2 0) (.reg (if align then 1 else 0)) .next,
        .amk rsmAddr (if align then .xp 1 1 else .xp 4 0) (.reg 1) .next]
  discard (awaitCut [] [])

/-- Installed cold-start sequence. The extra six COU banks control pin
    direction. With cold IOU=0, /LDAC is low on exit (transparent data loads). -/
def boot : Code Unit := do
  for positions in [rstPins, clrPins, ldacPins] do
    for pos in positions do
      let p := pin pos
      write (.cou {p with port := 6 + p.port} true)
  for ch in List.finRange 16 do
    for positions in [ldacPins, clrPins, rstPins] do
      write (.cou (pin positions[ch]) true)
    bootWait 2500  -- 10 µs reset pulse
    write (.cou (pin rstPins[ch]) false)
  bootWait 2500000  -- 10 ms after reset
  for ch in List.finRange 16 do
    write (.control ch.val spiControl)
    transfer ch (.literal (AD5791.controlFrame 0x12)) .fullWord
    discard (awaitCut [.amk rsmAddr (.xp 1 3) (.reg 1) .next]
      [.amk rsmAddr (.xp 1 3) (.reg 0) .next])
    bootWait 250 true  -- 1 µs aligned settling interval
    write (.cou (ldacPin ch) false)
  bootWait 250
  for ch in List.finRange 16 do
    transfer ch (.literal (AD5791.dataFrame 0x7ffff)) .fullWord
  bootWait 250

/-- A physical output bank and the ready register containing its /LDAC bit mask. -/
structure LatchGroup where
  bank : Fin 6
  maskReg : Reg

def selectLatchBank (bank : Fin 6) : Code Unit :=
  emit [.sfs 0x25 (.direct (BitVec.ofNat 8 bank.val))]

private def setSelected (g : LatchGroup) (high : Bool) : Code Unit :=
  emit [.amk 0x25 (.reg g.maskReg) (.reg (if high then 1 else 0)) .next]

/-- Release a group's latch lines for staging (zero inversion on those pins). -/
def LatchGroup.release (group : LatchGroup) : Code Unit := do
  selectLatchBank group.bank
  setSelected group true

/-- Pulse caller-selected /LDAC lines, initially high and non-inverted.
    Preselect the first bank. Supply each further bank once, in edge order.
    For two banks the falling edges are at t,t+2, and rising at t+20,t+22.
    Leaves the final bank selected. -/
def latch (first : LatchGroup) (rest : List LatchGroup) : Code Unit := do
  setSelected first false
  for group in rest do
    selectLatchBank group.bank
    setSelected group false
  emit (List.replicate 16 (.nop .next))
  for group in first :: rest do group.release

open Lean in
run_cmd do
  for id in [`finish, `pinHigh, `latch, `putParallel] do
    modifyEnv fun e => addAlias e (`RTMQ.DA8.Semantics ++ id)
      (mkPrivateNameCore `RTMQ.Spec.Boards.Flex (`RTMQ.Spec.Flex ++ id))

abbrev complete := Semantics.finish
abbrev high := Semantics.pinHigh

/-- Completion of a data write. High /LDAC only stages the code. Low
/LDAC also updates the output at the transfer deadline. The guard uses
the physical level including polarity inversion. -/
theorem data_complete (b : Spec.Flex.State) (ch : Channel) (port : Spec.Flex.Spi)
    (atTick : Nat) (v : BitVec 20) (wire : b.ldac ch.val = some (ldacPin ch)) :
    let frame := AD5791.msbWord (AD5791.dataFrame v)
    let next := {port with input := v, active := none}
    let received := {b with spi := b.spi.set! ch.val next,
                            trace := b.trace.push (atTick,.complete ch.val frame)}
    complete b ch.val ⟨atTick,frame,frameBits⟩ port =
      if high b (ldacPin ch) then received else
        {received with spi := received.spi.set! ch.val {next with output := v},
                        trace := received.trace.push (atTick,.latch ch.val v)} := by
  obtain ⟨cmd,data⟩ := AD5791.data_fields v
  simp only [complete,high,Semantics.finish,frameBits,cmd,data,Id.run,pure,wire,Semantics.latch]
  cases p : Semantics.pinHigh b (ldacPin ch) <;> simp [Semantics.pinHigh] at p ⊢ <;> simp [p]

theorem data_source (v : RTMQ.Dac20.Microvolts) :
    (RTMQ.DA8.FrameSource.literal (RTMQ.Dac20.frame v)).segment =
      .literal (RTMQ.Dac20.msbWord v) ∧
    (RTMQ.Dac20.msbWord v).extractLsb' 28 4 = 1 ∧
    (RTMQ.Dac20.msbWord v).extractLsb' 8 20 = RTMQ.Dac20.code v :=
  ⟨rfl,RTMQ.AD5791.data_fields _⟩

/-- Model a single physical falling line. Other bits can move as long as
no other wired /LDAC sees a falling edge. -/
def falling (b : Spec.Flex.State) (bank : Nat) (word : Word) (i : Nat) :=
  let out := {b with cou := b.cou.set! bank word}
  (b.ldac i).any fun p => p.port == bank && Semantics.pinHigh b p && !Semantics.pinHigh out p

private theorem scan (f : Nat → Spec.Flex.State → Option (ForInStep Spec.Flex.State))
    (initial final : Spec.Flex.State) (lane : Nat) (fall : Bool)
    (xs : List Nat) (once : xs.Nodup)
    (step : ∀ i ∈ xs, f i initial = some (.yield (if i = lane ∧ fall then final else initial)))
    (after : ∀ i ∈ xs, i ≠ lane → f i final = some (.yield final)) :
    forIn xs initial f = some (if lane ∈ xs ∧ fall then final else initial) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨absent,nodup⟩ := List.nodup_cons.mp once
    rw [List.forIn_cons,step i (by simp)]
    by_cases hit : i = lane ∧ fall
    · obtain ⟨rfl,h⟩ := hit
      have rest : forIn xs final f = some final := by
        suffices ∀ ys : List Nat, ys ⊆ xs → forIn ys final f = some final from this xs (List.Subset.refl _)
        intro ys
        induction ys with
        | nil => intro; rfl
        | cons j tail recStep =>
          intro sub
          have mem : j ∈ xs := sub (by simp)
          have ne : j ≠ i := fun eq => absent (eq ▸ mem)
          simpa [List.forIn_cons,after j (by simp [mem]) ne] using
            recStep (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp [h,rest]
    · have miss : (lane ∈ i::xs ∧ fall) ↔ (lane ∈ xs ∧ fall) := by
        simp only [List.mem_cons]
        grind
      simp only [miss]
      simp [hit,ih nodup (fun j m => step j (by simp [m])) (fun j m => after j (by simp [m]))]

def written (b : Spec.Flex.State) (bank : Nat) (word : Word) :=
  {b with cou := b.cou.set! bank word}

def latched (b : Spec.Flex.State) (ch : Channel) (t : Nat) :=
  Semantics.latch b t ch.val b.spi[ch.val]!

theorem cou_strobe (s : CoreState) (b : Spec.Flex.State) (ch : Channel)
    (mask word : Word) (bankId : Nat) (sel : bank s 0x25 = bankId)
    (valid : bankId < b.caps.nCou) (lane : ch.val < b.spi.size)
    (alone : ∀ i, i < b.spi.size → i ≠ ch.val → falling b bankId word i = false) :
    BoardIO.put s b 0x25 mask word =
      some (if falling b bankId word ch.val then
        latched (written b bankId word) ch s.wallClock else written b bankId word) := by
  change Semantics.putParallel b s.wallClock (bank s 0x25) false word = _
  simp only [sel,Semantics.putParallel,valid,guard,ite_true,pure_bind,Bool.false_eq_true,ite_false,
    bind_pure,Std.Legacy.Range.forIn_eq_forIn_range']
  have mem : ch.val ∈ List.range' 0 b.spi.size 1 := by simp [List.mem_range',lane]
  rw [show [:b.spi.size].size = b.spi.size by simp]
  refine Eq.trans (scan _ _ (latched (written b bankId word) ch s.wallClock)
    ch.val (falling b bankId word ch.val) _ (List.nodup_range' 1) ?_ ?_) (by simp [mem,written])
  · intro i bound
    have h : i < b.spi.size := by simpa [List.mem_range'] using bound
    by_cases eq : i = ch.val
    · subst i
      unfold falling
      cases wire : b.ldac ch.val with
      | none => simp
      | some p =>
        simp [written,latched]
        split <;> simp_all
    · have no := alone i h eq
      unfold falling at no
      cases wire : b.ldac i <;> simp [eq,wire] at no ⊢
      grind
  · intro i bound ne
    have no := alone i (by simpa [List.mem_range'] using bound) ne
    unfold falling at no
    simp only [latched,Semantics.latch,written]
    cases wire : b.ldac i <;> simp [wire,Semantics.pinHigh] at no ⊢
    grind

end RTMQ.DA8
