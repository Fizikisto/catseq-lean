import RTMQ.Machine.Words
import RTMQ.Dialect.Board.Flex

namespace RTMQ.Flex
open RTMQ.Spec

def Segment.bank (n : Nat) : Segment → Nat
  | .index i => i
  | .top => n - 1

private def direct (a : CsrAddr) (b : Nat) : Except String Instr := do
  unless b < 256 do throw s!"Flex direct selector {b} exceeds 8 bits"
  return .sfs a (.direct (BitVec.ofNat 8 b))

private def spiAddr (caps : FlexCaps) (lane : Nat) : Except String CsrAddr := do
  unless lane < caps.nSpi && 0x28 + lane < 256 && caps.nSpiSeg > 0 do
    throw s!"invalid Flex SPI lane {lane} or empty frame buffer"
  return BitVec.ofNat 8 (0x28 + lane)

def xpFields (bit : Fin 32) : BitVec 4 × BitVec 4 :=
  RTMQ.IR.bitFields bit.val

def countWord (bits mosi : BitVec 10) : Word :=
  BitVec.ofNat 32 (mosi.toNat * 1024 + bits.toNat)

def Write.instructions (caps : FlexCaps) : Write → Except String (List Instr)
  | .cou pin high => do
    unless pin.port < caps.nCou do throw s!"invalid Flex COU port {pin.port}"
    let (x,p) := xpFields pin.bit
    return [← direct 0x25 pin.port, .amk 0x25 (.xp x p) (.reg (if high then 1 else 0)) .next]
  | .control lane v => do
    let a ← spiAddr caps lane
    return (← direct a caps.nSpiSeg) :: RTMQ.IR.writeWord a (v.zeroExtend 32)
  | .segment lane target src => do
    let a ← spiAddr caps lane
    let i := target.bank caps.nSpiSeg
    unless i < caps.nSpiSeg do throw s!"invalid Flex SPI segment {i}"
    let select ← direct a i
    return select :: (match src with
      | .literal v => RTMQ.IR.writeWord a v
      | .register r => [RTMQ.Lowering.amkWriteSubfile a (.reg r)])
  | .start lane bits mosi form => do
    let a ← spiAddr caps lane
    let select ← direct a (caps.nSpiSeg + 1)
    unless bits > 0 && bits < 1024 && bits ≤ 32 * caps.nSpiSeg && mosi ≤ bits do
      throw s!"invalid Flex SPI transfer of {bits} bits with {mosi} MOSI bits"
    let word := countWord (BitVec.ofNat 10 bits) (BitVec.ofNat 10 mosi)
    return select :: (match form with
      | .fullWord => RTMQ.IR.writeWord a word
      | .low20 => [.clo a (word.truncate 20) .next])

theorem xpFields_mask : ∀ bit : Fin 32,
    (xpFields bit).1.zeroExtend 32 <<< (2 * (xpFields bit).2.toNat) = (1 : Word) <<< bit.val := by
  decide

theorem masked_other_bits (old value mask : Word) :
    masked old mask value &&& ~~~mask = old &&& ~~~mask ∧
    masked old mask value &&& mask = value &&& mask := by
  simp [masked, BitVec.and_or_distrib_right, BitVec.and_assoc]

theorem countWord_fields (bits mosi : BitVec 10) :
    countWord bits mosi &&& 1023 = bits.zeroExtend 32 ∧
    (countWord bits mosi >>> 10) &&& 1023 = mosi.zeroExtend 32 := by
  have mask (n : Nat) : n &&& 1023 = n % 1024 := Nat.and_two_pow_sub_one_eq_mod n 10
  have bitsBound := bits.isLt
  have mosiBound := mosi.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp [countWord, Nat.shiftRight_eq_div_pow, mask] <;> omega

theorem countWord_nat_fields (bits mosi : Nat) (hb : bits < 1024) (hm : mosi ≤ bits) :
    let w := countWord (BitVec.ofNat 10 bits) (BitVec.ofNat 10 mosi)
    (w &&& 1023).toNat = bits ∧ ((w >>> 10) &&& 1023).toNat = mosi := by
  obtain ⟨lo, hi⟩ := countWord_fields (BitVec.ofNat 10 bits) (BitVec.ofNat 10 mosi)
  dsimp only
  rw [lo, hi]
  simp <;> omega

theorem spiAddr_valid (caps : FlexCaps) (lane : Nat) (hl : lane < caps.nSpi)
    (ha : 0x28 + lane < 256) (hn : 0 < caps.nSpiSeg) :
    spiAddr caps lane = .ok (BitVec.ofNat 8 (0x28 + lane)) := by
  simp [spiAddr, hl, ha, hn]
  rfl

theorem direct_bank (a : CsrAddr) (b : Nat) (h : b < 256) :
    direct a b = .ok (.sfs a (.direct (BitVec.ofNat 8 b))) ∧ (BitVec.ofNat 8 b).toNat = b := by
  simp [direct, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] <;> rfl

theorem selector_order (n i : Nat) (hi : i < n) (hn : n + 1 < 256) :
    (BitVec.ofNat 8 i).toNat < (BitVec.ofNat 8 n).toNat ∧
    (BitVec.ofNat 8 n).toNat < (BitVec.ofNat 8 (n + 1)).toNat := by
  simp only [BitVec.toNat_ofNat]
  omega

open RTMQ.Spec.Flex in
/-- The parallel and SPI stores addressed by resident Flex writes. -/
structure WellSized (e : State) : Prop where
  cou : e.cou.size = e.caps.nCou
  iou : e.iou.size = e.caps.nCou
  spi : e.spi.size = e.caps.nSpi
  segments : ∀ lane ∈ e.spi, lane.segments.size = e.caps.nSpiSeg

open RTMQ.Spec.Flex in
theorem initial_wellSized (caps : FlexCaps) (wiring sample) :
    WellSized (initial caps wiring sample) := by
  constructor <;> simp [initial]

open RTMQ.Spec.Flex in
theorem segment_readback (s : CoreState) (e : State) (sized : WellSized e)
    (a : CsrAddr) (ha : 0x28 ≤ a) (mask value : Word) (lane : Spi)
    (hl : e.spi[a.toNat - 0x28]? = some lane) (hb : bank s a < e.caps.nSpiSeg) :
    ∃ u after, BoardIO.put s e a mask value = some u ∧
      u.spi[a.toNat - 0x28]? = some after ∧ after.segments[bank s a]? = some value ∧
      after.cnt = lane.cnt ∧ after.active = lane.active ∧ u.trace = e.trace := by
  have laneBound := (Array.getElem?_eq_some_iff.mp hl).choose
  have segmentBound : bank s a < lane.segments.size := by
    rwa [sized.segments lane (Array.mem_of_getElem? hl)]
  exact ⟨_, _, put_segment s e a mask value ha lane hl hb,
    Array.getElem?_setIfInBounds_self_of_lt laneBound,
    Array.getElem?_setIfInBounds_self_of_lt segmentBound, rfl, rfl, rfl⟩

open RTMQ.Spec.Flex in
theorem cou_readback (s : CoreState) (e : State) (sized : WellSized e)
    (pin : Pin) (sel : bank s 0x25 = pin.port) (valid : pin.port < e.caps.nCou)
    (value : Word) :
    let old := e.cou[pin.port]'(sized.cou ▸ valid)
    let mask := (1 : Word) <<< pin.bit.val
    let word := masked old mask value
    ∃ u, BoardIO.put s e 0x25 mask word = some u ∧
      u.cou[pin.port]? = some word ∧ u.iou = e.iou ∧
      (∀ other, other ≠ pin.port → u.cou[other]? = e.cou[other]?) ∧
      word &&& ~~~mask = old &&& ~~~mask ∧ word &&& mask = value &&& mask := by
  dsimp only
  obtain ⟨u, wrote, cou, iou⟩ := put_cou s e _ _ pin.port sel valid
  refine ⟨u, wrote, ?_, iou, ?_, masked_other_bits ..⟩
  · rw [cou]
    exact Array.getElem?_setIfInBounds_self_of_lt (sized.cou ▸ valid)
  · intro other ne
    simp [cou, Ne.symm ne]

end RTMQ.Flex
