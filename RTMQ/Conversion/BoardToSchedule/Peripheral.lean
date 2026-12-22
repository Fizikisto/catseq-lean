import RTMQ.Dialect.Board.Operation
import RTMQ.Dialect.Board.Plan

namespace RTMQ.IR
open RTMQ.Spec

private def putWord (a : CsrAddr) (v : Word) (setup : List Instr := []) : PeripheralPlan :=
  { prepare := setup ++ [wordHigh a v], issue := wordLow a v }

private def immediateMask (v : Word) : Option AmkMask := do
  if v == -1 then return .reg 1
  let p ← (List.range 16).find? fun p =>
    (((v >>> (2*p)) &&& 15) <<< (2*p)) == v
  return .xp ((v >>> (2*p)).extractLsb' 0 4) (BitVec.ofNat 4 p)

private def immediateSrc (v : Word) : Option AmkSrc := do
  let low := v.extractLsb' 0 8
  if low.signExtend 32 == v then return .imm low
  match ← immediateMask v with
  | .xp x p => return .xp x p
  | .reg r => return .reg r

def flagWrite (a : CsrAddr) (mask : Word) (src : AmkSrc) (r : Reg) : PeripheralPlan :=
  let p : PeripheralPlan := {prepare := [],issue := .amk a (.reg r) src .next,writeMask := some mask}
  match immediateMask mask with
  | some m => {p with issue := .amk a m src .next}
  | none => p.stageMask r mask (.mask src) a

private def maskedWrite (a : CsrAddr) (mask value : Word) : PeripheralPlan :=
  let p : PeripheralPlan := {prepare := [], issue := .amk a (.reg 6) (.reg 6) .next, writeMask := some mask}
  match immediateMask mask, immediateSrc value with
  | some m, some v => { prepare := [], issue := .amk a m v .next, writeMask := some mask }
  | some m, none => p.stageMask 6 value (.source m) a
  | none, src =>
    if mask == value then p.stageMask 6 mask .shared a
    else p.stageMask 6 mask (match src with | some v => .mask v | none => .pair value) a

private theorem mask_imm {v : Word} {x} (small : v ≠ -1)
    (h : immediateMask v = some x) :
    ∃ bits pos, x = .xp bits pos ∧ bits.zeroExtend 32 <<< (2 * pos.toNat) = v := by
  unfold immediateMask at h
  simp only [beq_iff_eq,small,↓reduceIte] at h
  obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have lt := List.mem_range.mp (List.mem_of_find?_eq_some hp)
  have found := List.find?_some hp
  have ext (w : Word) : (w.extractLsb' 0 4).zeroExtend 32 = w &&& 15 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and]
    rw [Nat.mod_eq_of_lt (show w.toNat % 16 < 4294967296 by omega)]
    exact (Nat.and_two_pow_sub_one_eq_mod w.toNat 4).symm
  refine ⟨_,_,rfl,?_⟩
  rw [ext,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
  exact eq_of_beq found

private theorem source_imm {v : Word} {src} (small : v ≠ -1)
    (h : immediateSrc v = some src) :
    (∃ bits pos, src = .xp bits pos ∧ bits.zeroExtend 32 <<< (2 * pos.toNat) = v) ∨
      ∃ low, src = .imm low ∧ low.signExtend 32 = v := by
  unfold immediateSrc at h
  simp only at h
  split at h
  · cases h; exact .inr ⟨_,rfl,eq_of_beq (by assumption)⟩
  obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bits,pos,rfl,eq⟩ := mask_imm small hx
  cases h
  exact .inl ⟨_,_,rfl,eq⟩

private def read (a : CsrAddr) (dst : Reg) : PeripheralPlan := {prepare := [], issue := .csr dst a}

def MasterOp.lower (op : MasterOp) (dst : Reg) : PeripheralPlan :=
  match op with
  | .ttlWrite m v => maskedWrite ttlAddr m v
  | .ttlRead => read ttlAddr dst
  | .sample m => { putWord csmAddr m with sampledCounters := m }
  | .ctrPreload i v => putWord ctrAddr (v.zeroExtend 32) [selectBank ctrAddr i]
  | .ctrRead i => { read ctrAddr dst with counterRead := some i, prepare := selectBank ctrAddr i :: List.replicate subfileReadGap (.nop .next) }
  | .ttsPreload v => putWord ttsAddr v
  | .flush => putWord tevAddr 0
  | .ttsRead => read ttsAddr dst
  | .tevRead => read tevAddr dst
  | .frmStage d t p => putWord frmAddr p ([selectBank frmAddr 3] ++ writeWord frmAddr d ++
      [selectBank frmAddr 2] ++ writeWord frmAddr t ++ [selectBank frmAddr 1])
  | .frmSend p => putWord frmAddr p [selectBank frmAddr 0]

def withinNibble (w : Word) (group : Nat) :=
  group < 8 ∧ w ≠ -1 ∧ (((w >>> (4*group)) &&& 15) <<< (4*group)) = w

private theorem immediate_nibble {w : Word} {g : Nat} (h : withinNibble w g) :
    ∃ m, immediateMask w = some m := by
  unfold immediateMask
  obtain ⟨bound,small,eq⟩ := h
  simp only [beq_iff_eq,small,↓reduceIte]
  have found : ((List.range 16).find? fun p =>
      (((w >>> (2*p)) &&& 15) <<< (2*p)) == w).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨2*g,List.mem_range.mpr (by omega),beq_iff_eq.mpr (by rw [show 2*(2*g) = 4*g by omega]; exact eq)⟩
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp found
  rw [hp]
  exact ⟨_,rfl⟩

theorem MasterOp.nibble {m v : Word} {g : Nat} (mask : withinNibble m g) (value : withinNibble v g) :
    (MasterOp.lower (.ttlWrite m v) 19).prepare = [] := by
  obtain ⟨a,ha⟩ := immediate_nibble mask
  obtain ⟨b,hb⟩ := immediate_nibble value
  simp only [MasterOp.lower,maskedWrite,ha,immediateSrc,hb,Option.bind_eq_bind,Option.bind_some]
  by_cases eq : (v.extractLsb' 0 8).signExtend 32 == v <;> simp only [eq,↓reduceIte] <;> cases b <;> rfl

theorem MasterOp.ttl_ports (m v : Word) :
    let plan := MasterOp.lower (.ttlWrite m v) 19
    plan.strobePorts = 0 ∧ plan.servoWrites = [] := by
  simp only [MasterOp.lower,maskedWrite]
  split <;> first | exact ⟨rfl,rfl⟩ | split <;> exact ⟨rfl,rfl⟩

theorem MasterOp.immediate {m v : Word} (mask : m ≠ -1) (src : v ≠ -1)
    (plain : (MasterOp.lower (.ttlWrite m v) 19).prepare = []) :
    ∃ x pos rhs, (MasterOp.lower (.ttlWrite m v) 19).issue = .amk ttlAddr (.xp x pos) rhs .next ∧
      x.zeroExtend 32 <<< (2 * pos.toNat) = m ∧
      ((∃ y q, rhs = .xp y q ∧ y.zeroExtend 32 <<< (2 * q.toNat) = v) ∨
        ∃ low, rhs = .imm low ∧ low.signExtend 32 = v) := by
  simp only [MasterOp.lower,maskedWrite] at plain ⊢
  cases hm : immediateMask m <;> cases hv : immediateSrc v <;>
    rw [hm,hv] at plain <;> simp [PeripheralPlan.stageMask] at plain <;> try split at plain <;> simp at plain
  obtain ⟨x,pos,rfl,e⟩ := mask_imm mask hm
  exact ⟨x,pos,_,rfl,e,source_imm src hv⟩

def spreadPorts (ports : BitVec 4) : Word :=
  (List.range 4).foldl (fun v i => if ports.getLsbD i then v ||| (1 <<< (4*i)) else v) 0

/-- An instruction-only CALL audit needs a fresh write to distinguish a
requested reset from a stale sibling. Outer islands retain the source
authorization at each strobe, so they can use their full row cache. -/
def ToneSpec.callWitness (s : ToneSpec) : List CsrAddr :=
  if s.fte.getLsbD 4 then [fteAddr] else []

def ToneSpec.dirtyRows (s : ToneSpec) (idx : Fin 128) (caps : RwgCaps) (known : KnownRows) :=
  let target := s.rows
  -- A narrow row selects the lane itself. Place it before wide rows to share
  -- that selector (for example, AP0 and FTE together cost four words).
  let order : List (Fin 11) := [0, 7, 1, 2, 3, 4, 5, 6, 8, 9, 10]
  -- A zero in the staging bank is not evidence that an evolving accumulator
  -- is zero. Emit the requested static derivative clear even on a cache hit.
  let clears (i : Fin 11) :=
    let frequency := i.val < 6
    let base := if frequency then 2 else 7
    let ctrl := if frequency then s.fte else s.ape
    let previous := known[if frequency then 1 else 6]!
    let bit := 28+i.val-base
    let alreadyStatic := previous.any fun w => derivativeOrder w == 0 && w.getLsbD bit
    base < i.val && derivativeOrder ctrl == 0 && ctrl.getLsbD bit && !alreadyStatic && target[i] == 0
  (order.filter fun i => ToneSpec.rowWritable caps i && (dirtyRow known target i || clears i)).map
    fun i => (⟨idx,i,target[i],false⟩ : ToneRow)

/-- Addressed port strobes and mark bits share the masked SBG instruction. -/
def sbgBits (ports rst mark : BitVec 4) : Word :=
  spreadPorts ports ||| (spreadPorts rst <<< 1) ||| (mark.zeroExtend 32 <<< 16)

def RwgOp.lower (caps : RwgCaps) (op : RwgOp) (dst : Reg)
    (known : KnownRows := .replicate 11 none) : Option PeripheralPlan := do
  match op with
  | .rwgStage idx s =>
    guard (idx.val % 32 < caps.tonesPerPort && s.fitsCaps caps)
    let words := match s.dirtyRows idx caps known with
      | [] => [selectBank fteAddr idx]
      | first :: rest => {first with select := true}.words ++ rest.flatMap ToneRow.words
    return { prepare := words.dropLast, issue := ← words.getLast?, stagePort := some ⟨idx.val / 32, by omega⟩ }
  | .rwgCommit ports rst m v =>
    return { maskedWrite sbgAddr (sbgBits ports rst m) (sbgBits ports rst v) with
      strobePorts := ports ||| rst, updatePorts := ports }
  | .pdmWrite v => return putWord pdmAddr v
  | .ttlWrite m v => return maskedWrite ttlAddr (m.zeroExtend 32) (v.zeroExtend 32)
  | .ttlRead => return read ttlAddr dst

theorem spreadPorts_mask (p : BitVec 4) : spreadPorts p &&& 0x1111 = spreadPorts p := by
  revert p
  decide

theorem extend_port_mask (p : BitVec 4) : p.zeroExtend 32 &&& 0xf = p.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 4) (by simp; omega)

theorem sbg_allowed (ports rst mark : BitVec 4) :
    sbgBits ports rst mark &&& ~~~0xf3333 = 0 := by
  unfold sbgBits
  rw [← spreadPorts_mask ports, ← spreadPorts_mask rst, ← extend_port_mask mark, BitVec.shiftLeft_and_distrib,
    BitVec.shiftLeft_and_distrib,BitVec.and_or_distrib_right,BitVec.and_or_distrib_right]
  simp +ground [BitVec.and_assoc]

theorem commit_issue {caps : RwgCaps} {ports rst m v : BitVec 4}
    {p : PeripheralPlan} {dst : Reg} (lower : RwgOp.lower caps (.rwgCommit ports rst m v) dst = some p) :
    p.servoWrites = [] ∧ p.strobePorts = ports ||| rst ∧ p.updatePorts = ports ∧
    ∃ mask src, p.issue = .amk sbgAddr mask src .next := by
  change some { maskedWrite sbgAddr (sbgBits ports rst m) (sbgBits ports rst v) with
    strobePorts := ports ||| rst, updatePorts := ports } = some p at lower
  cases lower
  dsimp only [maskedWrite]
  split <;> simp [PeripheralPlan.stageMask,MaskUse.issue] <;>
    repeat' first | split | simp | exact ⟨_,_,rfl⟩

def MaskUse.exact (u : MaskUse) (w m v : Word) : Prop :=
  match u with
  | .shared => m = w ∧ v = w
  | .pair x => m = w ∧ v = x
  | .mask src => m = w ∧ ((∃ y q, src = .xp y q ∧ y.zeroExtend 32 <<< (2 * q.toNat) = v) ∨
        ∃ low, src = .imm low ∧ low.signExtend 32 = v)
  | .source bits => v = w ∧ ∃ x pos, bits = .xp x pos ∧ x.zeroExtend 32 <<< (2 * pos.toNat) = m

theorem commit_words {caps : RwgCaps} {ports rst m v : BitVec 4}
    {p : PeripheralPlan} {dst : Reg} (lower : RwgOp.lower caps (.rwgCommit ports rst m v) dst = some p) :
    let mask := sbgBits ports rst m
    let value := sbgBits ports rst v
    (∃ bits pos src, p.prepare = [] ∧ p.issue = .amk sbgAddr (.xp bits pos) src .next ∧
      bits.zeroExtend 32 <<< (2 * pos.toNat) = mask ∧
      ((∃ y q, src = .xp y q ∧ y.zeroExtend 32 <<< (2 * q.toNat) = value) ∨
        ∃ low, src = .imm low ∧ low.signExtend 32 = value)) ∨
    (∃ w u, p.splitMask = some (w,u,sbgAddr) ∧
      p.prepare = loadImm 6 w ++ u.tailWords 6 ++ [.nop .next] ∧
      p.issue = u.issue sbgAddr 6 ∧ u.exact w mask value ∧
      (mask = value → w = mask ∧ u = .shared)) := by
  have small (z) : sbgBits ports rst z ≠ -1 := by
    intro e
    have h := sbg_allowed ports rst z
    rw [e] at h
    contradiction
  change some { maskedWrite sbgAddr (sbgBits ports rst m) (sbgBits ports rst v) with
    strobePorts := ports ||| rst, updatePorts := ports } = some p at lower
  cases lower
  dsimp only [maskedWrite]
  have loaded (x : PeripheralPlan) (w : Word) (u : MaskUse) :
      {x.stageMask 6 w u sbgAddr with strobePorts := ports ||| rst, updatePorts := ports}.splitMask =
      some (w,u,sbgAddr) := by simp [PeripheralPlan.splitMask,PeripheralPlan.stageMask]
  cases hm : immediateMask (sbgBits ports rst m) with
  | none =>
    cases hv : immediateSrc (sbgBits ports rst v) <;> simp only [beq_iff_eq] <;> split
    · exact .inr ⟨_,_,loaded ..,rfl,rfl,⟨rfl,(by assumption : sbgBits ports rst m = sbgBits ports rst v).symm⟩,fun _ => ⟨rfl,rfl⟩⟩
    · exact .inr ⟨_,_,loaded ..,rfl,rfl,⟨rfl,rfl⟩,by intro; contradiction⟩
    · exact .inr ⟨_,_,loaded ..,rfl,rfl,⟨rfl,(by assumption : sbgBits ports rst m = sbgBits ports rst v).symm⟩,fun _ => ⟨rfl,rfl⟩⟩
    · exact .inr ⟨_,_,loaded ..,rfl,rfl,⟨rfl,source_imm (small v) hv⟩,by intro; contradiction⟩
  | some a =>
    obtain ⟨x,pos,rfl,e⟩ := mask_imm (small m) hm
    cases hv : immediateSrc (sbgBits ports rst v) with
    | none =>
      refine .inr ⟨_,_,loaded ..,rfl,rfl,⟨rfl,_,_,rfl,e⟩,?_⟩
      intro same
      rw [← same] at hv
      unfold immediateSrc at hv
      simp [hm] at hv
      split at hv <;> contradiction
    | some src => exact .inl ⟨x,pos,src,rfl,rfl,e,source_imm (small v) hv⟩

def RspOp.lower (op : RspOp) (dst : Reg) : PeripheralPlan :=
  match op with
  | .ledSrc v => putWord ledSrcAddr (v.zeroExtend 32)
  | .extDio m v => maskedWrite extDioAddr m v
  | .extRead => read extDioAddr dst
  | .dacInp i v => putWord dacInpAddr (v.zeroExtend 32) [selectBank dacInpAddr i]
  | .extAdc v => putWord extAdcAddr v
  | .extDds v => putWord extDdsAddr v
  | .servo bank anchor setup => servoPlan bank anchor setup
  | .ovfRead => read ovfAddr dst
  | .ovfEnable v => putWord ovfAddr v

def lowerBoardOp (k : BoardKind) (op : BoardOp k) (dst : Reg) : Option PeripheralPlan :=
  match k with
  | .master => some (MasterOp.lower op dst)
  | .rwg caps => RwgOp.lower caps op dst
  | .rsp => some (RspOp.lower op dst)
  -- Flex writes use resident emission with explicit lane and register ownership.
  | .flex _ => none

end RTMQ.IR
