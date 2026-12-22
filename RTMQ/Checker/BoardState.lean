import RTMQ.Machine.Board
import RTMQ.Contracts.BoardState

namespace RTMQ.IR
open RTMQ.Spec

namespace RwgProtection

def empty (p : RwgProtection) := p.openPorts.isEmpty && p.floors.isEmpty

/-- Check the active capture, never a staged preload. L0 exposes coefficients,
    not an analog envelope, so a protected AP ramp has no certified lower bound. -/
def holds (p : RwgProtection) (b : RwgState caps) : Bool :=
  let enabled (port : Nat) := b.pdm.extractLsb' (4 * port) 3 == 0
  p.openPorts.all (fun i => enabled i.val) && p.floors.all fun (i, minimum) =>
    i.val % 32 < caps.tonesPerPort && enabled (i.val / 32) && minimum > 0 &&
    b.captured[i].any fun tone =>
      !tone[1].getLsbD 4 && tone[6] &&& 0x0e000000 == 0 &&
      minimum ≤ tone[7].toNat && tone[7].toNat ≤ 0x7ffff

end RwgProtection

/-- RSP manual §DSP Unit, §RFG_INP and §DGT_CFG. Support a same-bank
    clocked loop with a constant setpoint. Other clock domains and cross-bank
    readers require their own evidence. -/
def RunningServo.matches (cfg : RunningServo) (ch : Fin 2) (lane : RspLane) : Bool :=
  let clock := ch.val + 1
  let reads (v : Word) (source : Nat) := (v >>> 20).toNat == clock * 256 + source
  let low := (lane.reg 0x34).truncate 20
  let high := (lane.reg 0x35).truncate 20
  lane.gate == 1 && (!lane.digitalLatch && reads lane.route (0x18 + ch.val) &&
    reads (lane.reg muaAddr) (0x30 + ch.val) &&
    reads (lane.reg acuAddr) (0x28 + ch.val) &&
    reads (lane.reg cnvAddr) (0x20 + ch.val) &&
    (reads (lane.reg mixAddr) 2 || reads (lane.reg mixAddr) 3) &&
    reads (lane.reg 0x37) 0 && low.toInt ≤ high.toInt &&
    lane.regs == cfg.regs && lane.preload == cfg.preload && lane.kernel == cfg.kernel &&
    !lane.kernel.isEmpty && lane.kernel.size ≤ 64 &&
    (lane.reg 0x3a &&& 0x30000) == 0 &&
    (lane.reg 0x3a &&& 0x3f).toNat < lane.kernel.size &&
    lane.kernel.all (fun x => x.toNat < 2^20) &&
    (List.finRange 14).all fun i =>
      let mask := rspFieldMask (BitVec.ofNat _ (0x31 + i.val))
      lane.regs[i] &&& ~~~mask == 0)

theorem RunningServo.sampling {cfg : RunningServo} {ch : Fin 2} {lane : RspLane}
    (ok : cfg.matches ch lane) : lane.gate = 1 := by
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1

private def ServoStandby.audit (target : ServoStandby) (ch : Fin 2) (b : RspState) :
    Except String Unit := do
  let lane := b.lanes[ch]
  match target with
  | .running cfg =>
    unless cfg.matches ch lane do throw s!"RSP {ch} running configuration"
  | .released route parallelData mua =>
    unless lane.gate == 0 do throw s!"DGT {ch} sampling active"
    -- After sampling, only a write-triggered route can establish release.
    let last := b.trace.find? fun e => e.bank == some ch.val &&
      ((e.addr == dgtCfgAddr && e.value != 0) || (e.addr == rfgInpAddr && e.value.toNat < 2^28))
    unless lane.route == route && lane.route.toNat < 2^28 &&
        lane.parallelData == parallelData && !(last.any fun e => e.addr == dgtCfgAddr) do
      throw s!"RFG {ch} held or routed away from standby"
    unless (List.finRange 5).all (fun i => lane.regs[i.val]! == mua[i]) do
      throw s!"MUA {ch} standby configuration"


def IdleBoard.audit (inv : IdleBoard) : (k : BoardKind) → NodeState (CohExt k.State) → Except String Unit
  | .master, s => do
    unless inv.protection.empty do throw "RF protection on Master"
    if inv.servos.toArray.any (· matches .running _) then throw "running servo requires RSP"
    unless inv.pins.matches s.ext.board.ttl do throw "TTL level"
    unless s.ext.board.dio.getD 0 0 == inv.direction do throw "digital direction"
  | .rsp, s => do
    unless inv.protection.empty do throw "RF protection on RSP"
    unless inv.pins.matches s.ext.board.extDio do throw "digital outputs"
    let b := s.ext.board
    unless b.extAdc == inv.adc do throw "EXT_ADC standby configuration"
    for ch in List.finRange 4 do
      unless b.dacBias[ch] == inv.bias[ch] do throw s!"DAC {ch.val+2} standby bias"
    for ch in List.finRange 2 do
      inv.servos[ch].audit ch b
      unless s.ext.board.dac[ch] == inv.dac[ch] do throw s!"DAC {ch} standby code"
  | .rwg caps, s => do
    if inv.servos.toArray.any (· matches .running _) then throw "running servo requires RSP"
    unless inv.protection.holds s.ext.board do throw "RWG protection"
    unless (inv.protection.floors.map Prod.fst).Nodup do throw "duplicate SBG floor"
    let b := s.ext.board
    unless b.pdm == inv.pdm do throw "PDM gate mask"
    unless inv.pins.matches (b.ttl ||| b.marks) do throw "TTL or marker level"
    unless b.dio.getD 0 0 == inv.direction do throw "digital direction"
    for port in List.finRange 4 do
      unless max b.portReady[port] b.strobeReady[port] ≤ s.wallClock do throw s!"port {port} cooldown"
    for idx in List.finRange 128 do
      if idx.val % 32 ≥ caps.tonesPerPort then
        if (inv.nominal idx).isSome then throw s!"unsupported SBG {idx}"
        continue
      let staged : Vector Word 11 := Vector.ofFn fun row => b.tones[row][idx]
      let active := b.captured[idx].getD (.replicate 11 0)
      unless staged == active do throw s!"SBG {idx} pending preload"
      unless (active[1] ||| active[6]) &&& 0x0e000000 == 0 do throw s!"SBG {idx} evolving"
      match inv.nominal idx with
      | none => unless active[7] == 0 do throw s!"SBG {idx} transient amplitude"
      | some (freq, amp) =>
        unless active[2] == freq && active[7] == amp.zeroExtend 32 do throw s!"SBG {idx} nominal tone"
  | .flex _, _ => throw "Flex idle requires a driver contract"

def IdleInvariant.auditAt (inv : IdleInvariant r) (i : BoardId r)
    (s : NodeState (CohExt r.boards[i].kind.State)) : Except String Unit :=
  (inv.board i).audit _ s

end RTMQ.IR
