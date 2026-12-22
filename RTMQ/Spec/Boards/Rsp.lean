import RTMQ.Spec.Boards.Common

namespace RTMQ.Spec

abbrev ledSrcAddr : CsrAddr := 0x18
abbrev extDioAddr : CsrAddr := 0x19
abbrev extDdsAddr : CsrAddr := 0x1a
abbrev extAdcAddr : CsrAddr := 0x1d
abbrev dacInpAddr : CsrAddr := 0x1e
abbrev rfgInpAddr : CsrAddr := 0x1f
abbrev muaAddr : CsrAddr := 0x31
abbrev mixAddr : CsrAddr := 0x36
abbrev cnvAddr : CsrAddr := 0x39
abbrev acuAddr : CsrAddr := 0x3c
abbrev dgtCfgAddr : CsrAddr := 0x43
abbrev ovfAddr : CsrAddr := 0x49

/-- #102 DSP Unit Configuration. Only the first CSR of each group owns a cursor. -/
def rspSelector (a : CsrAddr) : CsrAddr :=
  if a < muaAddr || a > 0x3e then a
  else if a < mixAddr then muaAddr else if a < cnvAddr then mixAddr
  else if a < acuAddr then cnvAddr else acuAddr

def rspSubfile (a : CsrAddr) : Bool :=
  [dacInpAddr,rfgInpAddr,dgtCfgAddr].contains a || (muaAddr ≤ a && a ≤ 0x3e)

def rspFieldMask (a : CsrAddr) : Word :=
  if [rfgInpAddr,muaAddr,mixAddr,0x37,cnvAddr,acuAddr].contains a then 0xf3ffffff
  else if a == 0x38 then 0xff7ff else if a == 0x3a then 0x31f3f
  else if a == 0x3d then -1 else if a == 0x3e then 0x01f000ff
  else if a == dgtCfgAddr then 0xf3f else 0xfffff

structure RspLane where
  regs : Vector Word 14 := .replicate 14 0
  kernel : Array Word := #[]
  preload : BitVec 40 := 0
  muaHeld : BitVec 20 := 0
  route : Word := 0
  parallelData : BitVec 16 := 0
  gate : Word := 0
  digitalLatch : Bool := false
  deriving DecidableEq, Repr, Inhabited

def RspLane.reg (l : RspLane) (a : CsrAddr) := l.regs.getD (a.toNat-0x31) 0

structure RspState where
  (ledSrc extDio overflow overflowEnable : Word := 0)
  extIoIn : Nat → BitVec 2 := fun _ => 0
  dac : Vector Word 2 := .replicate 2 0
  dacBias : Vector Word 4 := .replicate 4 0
  extDds : Word := 0
  extAdc : Word := 0
  ddsErrors : Nat → BitVec 2 := fun _ => 0
  adcClocks : Nat → BitVec 20 := fun _ => 0
  /-- Digital bus samples for sources driven outside the register model. -/
  dspInput : Nat → BitVec 6 → BitVec 20 := fun _ _ => 0
  lanes : Vector RspLane 2 := .replicate 2 {}
  trace : List ObsEvent := []
  configTrace : List ObsEvent := []

abbrev RspExt := CohExt RspState

def RspState.dacValue (e : RspState) (b : Nat) : Option Word :=
  if b < 2 then e.dac[b]? else e.dacBias[b-2]?

private def signal (e : RspState) (t : Nat) (route : Word) : BitVec 20 :=
  let src := route.extractLsb' 20 6
  if src == 0 then route.truncate 20
  else if src == 0x18 || src == 0x19 then
    let lane := e.lanes[src.toNat-0x18]!
    if lane.reg muaAddr >>> 28 == 0 then lane.muaHeld else e.dspInput t src
  else e.dspInput t src

private def muaValue (l : RspLane) (x : BitVec 20) : BitVec 20 :=
  let gain := l.reg 0x32
  let y := x.toInt * (gain.truncate 16).toInt / (2 ^ (gain.extractLsb' 16 4).toNat)
           + ((l.reg 0x33).truncate 20).toInt
  BitVec.ofInt 20 (max ((l.reg 0x34).truncate 20).toInt (min y ((l.reg 0x35).truncate 20).toInt))

private def putLane (e : RspState) (t : Nat) (l : RspLane) (a : CsrAddr) (v : Word) : RspLane := Id.run do
  if a == dgtCfgAddr then return {l with gate := v, digitalLatch := false}
  if a == rfgInpAddr then
    let port := if v >>> 28 == 0 then ((signal e t v ^^^ 0x80000) >>> 4).truncate 16 else l.parallelData
    return {l with route := v, parallelData := port}
  if a == 0x3b then return {l with kernel := l.kernel.push v}
  let l := {l with regs := l.regs.set! (a.toNat-0x31) v}
  if a == 0x3a && v.getLsbD 17 then return {l with kernel := #[]}
  if a == 0x3d then return {l with preload := (l.reg 0x3e).truncate 8 ++ v}
  if a == muaAddr && v >>> 28 == 0 then return {l with muaHeld := muaValue l (signal e t v)}
  return l

instance : BoardIO RspState where
  cacheProfile := rspCache
  ledMask _ := 0x0C
  selector _ := rspSelector
  kind _ a := if rspSubfile a then some .subfile
    else if [ledSrcAddr,extDioAddr,extDdsAddr,extAdcAddr,ovfAddr].contains a then some .flag else none
  get s e a trigger := do
    if a == ledSrcAddr then return e.ledSrc
    if a == ovfAddr then return if trigger then e.overflow else e.overflowEnable
    if a == extDdsAddr then
      return if trigger then (e.ddsErrors s.wallClock ++ e.extDds.truncate 30) else e.extDds
    if a == extAdcAddr then
      return if trigger then (e.extAdc.extractLsb' 20 12 ++ e.adcClocks s.wallClock) else e.extAdc
    if a == extDioAddr then
      if !trigger then return e.extDio
      let pins := (e.extIoIn s.wallClock).zeroExtend 32
      let levels := ((pins &&& 1) <<< 4) ||| ((pins &&& 2) <<< 11)
      return masked e.extDio (~~~(e.extDio >>> 1) &&& 0x1010) levels
    let b := bank s (rspSelector a)
    if a == dacInpAddr then return ← e.dacValue b
    guard (rspSubfile a && a != 0x3b)
    let l ← e.lanes[b]?
    return if a == rfgInpAddr then l.route else if a == dgtCfgAddr then l.gate else l.reg a
  put s e a m v := do
    if a == ledSrcAddr then return {e with ledSrc := v &&& 0xFFFF}
    if a == ovfAddr then return {e with overflow := 0, overflowEnable := v}
    if a == extDioAddr then
      guard (v &&& ~~~0x3030 == 0)
      return {e with extDio := v, trace := ← recordCommit e.trace ⟨s.wallClock,a,m,v,none⟩}
    if a == extAdcAddr || a == extDdsAddr then
      let data := v &&& (if a == extAdcAddr then 0xfff00003 else 0x3fffffff)
      let trace ← recordCommit e.trace ⟨s.wallClock,a,m,data,none⟩
      if a == extAdcAddr then return {e with extAdc := data, trace}
      return {e with extDds := data &&& ~~~0x808, trace}
    let b := bank s (rspSelector a)
    if a == dacInpAddr then
      guard (b < 6)
      let v := v &&& 0xfffff
      let trace ← recordCommit e.trace ⟨s.wallClock,a,m,v,some b⟩
      if b < 2 then return {e with dac := e.dac.set! b v, trace}
      return {e with dacBias := e.dacBias.set! (b-2) v, trace}
    guard (rspSubfile a)
    let l ← e.lanes[b]?
    let data := v &&& rspFieldMask a
    let lanes := e.lanes.set! b (putLane e s.wallClock l a data)
    let event := ⟨s.wallClock,a,m,data,some b⟩
    if a == rfgInpAddr || a == dgtCfgAddr then
      return {e with lanes, trace := ← recordCommit e.trace event}
    return {e with lanes, configTrace := event :: e.configTrace}

end RTMQ.Spec
