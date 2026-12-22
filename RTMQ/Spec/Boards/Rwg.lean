import RTMQ.Spec.Boards.Common
namespace RTMQ.Spec
-- RWG §CDS, §SBG and §Frequency and Amplitude Ramping.
abbrev ToneTable := Vector (Vector Word 128) 11
structure RwgCaps where
  tonesPerPort : Nat := 32
  maxRampOrder : Fin 4 := 3
  deriving DecidableEq, Repr
/-- RWG-F1, one static tone per RF port (RWG manual, Module Options). -/
def RwgCaps.f1 : RwgCaps := ⟨1, 0⟩
abbrev RwgCaps.basic := RwgCaps.f1
/-- RWG-F1 with the -S option for linear frequency and amplitude ramps. -/
def RwgCaps.f1S : RwgCaps := ⟨1, 1⟩
/-- RWG-F16-M-SP using the fixed SBG-to-port assignment modeled here.
The -M option also permits programmable routing in hardware. -/
def RwgCaps.f16MSP : RwgCaps := ⟨16, 3⟩
def RwgCaps.full : RwgCaps := {}
structure RwgState (caps : RwgCaps := {}) extends Gpio where
  markOwned : Word := 15
  marks : Word := 0
  pdm : Word := 0x1111
  tones : ToneTable := .replicate 11 (.replicate 128 0)
  captured : Vector (Option (Vector Word 11)) 128 := .replicate 128 none
  (strobeReady portReady : Vector Nat 4 := .replicate 4 0)
private def toneAddr (a : CsrAddr) := pofAddr ≤ a && a ≤ ap3Addr
private def rwgSelector (a : CsrAddr) := if toneAddr a then fteAddr else a
instance {caps : RwgCaps} : BoardIO (RwgState caps) where
  cacheProfile := masterCache
  ledMask _ := 255
  selector _ := rwgSelector
  high e cs a :=
    let i := (cs.getD fteAddr.toNat 0).toNat
    if fteAddr ≤ a && a ≤ apeAddr then
      ((e.tones.getD (a.toNat-pofAddr.toNat) (.replicate 128 0)).getD i 0).extractLsb' 20 12
    else 0
  stage e cs a hi :=
    let i := (cs.getD fteAddr.toNat 0).toNat
    let row := a.toNat-pofAddr.toNat
    if fteAddr ≤ a && a ≤ apeAddr then
      let lane := e.tones.getD row (.replicate 128 0)
      {e with tones := e.tones.setIfInBounds row (lane.setIfInBounds i (replaceHigh (lane.getD i 0) hi))}
    else e
  kind _ a := if toneAddr a || a == cdsAddr || a == dioAddr then some .subfile
    else if [ttlAddr,sbgAddr,pdmAddr].contains a then some .flag else none
  get s e a trigger := do
    let b := bank s (rwgSelector a)
    if a == sbgAddr then return e.marks <<< 16
    if a == pdmAddr then return e.pdm
    if a == cdsAddr then
      guard (b < 18)
      return if b < 16 && b / 4 == b % 4 then -1 else 0
    if toneAddr a then
      guard (b % 32 < caps.tonesPerPort)
      return ← (← e.tones[a.toNat-0x24]?)[b]?
    if a == ttlAddr && trigger then return (← gpioGet s e.toGpio a true) ||| (e.marks &&& ~~~e.dio.getD 0 0)
    gpioGet s e.toGpio a trigger
  put s e a m v := do
    let b := bank s (rwgSelector a)
    if a == sbgAddr then
      guard (v &&& ~~~0xF3333 == 0)
      let marks := (v >>> 16) &&& 15
      guard (marks &&& ~~~e.markOwned == 0 && e.ttl &&& e.markOwned == 0)
      guard ((e.marks ^^^ marks) &&& e.dio.getD 0 0 == 0)
      let strobe (p : Nat) := (v >>> (4*p)) &&& 3 != 0
      guard ((List.range 4).all fun p => !strobe p || s.wallClock ≥ e.strobeReady.getD p 0)
      -- CHASSIS2_CALIBRATION §6: the second strobe failed at t = 13 and passed at t = 14.
      -- RWG §Frequency and Amplitude Ramping uses the same 14-cycle bound for routed tone writes.
      let readyAt := s.wallClock + parUpdCycles
      let nextStrobe := Vector.ofFn fun p => if strobe p then readyAt else e.strobeReady[p]
      let ready := Vector.ofFn fun p => if v.getLsbD (4*p.val) then readyAt else e.portReady[p]
      -- PAR_UPD samples the staged parameter words of every associated generator.
      let captured := if v &&& 0x1111 == 0 then e.captured else Vector.ofFn fun i =>
        if i.val % 32 < caps.tonesPerPort && v.getLsbD (4*(i.val / 32)) then
          some (Vector.ofFn fun row => e.tones[row][i])
        else e.captured[i]
      return {e with
        trace := ← recordCommit e.trace ⟨s.wallClock,a,m,v,none⟩, marks := marks,
        captured := captured, portReady := ready, strobeReady := nextStrobe}
    if toneAddr a then
      guard (b < 128 && b % 32 < caps.tonesPerPort && s.wallClock ≥ e.portReady.getD (b / 32) 0)
      let limit := caps.maxRampOrder.val
      if ft0Addr ≤ a && a ≤ ft3Addr then guard (a.toNat - ft0Addr.toNat ≤ limit)
      if ap0Addr ≤ a then guard (a.toNat - ap0Addr.toNat ≤ limit)
      if a == fteAddr || a == apeAddr then
        let order := ((v >>> 25) &&& 7).toNat
        guard ([0,1,2,4].contains order && (if order == 4 then 3 else order) ≤ limit)
        guard ((v >>> 28) >>> (limit + 1) == 0)
      let row := a.toNat - pofAddr.toNat
      let value := if a == pofAddr || a ≥ ap0Addr then v &&& 0xFFFFF else v
      return {e with tones := e.tones.set! row ((← e.tones[row]?).set! b value)}
    if a == cdsAddr then return ← none
    if a == pdmAddr then return {e with pdm := v &&& 0x7777}
    return {e with toGpio := ← gpioPut s e.toGpio a m v 15 e.markOwned}
abbrev RwgExt (caps : RwgCaps := {}) := CohExt (RwgState caps)
end RTMQ.Spec
