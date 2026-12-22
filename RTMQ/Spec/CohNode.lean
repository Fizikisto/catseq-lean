import RTMQ.Spec.RtCore
import RTMQ.Spec.DataCache
namespace RTMQ.Spec
-- StdCohNode §FRM, §SCP and §CSRs for Timers. Frame array order is PL1, PL0, TAG, DST.
abbrev Frame := Vector Word 4
structure CohExt (B : Type) where
  board : B
  frm : Frame := .replicate 4 0
  sent : List (Nat × Frame) := []
  scp : Vector Word 4 := .replicate 4 0
  cache : DataCache := {}
  scratch : Vector Word 16384 := .replicate 16384 0
  tim : Word := 0
  deadline : Option Nat := none
  (clockOffset bgnStamp endStamp : BitVec 64 := 0)
  (clockLow clockHigh : Word := 0)
  led : Word := 0
class BoardIO (B : Type) where
  cacheProfile : CacheProfile := ⟨0,0⟩
  kind : B → CsrAddr → Option CsrClass
  selector : B → CsrAddr → CsrAddr := fun _ a => a
  ledMask : B → Word
  get : CoreState → B → CsrAddr → Bool → Option Word
  onRead : B → CsrAddr → Option B := fun b _ => some b
  high : B → Vector Reg 256 → CsrAddr → BitVec 12 := fun _ _ _ => 0
  stage : B → Vector Reg 256 → CsrAddr → BitVec 12 → B := fun b _ _ _ => b
  put : CoreState → B → CsrAddr → Word → Word → Option B
private def matchesMonitor (monitor value : Word) :=
  monitor.msb && monitor.extractLsb' 0 20 == value.extractLsb' 0 20
-- StdCohNode §Exception Flags (#1) and ISA §RSM: an enabled misaligned request stays pending.
private def codedEvent (s : NodeState (CohExt B)) (monitor value : Word) (release : Nat) :=
  if s.rsm.getLsbD 1 && matchesMonitor monitor value then
    resumeAt s s.wallClock release <|> some {s with pendingResume := true, resumeMisaligned := true, excFlags := s.excFlags ||| 2}
  else some s
def timerEvent (s : NodeState (CohExt B)) : Option (NodeState (CohExt B)) := do
  let deadline ← s.ext.deadline
  let u := {s with ext.deadline := none}
  if !s.rsm.getLsbD 2 then
    guard (deadline ≤ s.wallClock || s.holdAt.isSome)
    return {u with wallClock := max s.wallClock deadline, fetchAt := max s.fetchAt deadline}
  -- Expiration outside HOLD is a diagnostic fault, never a normal
  -- resume. Do not authorize a subsequent local fetch from that state.
  if s.holdAt.isNone && deadline ≤ s.wallClock then
    return {u with pendingResume := true, resumeMisaligned := true, excFlags := u.excFlags ||| 2}
  resumeAt u deadline
def settleTimer (s : NodeState (CohExt B)) (waitTimer : Bool) : Option (NodeState (CohExt B)) := Id.run do
  let some t := s.ext.deadline | return some s
  if t ≤ s.wallClock || (waitTimer && s.holdAt.isSome && s.rsm == 4) then return timerEvent s
  return some s
-- A data frame deposits both payload words before the tag monitor is sampled.
def receiveData (s : NodeState (CohExt B)) (arrival : Nat) (tag : BitVec 20) (hi lo : Word) (release : Nat := 0) :
    Option (NodeState (CohExt B)) := do
  guard (tag.toNat < 8192)
  let s ← settleTimer (← externalArrival s arrival) false
  let mem := (s.ext.scratch.set! (2*tag.toNat) hi).set! (2*tag.toNat+1) lo
  let s := {s with ext.scratch := mem}
  codedEvent s (s.ext.scp.getD 1 0) (tag.zeroExtend 32) release
private def cohGet [BoardIO B] (s : NodeState (CohExt B)) (a : CsrAddr) (trigger : Bool) : Option Word := do
  let e := s.ext
  let b := bank s.toCoreState (if a == wchAddr then wclAddr else a)
  if a == frmAddr then return ← e.frm[b]?
  if a == scpAddr then
    if b == 0 && trigger then return ← e.scratch[(e.scp.getD 0 0).toNat]?
    return ← e.scp[b]?
  if a == timAddr then return e.tim
  if a == ledAddr then return e.led
  if a == wclAddr || a == wchAddr then
    guard (b < 3)
    if !trigger then return if a == wchAddr then e.clockHigh else e.clockLow
    let now := e.clockOffset + BitVec.ofNat 64 s.wallClock
    let stamp ← #[now, e.bgnStamp, e.endStamp][b]?
    return if a == wclAddr then stamp.extractLsb' 0 32 else stamp.extractLsb' 32 32
  if a == dcfAddr then return e.cache.flags
  if a == dcaAddr then return ← e.cache.finalAddress s.wallClock
  if a == dcdAddr then
    if !trigger then return 0 -- Only full-mask DCD writes are accepted.
    return ← e.cache.read s.wallClock
  BoardIO.get s.toCoreState e.board a trigger
def frmMask (b : Nat) : Word :=
  if b == 3 then 0x01F0FFFF else if b == 2 then 0x007FFFFF else -1

def scpMask (b : Nat) : Word := if b == 1 || b == 2 then 0x800FFFFF else 0xFFFFF

private def cohPut [BoardIO B] (s : NodeState (CohExt B)) (a : CsrAddr) (m v : Word) (release : Nat) :
    Option (NodeState (CohExt B)) := do
  let e := s.ext
  let b := bank s.toCoreState (if a == wchAddr then wclAddr else a)
  if a == frmAddr then
    guard (b < 4)
    let fieldMask := frmMask b
    let frm := e.frm.set! b (v &&& fieldMask)
    return {s with ext.frm := frm, ext.sent := if b == 0 then (s.wallClock,frm)::e.sent else e.sent}
  if a == scpAddr then
    guard (b < 4 && (b != 0 || v.toNat < 16384))
    let fieldMask := scpMask b
    let u := {s with ext.scp := e.scp.set! b (v &&& fieldMask)}
    if b == 0 then return {u with csrReady := u.csrReady.set! a.toNat (s.wallClock+1+scratchReadGap)}
    return ← if b == 3 then codedEvent u (e.scp.getD 2 0) v release else some u
  if a == timAddr then
    -- Conservative admission boundary, not a claim that the device
    -- refuses the write. An unresolved wake can release the next HOLD.
    guard (!s.pendingResume && v.toNat ≥ timMinLoad)
    -- PHASE4 Chassis 2 ICH smoke: expiration is measured from the triggering CLO.
    let t := s.wallClock + v.toNat
    return {s with
      ext.tim := v, ext.deadline := some t, ext.bgnStamp := e.clockOffset + BitVec.ofNat 64 (s.wallClock+1),
      ext.endStamp := e.clockOffset + BitVec.ofNat 64 t}
  if a == ledAddr then return {s with ext.led := v &&& BoardIO.ledMask e.board}
  if a == wchAddr then
    guard (b < 3)
    return {s with ext.clockHigh := v}
  if a == wclAddr then
    guard (b < 3)
    return {s with ext.clockLow := v, ext.clockOffset := (e.clockHigh ++ v) - BitVec.ofNat 64 s.wallClock}
  if a == dcfAddr then
    return {s with ext.cache := ← e.cache.configure (BoardIO.cacheProfile (B := B)) v}
  if a == dcaAddr then
    return {s with ext.cache := ← e.cache.select (BoardIO.cacheProfile (B := B)) s.wallClock v}
  if a == dcdAddr then
    guard (m == -1)
    return {s with ext.cache := ← e.cache.write s.wallClock v}
  return {s with ext.board := ← BoardIO.put s.toCoreState e.board a m v}

instance [BoardIO B] : Peripherals (CohExt B) where
  kind e a := if [frmAddr, scpAddr, wclAddr, wchAddr].contains a then some .subfile
    else if a == timAddr || a == dcaAddr then some .numeric
    else if a == ledAddr || a == dcfAddr || a == dcdAddr then some .flag else BoardIO.kind e.board a
  selector e a := if a == wchAddr then wclAddr else BoardIO.selector e.board a
  onRead e a := do return {e with board := ← BoardIO.onRead e.board a}
  high e cursor a :=
    let b := (cursor.getD a.toNat 0).toNat
    if a == timAddr then e.tim.extractLsb' 20 12
    else if a == frmAddr then (e.frm.getD b 0).extractLsb' 20 12
    else if a == scpAddr then (e.scp.getD b 0).extractLsb' 20 12
    else if a == wclAddr then e.clockLow.extractLsb' 20 12
    else if a == wchAddr then e.clockHigh.extractLsb' 20 12
    else if a == dcfAddr then e.cache.flags.extractLsb' 20 12
    else BoardIO.high e.board cursor a
  stage e cursor a hi :=
    let b := (cursor.getD a.toNat 0).toNat
    if a == timAddr then {e with tim := replaceHigh e.tim hi}
    else if a == frmAddr then
      {e with frm := e.frm.setIfInBounds b (replaceHigh (e.frm.getD b 0) hi &&& frmMask b)}
    else if a == scpAddr then
      {e with scp := e.scp.setIfInBounds b (replaceHigh (e.scp.getD b 0) hi &&& scpMask b)}
    else if a == wclAddr then {e with clockLow := replaceHigh e.clockLow hi}
    else if a == wchAddr then {e with clockHigh := replaceHigh e.clockHigh hi}
    else if a == dcfAddr then {e with cache.flags := replaceHigh e.cache.flags hi}
    else if a < 0x16 then e
    else {e with board := BoardIO.stage e.board cursor a hi}
  get := cohGet
  put := cohPut
  settle := settleTimer
end RTMQ.Spec
