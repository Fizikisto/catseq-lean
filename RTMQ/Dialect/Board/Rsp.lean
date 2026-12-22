import RTMQ.Profile.Rsp

namespace RTMQ.IR
open RTMQ.Spec

def DspRegister.addr : DspRegister → CsrAddr
  | .muaInput => 0x31
  | .gain => 0x32
  | .offset => 0x33
  | .clampLow => 0x34
  | .clampHigh => 0x35
  | .mixA => 0x36
  | .mixB => 0x37
  | .mixControl => 0x38
  | .cnvInput => 0x39
  | .cnvControl => 0x3a
  | .kernel => 0x3b
  | .acuInput => 0x3c
  | .preloadLow => 0x3d
  | .preloadHigh => 0x3e

/-- Sampling obligation at a direct operation, an admitted CALL path or
an ordered symbolic packet. Routing alone preserves sampling. -/
def ServoAnchor.transition (active : Bool) : ServoAnchor → Except String Bool
  | .start => .ok true
  | .disable => .ok false
  | .route _ => .ok active
  | .hold => if active then .ok false else .error "hold requires a sampling channel"

theorem ServoAnchor.hold_iff (active : Bool) :
    transition active .hold = .ok false ↔ active := by cases active <;> simp [transition]

def ServoAnchor.addr : ServoAnchor → CsrAddr
  | .route _ => rfgInpAddr
  | _ => dgtCfgAddr

structure ServoWrite where
  bank : Fin 2
  addr : CsrAddr
  value : Word
  deriving DecidableEq, Repr

/-- Source connectivity starts at both physical RF ports. Walking the eight
    supported DSP outputs with a visited set also handles feedback cycles. -/
private def reachable (lanes : Vector RspLane 2) (goal : Nat) : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, seen, src => Id.run do
    if src == goal then return true
    if seen.contains src then return false
    let bank := src % 8
    let some l := lanes[bank]? | return false
    let inputs : List CsrAddr := match src / 8 with
      | 3 => [muaAddr] | 4 => [mixAddr,0x37] | 5 => [cnvAddr] | 6 => [acuAddr] | _ => []
    return inputs.any fun a => reachable lanes goal fuel (src :: seen) (((l.reg a) >>> 20).toNat % 64)

/-- A stopped local DGT can release its own MUA with one final write-triggered
    route. Only its ordered MUA preload may precede that latch. A cross-bank
    consumer, another gate write, or a missing final latch ends the transaction. -/
private def endsWithLocalLatch (bank : Fin 2) : List ServoWrite → Bool
  | [] => false
  | w :: tail => w.bank == bank &&
    (if w.addr == rfgInpAddr then w.value == (BitVec.ofNat 32 (0x18 + bank.val) <<< 20)
     else rspSelector w.addr == muaAddr && endsWithLocalLatch bank tail)

/-- Bank-local register transfer. Cross-bank routing must be checked
on the merged issue stream, where both branches are visible. -/
def ServoWrite.store (w : ServoWrite) (l : RspLane) : RspLane := Id.run do
  if w.addr == dgtCfgAddr then return {l with gate := w.value}
  if w.addr == rfgInpAddr then return {l with route := w.value}
  if w.addr == 0x3b then return {l with kernel := l.kernel.push w.value}
  let l := if w.addr == 0x3a && w.value.getLsbD 17 then {l with kernel := #[]} else l
  let l := if w.addr == 0x3d then {l with preload := (l.reg 0x3e).truncate 8 ++ w.value} else l
  return {l with regs := l.regs.set! (w.addr.toNat-0x31) w.value}

private def ServoWrite.check (w : ServoWrite) (lanes : Vector RspLane 2) (following : List ServoWrite) : Except String Unit := do
  let l := lanes[w.bank]
  if w.addr == dgtCfgAddr || w.addr == rfgInpAddr then return ()
  let group := rspSelector w.addr
  let unit := (if group == muaAddr then 0x18 else if group == mixAddr then 0x20
    else if group == cnvAddr then 0x28 else 0x30) + w.bank.val
  unless l.gate == 0 do throw s!"DSP {w.addr.toNat} bank {w.bank} sampling active"
  for i in List.finRange 2 do
    let route := lanes[i].route
    let valid := (route >>> 28).toNat
    if valid != 0 && reachable lanes unit 9 [] ((route >>> 20).toNat % 64) then
      unless i == w.bank && group == muaAddr && valid == i.val+1 &&
          endsWithLocalLatch i following do
        throw s!"RF{i} live route reads DSP {unit}"
    for addr in [muaAddr,mixAddr,0x37,cnvAddr,acuAddr] do
      let inp := lanes[i].reg addr
      let valid := (inp >>> 28).toNat
      if valid != 0 && ((lanes[valid-1]?).all fun lane => lane.gate != 0) &&
          reachable lanes unit 9 [] ((inp >>> 20).toNat % 64) then
        throw s!"DSP input {addr.toNat} bank {i} reads active unit {unit}"

/-- Validate in actual issue order, including the final latch of a release. -/
def applyServoWrites (lanes : Vector RspLane 2) : List ServoWrite → Except String (Vector RspLane 2)
  | [] => return lanes
  | w :: tail => do
    w.check lanes tail
    applyServoWrites (lanes.set w.bank (w.store lanes[w.bank])) tail

/-- The cross-bank check can reject a sequence but cannot change its
per-bank configuration transfer. -/
theorem applyServoWrites_lane {a b : Vector RspLane 2} {xs : List ServoWrite}
    (ok : applyServoWrites a xs = .ok b) (ch : Fin 2) :
    b[ch] = xs.foldl (fun l x => if x.bank = ch then x.store l else l) a[ch] := by
  induction xs generalizing a with
  | nil =>
    change Except.ok a = (Except.ok b : Except String _) at ok
    cases ok
    rfl
  | cons x xs ih =>
    rw [applyServoWrites] at ok
    cases h : x.check a xs with
    | error e => rw [h] at ok; contradiction
    | ok v =>
      rw [h] at ok
      have recStep := ih (a := a.set x.bank (x.store a[x.bank])) ok
      rw [recStep,List.foldl_cons]
      by_cases same : x.bank = ch
      · subst ch; simp
      · have ne : x.bank.val ≠ ch.val := fun h => same (Fin.ext h)
        simp [same,ne]

def checkServoOrder (writes : List ServoWrite) : Except String Unit := do
  let mut high : Vector Bool 2 := .replicate 2 false
  for w in writes do
    if w.addr == 0x3e then high := high.set w.bank true
    if w.addr == 0x3d then
      unless high[w.bank] do throw s!"ACU {w.bank}: PRL requires preceding PRH"
      high := high.set w.bank false

/-- Reconstruct actual ordered effects since entry, independent of the encoder.
    Configuration atoms may move in time but cannot pass an active reader. -/
def rspRunWrites (entry exit_ : RspState) : Option (List ServoWrite) := do
  let cfg := exit_.configTrace.take (exit_.configTrace.length-entry.configTrace.length)
  let anchors := (exit_.trace.take (exit_.trace.length-entry.trace.length)).filter
    fun e => e.addr == rfgInpAddr || e.addr == dgtCfgAddr
  let events := (cfg ++ anchors).mergeSort (fun x y => x.cycle ≤ y.cycle)
  events.mapM fun e => do
    let n ← e.bank
    if h : n < 2 then return ⟨⟨n,h⟩,e.addr,e.value⟩ else none

def rspSafeRun (entry exit_ : RspState) : Bool := Id.run do
  let some writes := rspRunWrites entry exit_ | return false
  return (checkServoOrder writes).isOk && (applyServoWrites entry.lanes writes).isOk

inductive RspOp
  | ledSrc (value : BitVec 16) | extDio (mask value : Word) | extRead
  | extDds (value : Word) | extAdc (value : Word)
  | servo (bank : Fin 2) (anchor : ServoAnchor) (setup : List DspSetting := [])
  | dacInp (channel : Fin 6) (value : BitVec 20) | ovfRead | ovfEnable (mask : Word)

def RspOp.control (adc : Bool) (word : Word) : RspOp :=
  if adc then .extAdc word else .extDds word

end RTMQ.IR
