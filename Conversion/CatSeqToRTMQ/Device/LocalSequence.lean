import Conversion.CatSeqToRTMQ.Device.Ttl
import Conversion.CatSeqToRTMQ.Device.Linear
import Conversion.CatSeqToRTMQ.Device.Shadow
import Conversion.CatSeqToRTMQ.Device.RampWords
import Conversion.CatSeqToRTMQ.Device.SubM

namespace CatSeq
open RTMQ
open RTMQ.Spec RTMQ.IR RTMQ.Lowering
open RTMQ.RampMath

private def RtVal.literalBase : RtVal Word → RtVal Word → Option (Word × BitVec 20)
  | .const high, .const low => some (high,low.truncate 20)
  | _,_ => none

/-- A mixed stage bypasses the literal staging cache. Supply every
derivative selected by the actual pending control. Local ramps are at
most linear, so the upper two rows always carry zero when selected. -/
def SbgAxis.operands (axis : SbgAxis) (slope base : Operand) : Vector (Option Operand) 4 :=
  #v[some base, if axis.control.getLsbD 29 then some slope else none,
    if axis.control.getLsbD 30 then some (.literal 0) else none,
    if axis.control.getLsbD 31 then some (.literal 0) else none]

namespace SubM

def withStage (name : String) (action : SubM k α) : SubM k α := fun s => do
  let tag := s!"[{name} @ block {s.blocks.size}, statement {s.body.size}] "
  let (v,out) ← (action {s with label := s.label ++ tag}).mapError (tag ++ ·)
  return (v,{out with label := s.label})

private def checkBoard (i : Nat) : SubM k Unit := do
  let prior := (← get).board
  if prior.any (· != i) then throw "channel belongs to a different board"
  modify fun s => {s with board := some i}

private def wordReg : RtVal Word → SubM k VReg
  | .reg r => pure r
  | .const w => constImm w

private def operand : RtVal Word → SubM k Operand
  | .reg r => pure (.value r)
  | .const w => wordOperand w

private def freqWord (p : Nat) (signedInput : Bool) : RtVal Freq → SubM k (RtVal Word)
  | .reg v => pure (.reg v)
  | .const f => do
    let some w := f.toFtw? p | throw "RF frequency outside the tuning range"
    if signedInput && f.uHz > 0 && w.msb then throw "positive endpoint rounds beyond signed FT0"
    return .const w

private def ampWord : RtVal Amp → RtVal Word
  | .reg v => .reg v
  | .const a => .const (a.toAp0.zeroExtend 32)

private def phaseWord : RtVal Phase → RtVal Word
  | .reg v => .reg v
  | .const p => .const (p.toPof.zeroExtend 32)

/-- A channel interpreted in the current subroutine's local board frame. -/
structure LocalRf (rig : Rig) where
  channel : RfChan rig

private def LocalRf.validate (c : LocalRf rig) (t : SymbolicTone) : SubM (.rwg c.channel.caps) Unit := do
  checkBoard c.channel.board.val
  let bound := match t.amp with
    | .const a => RfUses.level a (some a) (!t.phaseReset)
    | .reg _ => 0
  modify fun s => {s with operands.ampBounds :=
    ((c.channel.sbg,bound) :: s.operands.ampBounds).eraseDups}
  if let .keepNominal floor _ := c.channel.safety then
    if (← get).operands.previouslyClosed.getLsbD c.channel.port.val then
      throw "subroutine switches a protected RF port"
    unless (← get).operands.device.pdmAt (Source.portMask c.channel.port) == some 0 do
      throw "resident source requires an established open PDM port"
    if t.phaseReset then throw "protected tone phase reset"
    let .const a := t.amp | throw "protected amplitude has no static lower bound"
    unless a.toAp0 != 0 && floor.toAp0 ≤ a.toAp0 do throw "protected tone amplitude"
    modify fun s => {s with operands.protectedPorts :=
      (c.channel.port :: s.operands.protectedPorts).eraseDups}

def LocalRf.known (c : LocalRf rig) (finish := false) : SubM (.rwg c.channel.caps) SymbolicTone := do
  checkBoard c.channel.board.val
  let s ← get
  let some t := (s.operands.frame c.channel.sbg).tone
    | throw s!"unknown RF tone at block {s.blocks.size}, statement {s.body.size}"
  if (← get).operands.staged.lookup c.channel.sbg |>.isSome then throw "uncommitted RF tone"
  liftM (SymbolicTone.input t finish)

private structure Coeff where
  control : Word := RwgControl.control 0
  word : RtVal Word := .const 0

private def coefficient (axis : RampAxis) (dt : Duration) (x y : RtVal Word)
    (physical : Option (Int × Nat × Nat)) : SubM k Coeff := do
  if let some (delta,mul,den) := physical then
    let some (control,w) := Linear.select axis.width mul den delta dt.cycles.toNat
      | throw "ramp coefficient out of range"
    return ⟨control,.const (w.zeroExtend 32)⟩
  if x == y then return {}
  let (s,r) ← linearSlope axis (← wordReg x) (← wordReg y) dt
  return ⟨RwgControl.control 1 s,.reg r⟩

def stageLiteral (fte ape f0 f1 a0 a1 phase : Word) : ToneSpec :=
  {fte, ape, ft0 := f0, ft1 := f1, ap0 := a0.truncate 20, ap1 := a1.truncate 20,
   pof := phase.truncate 20}

private def LocalRf.stage (c : LocalRf rig) (t : SymbolicTone) (f a : Coeff)
    (next : ToneState SymbolicTone SymbolicTone) :
    SubM (.rwg c.channel.caps) Unit := do
  c.validate t
  liftM (c.channel.checkControls f.control a.control)
  let sh := (← get).operands
  let idx := c.channel.sbg
  let fw ← freqWord c.channel.passFactor false t.freq
  let aw := ampWord t.amp
  let pw := phaseWord t.phase
  let (oldF,oldA) := (sh.frame idx).axes
  let freq := oldF.step c.channel.caps (RtVal.literalBase fw pw) f.control t.phaseReset
  let amp := oldA.step c.channel.caps (RtVal.literalBase (.const 0) aw) a.control false
  let fte := freq.control
  let ape := amp.control
  match fw,aw,pw,f.word,a.word with
  | .const f0,.const a0,.const p,.const f1,.const a1 =>
    emitOp (.rwgStage idx (stageLiteral fte ape f0 f1 a0 a1 p))
  | _,_,_,_,_ =>
    writeRwgToneData {
      sbg := idx, pof := some (← operand pw)
      fteBase := fte, apeBase := ape
      ft := freq.operands (← operand f.word) (← operand fw)
      ap := amp.operands (← operand a.word) (← operand aw)}

  let staged : SymbolicFrame := {tone := some next, axes := (freq,amp)}
  modify fun s => {s with operands := s.operands.stage idx staged}

private def LocalRf.commit (c : LocalRf rig) : RwgOp := .rwgCommit (1 <<< c.channel.port.val) 0 0 0

def LocalRf.set (c : LocalRf rig) (f : RtVal Freq) (a : RtVal Amp)
    (p : RtVal Phase := .const .zero) (phaseReset := false) : SubM (.rwg c.channel.caps) Unit := do
  let t := SymbolicTone.mk f a p phaseReset
  c.stage t {} {} (.held t)
  emitOp c.commit (· == c.channel.sbg)

/-- Validate an endpoint covered by a following capture at the same source time.
    Only the logical tone changes until the combined capture is emitted. -/
def LocalRf.anchor (c : LocalRf rig) (t : SymbolicTone) : SubM (.rwg c.channel.caps) Unit := do
  c.validate t
  let idx := c.channel.sbg
  modify fun s => {s with operands.active :=
    s.operands.active.insert idx {s.operands.frame idx with tone := some (.held t)}}

/-- Stage and commit the initial coefficients for a closed ramp. -/
def LocalRf.beginRamp (c : LocalRf rig) (dst : RtVal Freq) (amp : RtVal Amp) (dt : Duration) :
    SubM (.rwg c.channel.caps) SymbolicTone := do
  let t ← c.known
  let target := {t with freq := dst, amp := amp, phaseReset := false}
  c.validate target
  unless dt.cycles > 0 do throw "ramp duration must be positive"
  unless (← get).operands.device.pdmAt (Source.portMask c.channel.port) == some 0 do
    throw "ramp requires an established open PDM port"
  let pass := c.channel.passFactor
  let physicalF := match t.freq,dst with
    | .const x,.const y => some (y.uHz-x.uHz,RwgControl.freqMultiplier pass,RwgControl.clockUHz)
    | _,_ => none
  let physicalA := match t.amp,amp with
    | .const x,.const y => some ((y.toAp0.toNat : Int)-x.toAp0.toNat,1,1)
    | _,_ => none
  let f ← coefficient .frequency dt (← freqWord pass physicalF.isNone t.freq) (← freqWord pass physicalF.isNone dst) physicalF
  let a ← coefficient .amplitude dt (ampWord t.amp) (ampWord amp) physicalA
  c.stage {t with phaseReset := false} f a (.segment target)
  emitOp c.commit (· == c.channel.sbg)
  return target

def LocalRf.off (c : LocalRf rig) : SubM (.rwg c.channel.caps) Unit := do
  checkBoard c.channel.board.val
  unless c.channel.safety == .muteOnStop do throw "protected RF port cannot be muted"
  let board := (← get).operands.device
  unless board.unknown &&& ~~~(Source.portMask c.channel.port) == 0 do throw "unknown sibling PDM state"
  let w := board.pdm
  emitOp (.pdmWrite (← liftM (mergePdm w 0 (Source.portMask c.channel.port)
    (pdmValue c.channel.port false))))

def LocalRf.on (c : LocalRf rig) : SubM (.rwg c.channel.caps) Unit := do
  checkBoard c.channel.board.val
  let board := (← get).operands.device
  unless board.unknown &&& ~~~(Source.portMask c.channel.port) == 0 do throw "unknown sibling PDM state"
  let w := board.pdm
  emitOp (.pdmWrite (← liftM (mergePdm w 0 (Source.portMask c.channel.port) (pdmValue c.channel.port true))))

structure LocalDac (rig : Rig) where
  channel : DacOut rig

def LocalDac.set (d : LocalDac rig) (v : RtVal (BitVec 20)) : SubM .rsp Unit := do
  checkBoard d.channel.board.val
  match v with
  | .const n => emitOp (.dacInp d.channel.channel n)
  | .reg r => writeRspDacReg d.channel.channel r

structure LocalTtl (rig : Rig) where
  channel : TtlOut rig

def LocalTtl.set (c : LocalTtl rig) (v : RtVal UInt32) : SubM rig.boards[c.channel.pin.board].kind Unit := do
  let pin := c.channel.pin
  checkBoard pin.board.val
  match v with
  | .const w => emitOp (pin.write (w != 0))
  | .reg r =>
    let f := pin.fields
    let bits ← and_ (← neq_ r (.literal 0)) (← wordOperand f.level)
    let out ← if f.direction == 0 then pure bits else or_ bits (← wordOperand f.direction)
    writeGpioReg f.mask out

def LocalTtl.high (c : LocalTtl rig) := c.set (.const 1)
def LocalTtl.low (c : LocalTtl rig) := c.set (.const 0)

end SubM

def RfChan.localRt (c : RfChan rig) : SubM.LocalRf rig := ⟨c⟩
def TtlOut.localRt (c : TtlOut rig) : SubM.LocalTtl rig := ⟨c⟩
def DacOut.localRt (c : DacOut rig) : SubM.LocalDac rig := ⟨c⟩

end CatSeq
