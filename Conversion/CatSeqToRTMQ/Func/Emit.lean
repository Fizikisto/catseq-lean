import RTMQ.Analysis.Servo
import Conversion.CatSeqToRTMQ.Func.Operands

namespace CatSeq
open RTMQ.Spec RTMQ.IR

private def captureTone (c : RfChan r) (t : SymbolicTone) (covered : Bool) : SubM (.rwg c.caps) Unit :=
  if covered then c.localRt.anchor t else c.localRt.set t.freq t.amp t.phase t.phaseReset

private def encoded (f : RtInput Word) (args : List (Fin 8)) : SubM k (RtVal Freq) :=
  match f with
  | .expr e => RtVal.reg <$> e.reg args
  | .literal w => RtVal.reg <$> (RtExpr.word w).reg args

private def emitTone (c : RfChan r) (op : RtToneOp) (args : List (Fin 8)) (skip : Bool) :
    SubM (.rwg c.caps) Unit := do
  let linear (dst : Source.LinearTarget (RtVal Freq) (RtVal Amp)) (d : Duration) :
      SubM (.rwg c.caps) Unit := do
    let t ← c.localRt.known
    let (f,a) := dst.resolve t.freq t.amp
    discard (c.localRt.beginRamp f a d)
  let sh := (← get).operands
  let bits := Source.portMask c.port
  match op with
  | .set f a p reset => captureTone c ⟨← f.lower args c.passFactor, ← a.lower args 1, ← p.lower args 1,reset⟩ skip
  | .setFtw f a p reset => captureTone c ⟨← encoded f args, ← a.lower args 1, ← p.lower args 1,reset⟩ skip
  | .rampFtw f d => linear (.frequency (← encoded f args)) d
  | .update _ => throw "unresolved RF patch in fixed CALL"
  | .ramp dst d => linear (← dst.mapM (·.lower args c.passFactor) (·.lower args 1)) d
  | .finish => captureTone c (← c.localRt.known (finish := true)) skip
  | .stage .. | .smooth .. | .stop .. => throw "unsupported realtime tone operation"
  | .gate on entry =>
    if entry == .closed then
      unless sh.device.pdmAt bits == some (1 <<< (4*c.port.val)) do
        throw "PDM pulse requires a closed port"
    if entry matches .bank _ then
      unless c.safety == .muteOnStop do throw "protected bank needs a resident entry"
    if on then c.localRt.on else c.localRt.off

def RtCommand.emit (cmd : RtCommand r) (args : List (Fin 8)) {issue} {rest : List (RtCommand r × Int)}
    (role : {covered : Bool // CaptureRole.Valid .fixed cmd issue rest covered}) :
    SubM r.boards[cmd.board].kind Unit :=
  match cmd with
  | .rf c op => c.kindEq.symm ▸ emitTone c op args role.val
  | .ttl c v => do c.localRt.set (← v.lower args 1)
  | .dac c v => c.kindEq.symm ▸ (do c.localRt.set (← v.lower args 1) : SubM .rsp Unit)
  | .feedback c edge =>
    let (a,setup) := Feedback.edgePlan c.channel edge
    c.kindEq.symm ▸ SubM.emitOp (.servo c.channel a setup)
  | .servo c a setup => c.kindEq.symm ▸ SubM.emitOp (.servo c.channel a setup)
  | .flags _ h adc w => h.symm ▸ SubM.emitOp (k := .rsp) (.control adc w)
  | .sample _ h tick => do
    let v ← h.symm ▸ SubM.readGpioInput
    modify fun s => {s with gpioSamples := (tick,v) :: s.gpioSamples}

end CatSeq
