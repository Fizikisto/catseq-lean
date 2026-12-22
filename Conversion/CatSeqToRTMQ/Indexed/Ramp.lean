import Conversion.CatSeqToRTMQ.Indexed.Rwg

namespace CatSeq.CompileM
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

def stagePoly (ch : RfChan rig) (s : PolySegment) (lastSample := false) : CompileM rig Unit := do
  hotPort ch.board ch.port
  require (← wire (.generator ch.board ch.sbg)).sbg.staged.isNone "uncommitted ramp entry"
  let floor ← Internal.requiredFloor ch
  let row ← liftM (Expansion.polynomial ch.passFactor floor s lastSample)
  modify fun st => {st with rf.uses := st.rf.uses.observe (.generator ch.board ch.sbg) (some row.bound)}
  stageDiff ch row.words row.mode

def startRamp (smooth : Bool) (ch : RfChan rig) (dst : Source.LinearTarget Freq Amp)
    (d : Duration) : CompileM rig Unit := do
  hotPort ch.board ch.port
  let t ← known ch
  let endValues := dst.resolve t.freq t.amp
  stagePoly ch (Expansion.segment t endValues.1 endValues.2 d smooth)
  commitRf ch [.strobe ch]

abbrev startLinearRamp (ch : RfChan rig) (f : Freq) (a : Amp) := startRamp false ch (.both f a)

abbrev startSmoothRamp (ch : RfChan rig) (f : Freq) (a : Amp) := startRamp true ch (.both f a)

def stopRamp (ch : RfChan rig) (target : Option StaticTone := none) : CompileM rig Unit := do
  require (← active ch).segment?.isSome "no evolving ramp to stop"
  let t ← endpointTone ch target
  writeTone ch {t with phaseReset := false}

def rampTo (ch : RfChan rig) (f : Freq) (a : Amp) (d : Duration) : CompileM rig Unit := do
  startLinearRamp ch f a d
  Core.wait d
  stopRamp ch

end CatSeq.CompileM
