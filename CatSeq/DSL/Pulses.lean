import CatSeq.DSL.MonadProgram.Device

namespace CatSeq
open RTMQ.IR

section
variable {r : Rig} {m : Type → Type} {V : Source.Ty → Type} [MonadDevice r V m]

namespace TtlOut

def reset (c : TtlOut r) : m Unit := MonadDevice.emitStatic (.ttl c c.idleLevel)

abbrev shutdown (c : TtlOut r) : m Unit := c.low

end TtlOut

namespace RfChan

def forceOff (ch : RfChan r) : m Unit :=
  MonadDevice.compound (.forceOff ch)

def stage (c : RfChan r) (freq : Freq) (amp : Amp) (phase : Phase := .zero)
    (phaseReset := false) : m Unit :=
  MonadDevice.emitStatic (.rf c (.stage freq amp phase phaseReset))

def startLinearRamp (ch : RfChan r) (f : Freq) (a : Amp) (d : Duration) : m Unit :=
  MonadDevice.emitStatic (.rf ch (.ramp (.both f a) d))

def startSmoothRamp (ch : RfChan r) (f : Freq) (a : Amp) (d : Duration) : m Unit :=
  MonadDevice.emitStatic (.rf ch (.smooth f a d))

def stopRamp (ch : RfChan r) (target : Option StaticTone := none) : m Unit :=
  MonadDevice.emitStatic (.rf ch (.stop (target.map fun t => (t.freq,t.amp,t.phase))))

def smoothRamp (ch : RfChan r) (f : Freq) (a : Amp) (d : Duration) : m Unit :=
  do
    MonadDevice.emitStatic (.rf ch (.smooth f a d))
    wait d
    MonadDevice.emitStatic (.rf ch .finish)

abbrev smoothRampTo := @smoothRamp r m V _

def piecewise (ch : RfChan r) (segments : List PolySegment) : m Unit :=
  MonadDevice.compound (.piecewise ch segments)

def reset (c : RfChan r) : m Unit := MonadDevice.compound (.reset c)

def shutdown (c : RfChan r) : m Unit :=
  if c.safety == .muteOnStop then c.off else c.reset

end RfChan

namespace DacOut

def reset (c : DacOut r) : m Unit := MonadDevice.emitStatic (.dac c c.idleCode)

def shutdown (c : DacOut r) : m Unit := MonadDevice.emitStatic (.dac c 0)

end DacOut

namespace RfBank

def piecewise (b : RfBank r n) (knots : List (MultiPolyKnot n)) : m Unit :=
  MonadDevice.compound (.knots b knots)

end RfBank

def high (cs : List (TtlOut r)) : m Unit := cs.forM TtlOut.high

def low (cs : List (TtlOut r)) : m Unit := cs.forM TtlOut.low

def on (cs : List (RfChan r)) : m Unit := cs.forM RfChan.on

def off (cs : List (RfChan r)) : m Unit := cs.forM RfChan.off

end
end CatSeq
