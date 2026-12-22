import CatSeq.DSL.MonadProgram.Basic
import CatSeq.Dialect.Device.Operation

namespace CatSeq
open RTMQ.Spec RTMQ.IR

/-- The same channel methods accept physical values at a point and typed
operands while building a source block. The monad fixes the operand family. -/
class MonadDevice (r : outParam Rig) (V : outParam (Source.Ty → Type)) (m : Type → Type)
    extends MonadTiming m where
  literal : {t : Source.Ty} → t.Value → V t
  emit : Source.Op r V → m Unit
  pulse : TtlOut r → Duration → m Unit

  compound : Compound r V → m Unit

instance [MonadDevice r V m] : MonadDevice r V (ReaderT ρ m) where
  literal := MonadDevice.literal (m := m)
  emit op := fun _ => MonadDevice.emit op
  pulse t d := fun _ => MonadDevice.pulse t d
  compound c := fun _ => MonadDevice.compound c

instance [MonadDevice r V m] : MonadDevice r V (ExceptT ε m) where
  literal := MonadDevice.literal (m := m)
  emit op := liftM (MonadDevice.emit (m := m) op)
  pulse t d := liftM (MonadDevice.pulse (m := m) t d)
  compound c := liftM (MonadDevice.compound (m := m) c)

instance [MonadDevice r V m] [EmptyCollection ω] [Append ω] : MonadDevice r V (WriterT ω m) where
  literal := MonadDevice.literal (m := m)
  emit op := liftM (MonadDevice.emit (m := m) op)
  pulse t d := liftM (MonadDevice.pulse (m := m) t d)
  compound c := liftM (MonadDevice.compound (m := m) c)

section
variable {r : Rig} {V : Source.Ty → Type} {m : Type → Type} [MonadDevice r V m]

private abbrev lit {t : Source.Ty} (x : t.Value) : V t :=
  MonadDevice.literal (m := m) x

def TtlOut.set (c : TtlOut r) (v : V .bit) : m Unit := MonadDevice.emit (.ttl c v)
def TtlOut.high (c : TtlOut r) : m Unit := c.set (lit (m := m) true)
def TtlOut.low (c : TtlOut r) : m Unit := c.set (lit (m := m) false)
def TtlOut.pulse (c : TtlOut r) (width : Duration) : m Unit := MonadDevice.pulse c width

def DacOut.set (c : DacOut r) (v : V .dac) : m Unit := MonadDevice.emit (.dac c v)

def MonadDevice.emitStatic (op : Source.Op r Source.Ty.Value) : m Unit :=
  MonadDevice.emit (Id.run (op.mapM (W := V) (fun x => pure (lit (m := m) x))))

namespace RfBank

def on (b : RfBank r n) : m Unit :=
  MonadDevice.compound (.gate b true)

def off (b : RfBank r n) : m Unit :=
  MonadDevice.compound (.gate b false)

def setGrid (b : RfBank r n) (tones : List StaticTone) (clearUnused := true) : m Unit :=
  MonadDevice.compound (.grid b tones clearUnused)

def update (b : RfBank r n) (patches : List (Fin n × TonePatch)) : m Unit :=
  MonadDevice.compound (.patch b patches)

/-- Array position is the lane index. Omitted trailing lanes retain their state. -/
def updateArray (b : RfBank r n) (patches : Array TonePatch) : m Unit := do
  MonadTiming.check (patches.size ≤ n) "too many bank patches"
  b.update ((List.finRange n).filterMap fun k => patches[k.val]?.map (k, ·))

def rampAmp (b : RfBank r n) (targets : List (Fin n × Amp)) (d : Duration) : m Unit :=
  MonadDevice.compound (.ramp b targets d)

end RfBank

namespace RfChan

def pulse (ch : RfChan r) (width : Duration) : m Unit :=
  MonadDevice.compound (.pulse ch width)

def update (ch : RfChan r) (p : TonePatch) : m Unit :=
  MonadDevice.emitStatic (.rf ch (.update (.ofConcrete p)))

def on (c : RfChan r) : m Unit := MonadDevice.emit (.rf c (.gate true))
def off (c : RfChan r) : m Unit := MonadDevice.emit (.rf c (.gate false))

def set (c : RfChan r) (freq : V .frequency) (amp : V .amplitude)
    (phase : V .phase := lit (m := m) Phase.zero) (phaseReset := false) : m Unit :=
  MonadDevice.emit (.rf c (.set freq amp phase phaseReset))

def linearSegment (c : RfChan r) (target : Source.LinearTarget (V .frequency) (V .amplitude))
    (dt : V .duration) (advance : m Unit) : m Unit := do
  MonadDevice.emit (.rf c (.ramp target dt))
  advance
  MonadDevice.emit (.rf c .finish)

private def linear (c : RfChan r) (target : Source.LinearTarget (V .frequency) (V .amplitude))
    (dt : Duration) : m Unit :=
  linearSegment c target (lit (m := m) dt) (wait dt)

private def rampAxis (c : RfChan r) (target : RampTarget V) (dt : Duration)
    (maxStep : Option Duration) : m Unit := do
  if let some step := maxStep then
    MonadTiming.check (step > 0) "maxStep must be positive"
    if c.caps.maxRampOrder == 0 || target matches .amplitude _ .sqrtBlackman then
      return ← MonadDevice.compound (.sampled c target dt step)
  match target with
  | .frequency f => linear c (.frequency f) dt
  | .amplitude a .linear => linear c (.amplitude a) dt
  | .amplitude _ .sqrtBlackman => MonadTiming.check false "sqrtBlackman requires maxStep"

/-- Supply a positive maxStep to allow static frequency steps on F1 at a concrete point. -/
def rampFreq (c : RfChan r) (f : V .frequency) (dt : Duration)
    (maxStep : Option Duration := none) : m Unit :=
  rampAxis c (.frequency f) dt maxStep

/-- Native linear ramps stay native. Sampled curves require a concrete point and
    a positive bound on the interval between successive knots. -/
def rampAmp (c : RfChan r) (a : V .amplitude) (dt : Duration)
    (maxStep : Option Duration := none) (curve : AmpCurve := .linear) : m Unit :=
  rampAxis c (.amplitude a curve) dt maxStep

def ramp (c : RfChan r) (f : V .frequency) (a : V .amplitude) (dt : Duration) : m Unit :=
  linear c (.both f a) dt

abbrev rampTo := @ramp r V m _
abbrev rampFreqTo := @rampFreq r V m _
abbrev rampAmpTo := @rampAmp r V m _

end RfChan

def ServoOut.pidConfig (c : ServoOut r) (settings : List DspSetting) (route : Word) : m Unit :=
  MonadDevice.emit (.servo c (.route route) settings)

def ServoOut.pidStart (c : ServoOut r) : m Unit := MonadDevice.emit (.servo c .start [])
def ServoOut.pidHold (c : ServoOut r) : m Unit := MonadDevice.emit (.servo c .hold [])

namespace ServoOut

private def request (c : ServoOut r) (op : ServoIntent) : m Unit :=
  MonadDevice.emit (.feedback c (.commit op))

def freeze (c : ServoOut r) : m Unit := c.request .freeze
def blank (c : ServoOut r) : m Unit := c.request .blank
def restoreHeld (c : ServoOut r) : m Unit := c.request .restoreHeld
def showLive (c : ServoOut r) : m Unit := c.request .showLive
def setStatic (c : ServoOut r) (code : DdsAmplitudeCode) : m Unit := c.request (.setStatic code)
def setSetpoint (c : ServoOut r) (target : FeedbackTarget) : m Unit := c.request (.setSetpoint target)

def resumeFeedback (c : ServoOut r) : m Unit := do
  MonadProgram.lead ⟨RspOp.enableCycles⟩ (MonadDevice.emit (.feedback c .reconnect))
  c.request .resumeFeedback

def blankFor (c : ServoOut r) (d : Duration) : m Unit := do
  c.blank
  wait d
  c.restoreHeld

def pulseHeld (c : ServoOut r) (d : Duration) : m Unit := do
  c.request .pulseStart
  wait d
  c.blank

end ServoOut

def ServoOut.releaseSpacing (c : ServoOut r) : Duration :=
  ⟨RspOp.releaseCycles c.idleRoute⟩

def ServoOut.releaseSequence {f : Type → Type} [Monad f] (c : ServoOut r)
    (issue : ServoAnchor → f Unit) (space : Duration → f Unit) : f Unit := do
  issue .disable
  space c.releaseSpacing
  issue (.route c.idleRoute)

def ServoOut.pidRelease (c : ServoOut r) : m Unit :=
  c.releaseSequence (fun action => MonadDevice.emit (.servo c action [])) wait

def RspControl.setAdc (c : RspControl r) (word : Word) : m Unit := MonadDevice.emit (.flags c.board c.kindEq true (lit (m := m) word))
def RspControl.setDds (c : RspControl r) (word : Word) : m Unit := MonadDevice.emit (.flags c.board c.kindEq false (lit (m := m) word))

end

end CatSeq
