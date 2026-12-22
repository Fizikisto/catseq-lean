import Conversion.CatSeqToRTMQ.Indexed.Core
import Conversion.CatSeqToRTMQ.Indexed.SampledRamp
import CatSeq.DSL.Pulses

namespace CatSeq.Pulses
open RTMQ.Spec RTMQ.IR CompileM

namespace Rwg

export CompileM (startLinearRamp startSmoothRamp stopRamp rampTo setStaticTone updateTone)

def rampFreqTo (ch : RfChan rig) (f : Freq) (d : Duration) : CompileM rig Unit := do
  rampTo ch f (← known ch).amp d

def rampAmpTo (ch : RfChan rig) (a : Amp) (d : Duration) : CompileM rig Unit := do
  rampTo ch (← known ch).freq a d

def smoothRampTo (ch : RfChan rig) (f : Freq) (a : Amp) (d : Duration) : CompileM rig Unit := do
  startSmoothRamp ch f a d
  CompileM.Core.wait d
  stopRamp ch

structure RampSegment where
  frequency : Freq
  amp : Amp
  duration : Duration
  smooth : Bool := false

def piecewisePolyRamp (ch : RfChan rig) (segments : List PolySegment) : CompileM rig Unit :=
  SampledRamp.run ch (.piecewise segments)

def piecewiseRamp (ch : RfChan rig) (segments : List RampSegment) : CompileM rig Unit := do
  hotPort ch.board ch.port
  let t ← known ch
  let (_, ss) := segments.foldl (fun (start, ss) s =>
    let next := ⟨s.frequency, s.amp, start.phase, false⟩
    (next, Expansion.segment start s.frequency s.amp s.duration s.smooth :: ss)) (t, [])
  piecewisePolyRamp ch ss.reverse

/-- One addressed port capture shared by exactly the lanes staged by this batch. -/
private def batch (xs : List (RfChan rig × α))
    (prep : RfChan rig → α → CompileM rig Bool) : CompileM rig Unit := do
  let some (first, _) := xs.head? | return ()
  let mut updates := []
  let mut seen := []
  for (ch, x) in xs do
    require (ch.board == first.board && ch.port == first.port &&
      ch.sbgDelay.cycles == first.sbgDelay.cycles && !seen.contains ch.sbg)
      "incompatible tone batch"
    seen := ch.sbg :: seen
    if ← prep ch x then
      updates := {(RwgCommit.strobe first) with commitTarget := some ch.sbg} :: updates
  unless updates.isEmpty do commitRf first updates

structure ToneTarget where
  freq : Freq
  amp : Amp
  phase : Phase

def ToneTarget.static (t : ToneTarget) : StaticTone := ⟨t.freq, t.amp, t.phase, false⟩

private def dirtyStatic (ch : RfChan rig) (t : StaticTone) : CompileM rig Bool := do
  let dirty ← changed ch t
  if dirty then stageStatic ch t
  else Internal.update (.generator ch.board ch.sbg) id
  return dirty

def setMultiTone (xs : List (RfChan rig × ToneTarget)) : CompileM rig Unit := do
  require (!xs.isEmpty) "empty tone batch"
  batch xs fun ch t => dirtyStatic ch t.static

def setBankGrid (b : RfBank rig n) (tones : List StaticTone)
    (clearUnused := true) : CompileM rig Unit := do
  hotPort b.board b.port
  require (tones.length ≤ n) "too many bank tones"
  batch (Source.gridLanes b tones clearUnused) fun ch t => do
    let key := WireEndpoint.generator ch.board ch.sbg
    let entry := (← wire key).sbg
    -- Clearing requests zero even if the old frequency cannot be inherited.
    -- Establish the physical claim before reading that frequency.
    if t.isNone then
      require ((← Internal.requiredFloor ch) == 0)
        (if entry.unused then "cannot clear an unused protected lane" else "protected tone amplitude or phase reset")
    match ← liftM (Expansion.grid ch entry t) with
    | some target => dirtyStatic ch target
    | none =>
      modify fun s =>
        let uses := s.rf.uses.observe key (some 0)
        {s with rf.uses := {uses with unused := uses.unused.insert key ()}}
      Internal.update key id
      return false

def piecewiseBankRamp (b : RfBank rig n)
    (knots : List (MultiPolyKnot n)) : CompileM rig Unit := do
  hotPort b.board b.port
  let lanes ← liftM (Expansion.stops knots)
  for knot in knots do
    batch (Source.bankLanes b knot.lanes) fun ch s => do
      stagePoly ch s
      return true
    CompileM.Core.wait knot.duration
  batch (lanes.map fun k => (b.lane k, ())) fun ch _ => do
    stageStatic ch (← endpointTone ch)
    return true

def rfOn (ch : RfChan rig) (lanes : List (Fin 128 × StaticTone) := []) : CompileM rig Unit := do
  protectRf (.carrier ch lanes)
  setPdm ch.board ch.kindEq ch.port ch.pdmDelay true

def rfOff (ch : RfChan rig) (flexible := false) : CompileM rig Unit := do
  require (ch.safety == .muteOnStop) "protected RF port cannot be muted"
  setPdm ch.board ch.kindEq ch.port ch.pdmDelay false flexible

def pulseEntry (ch : RfChan rig) : CompileM rig Unit := do
  require (ch.safety == .muteOnStop) "protected RF port cannot be pulsed"
  let e := WireEndpoint.rwgPdm ch.board ch.port
  if (← get).shadow.contains e then
    require ((← wire e).pdmSource == some 1) "PDM pulse requires a closed port"
  else
    modify fun s => {s with rf.uses := s.rf.uses.depend ch.board {cold := Source.portMask ch.port}}

def sbgTonePulse (ch : RfChan rig) (f : Freq) (a : Amp) (p : Phase)
    (width : Duration) : CompileM rig Unit := do
  positiveWidth width
  hotPort ch.board ch.port
  setTone ch f a p
  CompileM.Core.wait width
  setTone ch f .zero p

def gatedPulse (ch : RfChan rig) (f : Freq) (a : Amp) (p : Phase)
    (pre width post : Duration) : CompileM rig Unit := do
  positiveWidth width
  if pre.cycles > 0 then gate ch true
  CompileM.Core.wait pre
  setTone ch f a p (if pre.cycles == 0 then some true else none)
  CompileM.Core.wait width
  setTone ch f (.permille 0) p (if post.cycles == 0 then some false else none)
  CompileM.Core.wait post
  if post.cycles > 0 then gate ch false

end Rwg

end CatSeq.Pulses

namespace CatSeq
open RTMQ.Spec RTMQ.IR CompileM Pulses

/-- Concrete interpreter for the same operation family that is projected
into CALLs. The low-level CompileM primitives retain their physical guards,
calibrated placement and register state. -/
def Source.Op.run (atTime : Duration)
    (rest : List (Source.UserEvent r (Source.arguments []) × Duration)) : Source.Op r Source.Ty.Value → CompileM r Unit
  | .rf c op => do
    let establish (t : StaticTone) : CompileM r Unit := do
      let role ← liftM (CaptureRole.forward .point (.rf c op) (Source.heldLane c t) atTime rest)
      if role.val then
        -- Only the logical input changes. The ramp still owes every
        -- reload relative to the last physically committed axes.
        require (!(← rebindParked c)) "a parked rebind requires a physical capture"
        -- Admit the logical base before a possible fork join. The
        -- anchor always forwards, regardless of the dirty bit.
        discard (changed c t)
        Internal.update (.generator c.board c.sbg) fun w =>
          {w with sbg.active.tone := some (Source.carrierId c,t.mode)}
        return
      writeTone c t
    let execute : CompileM r Unit := match op with
    | .gate on entry => do
      if entry == .closed then Rwg.pulseEntry c
      if on then Rwg.rfOn c entry.lanes
      else Rwg.rfOff c
    | .set f a p reset => establish ⟨f,a,p,reset⟩
    | .setFtw .. | .rampFtw .. => throw "encoded tuning words require a CALL"
    | .stage f a p reset => stageStatic c ⟨f,a,p,reset⟩
    | .update patch => do
      if let some t ← patched c patch.concrete then establish t
    | .ramp dst dt => startRamp false c dst dt
    | .smooth f a dt => startSmoothRamp c f a dt
    | .stop (some (f,a,p)) => do
      require (← active c).segment?.isSome "no evolving ramp to stop"
      establish ⟨f,a,p,false⟩
    | .stop none | .finish => do
      require (← active c).segment?.isSome "no evolving ramp to stop"
      establish { (← endpointTone c) with phaseReset := false }
    -- A gate already records its only output in setPdm.
    if let .gate .. := op then execute else do
      let access := (Source.Op.rf c op).access
      let s ← get
      let history := EndpointHistory.mk s.rf.wiring s.latest
      discard (liftM (history.visit .fixed s.cursor access))
      execute
      -- A paired marker is part of the logical write footprint. Recording
      -- the access changes neither its level nor a parked generator entry.
      modify fun st => access.wires.foldl (fun acc e =>
        {acc with writes := acc.writes.insert e ()
                  shadow := acc.shadow.insert e ((acc.shadow.lookup e).getD {})})
        {st with latest := EndpointHistory.record st.latest s.cursor access}
  | .feedback c edge => do
    let (anchor,setup) := Feedback.edgePlan c.channel edge
    ordinary (.servo c anchor setup) false [⟨0,c.channel,edge⟩]
  | other => ordinary other

private def resetRf (c : RfChan r) : CompileM r Unit := do
  protectRf (.carrier c)
  let target := c.idleTone
  let w ← wire (.generator c.board c.sbg)
  match ← liftM (Expansion.reset c w.sbg) with
  | some dt =>
    CompileM.startLinearRamp c target.freq target.amp dt
    CompileM.Core.wait dt
    CompileM.stopRamp c (some target)
  | none =>
    if ← changed c target then writeTone c target
    else Internal.update (.generator c.board c.sbg) id

open Source Template in
def Compound.run : Compound r (Expr (arguments [])) → CompileM r Unit
  | .sampled c target dt step => do
    let b := Schema.empty.lowerBinding
    let actual ← match target with
      | .frequency f => pure (RampTarget.frequency (V := Ty.Value) (← liftM (f.host b)))
      | .amplitude a curve => pure (.amplitude (← liftM (a.host b)) curve)
    SampledRamp.run c (.sampled actual dt step)
  | .forceOff c => CompileM.forceOff c
  | .pulse .. | .gate .. | .patch .. | .ramp .. => throw "unnormalized compound"
  | .piecewise c xs => Rwg.piecewisePolyRamp c xs
  | .reset c => resetRf c
  | .grid b xs clear => Rwg.setBankGrid b xs clear
  | .knots b xs => Rwg.piecewiseBankRamp b xs

end CatSeq
