import Conversion.CatSeqToRTMQ.Indexed.Ramp

namespace CatSeq.CompileM.SampledRamp
open RTMQ.Spec RTMQ.IR

/-- Emit the device plan in edge order. The terminal mode decides whether
a held endpoint is already present or a final explicit stop is needed. -/
def run (ch : RfChan r) (request : Expansion.Sweep) : CompileM r Unit := do
  hotPort ch.board ch.port
  protectRf (.carrier ch)
  let entry := (← wire (.generator ch.board ch.sbg)).sbg
  let rows ← liftM (Expansion.sweep ch entry request)
  for row in rows do
    match row with
    | .step dt next =>
      Core.wait dt
      if ← changed ch next then writeTone ch next
      else Internal.update (.generator ch.board ch.sbg) id
    | .curve poly lastSample =>
      stagePoly ch poly lastSample
      commitRf ch [.strobe ch]
      Core.wait poly.duration
  if (← active ch).segment?.isSome then stopRamp ch

end CatSeq.CompileM.SampledRamp
