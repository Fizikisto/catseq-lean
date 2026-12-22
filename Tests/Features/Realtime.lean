import Tests.CallProjection
import Tests.FixedService
import Tests.Reactive
import Tests.TypedCallable
import Tests.ErgonomicCall
import Tests.UnifiedCallContractV50
import Tests.UnifiedSeqMV50B
import Tests.UnifiedRTDefV50C

namespace Tests.Features.Realtime

def check : IO Unit := do
  TypedCallable.check
  CallProjection.check
  ErgonomicCall.check
  UnifiedCallContractV50.check
  UnifiedSeqMV50B.check
  UnifiedRTDefV50C.check
  unless UnifiedRTDefV50C.capturedWords do throw (IO.userError "projected ramp capture differs from integer reference")
  unless UnifiedRTDefV50C.hundredCalls do throw (IO.userError "repeated gate replay failed")

end Tests.Features.Realtime
