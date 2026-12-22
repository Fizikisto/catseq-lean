import Conversion.CatSeqToRTMQ.Device.Inbox
import Conversion.CatSeqToRTMQ.Indexed.Pulses
import Conversion.CatSeqToRTMQ.Indexed.Invocation
import CatSeq.DSL.MonadProgram

namespace CatSeq
open RTMQ.IR Source Template

namespace ProgramM
variable {r : Rig}

abbrev PointEvent (r : Rig) := Event r (arguments []) (UserOp r)

abbrev Upcoming (r : Rig) := List (PointEvent r × Duration)

/-- Interpret one source effect at the indexed device boundary. -/
def dispatch (b : Binding Schema.empty) (atTime : Duration) (rest : Upcoming r) : PointEvent r → CompileM r Unit
  | .device op => do (← liftM (op.eval b (fun i => Fin.elim0 i))).run atTime rest
  | .external op dt use => do
    let effect ← liftM op.summary
    unless effect.use == use do throw "inconsistent operation usage"
    unless effect.duration == dt do throw "inconsistent operation duration"
    match op with
    | .compound action => action.run
    | .invoke c site => c.issue site
    | .word _ => throw "local operation requires an entry"
  | .widthCall profile domain width gap => do
    nomatch ← liftM (Transport.selectWidth .indexed profile domain width gap)
  | .stamp _ => pure ()
  | .sync _ => throw "synchronization in a rigid scope"
  | _ => throw "use rtdef for device conditionals"

theorem dispatch_edge (b : Binding Schema.empty) (ch : TtlOut r) (v : Bool) :
    dispatch b t rest (.edge ch v) = CompileM.setTtl ch v := by
  funext s
  rfl

end ProgramM
end CatSeq
