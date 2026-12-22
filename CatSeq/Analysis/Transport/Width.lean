import CatSeq.Dialect.Seq.Block

/-! Width admission is available before checking the clock of a definition.
Fixed site summaries require that clock. -/
namespace CatSeq.Source.Transport
open RTMQ.IR
variable {r : Rig}

inductive Port where
  | indexed
  | frame (master : Bool)
  | detached
  | deployment
  | template
  deriving DecidableEq

/-- Only a template can receive a duration expression. -/
inductive Variable (r : Rig) (s : Template.Schema) : Port → Type where
  | width (profile : MasterPulse r) (domain : Template.Field) (duration : Template.Time s)
      (reentry : Nat) : Variable r s .template

def widthError := "imported width service requires a template caller"

def selectWidth (port : Port) (p : MasterPulse r) (domain : Template.Field)
    (duration : Template.Time s) (reentry : Nat) : Except String (Variable r s port) :=
  match port with
  | .template => .ok (.width p domain duration reentry)
  | _ => .error widthError

theorem width_only {port : Port} (x : Variable r s port) : port = .template := by
  cases x
  rfl

end CatSeq.Source.Transport
