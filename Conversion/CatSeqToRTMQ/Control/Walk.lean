import CatSeq.Analysis.Plan
import RTMQ.Assembly.Control

namespace CatSeq.Source.ControlIR
open RTMQ.IR RTMQ.Assembly

/-- The emitter supplies the machine frame. The plan fixes the child exit.
Only structural control recurses. Parallel and offset spans stay intact for
timed placement. -/
abbrev Child (S : Type) := S → Code S

structure Emitter (r : Rig) (Γ : Scope) (E S : Type) where
  -- Controller and Experiment shell actions own a separate alphabet.
  batch : Epochs r (Block r Γ E) → Child S := fun _ _ => throw "unexpected timed shell operation"
  enter : ∀ {b : Block r Γ E} {k : ExitDemand}, Layout b k → S → Code S
  flush : S → Code S
  leaf : Block r Γ E → S → Code S
  monitor : Inbox r → Block r Γ E → Child S → S → Code S
  branch : JoinPolicy → Condition r Γ → Block r Γ E → Block r Γ E →
    Child S → Child S → S → ExitDemand → Code S
  iterate : Iteration r Γ → Option Duration → Block r Γ E → Block r Γ E →
    Child S → Child S → S → LoopObligations → Code S
  select : Selection r → Child S → Child S → Child S → S → ExitDemand → Code S

variable {r : Rig} {Γ : Scope} {E S : Type}

/-- Assembly sees a grouped plan. Child exits, timing boundaries and
register ownership have already been decided. -/
private def Emitter.emitTree (e : Emitter r Γ E S)
    {region : Block r Γ E} {after : ExitDemand} (plan : Part region after)
    (nested : Bool) (s : S) : Code S := do
  let result ← (match plan with
  | .timed stream => e.batch stream.chain s
  | .leaf node => do e.leaf region (← e.enter node s)
  | .monitor (box := box) (b := body) node child => do
    e.monitor box body (e.emitTree child false) (← e.enter node s)
  | .seq _ x y => do e.emitTree y true (← e.emitTree x true s)
  | .stage x | .located x => e.emitTree x true s
  | .choice (policy := policy) (test := test) (x := a) (y := b) (exit := exit) node _ yes no => do
    e.branch policy test a b (e.emitTree yes false) (e.emitTree no false) (← e.enter node s) exit
  | .select (src := src) node a b c => do
    e.select src (e.emitTree a false) (e.emitTree b false) (e.emitTree c false) (← e.enter node s) after
  | .loop (kind := kind) (period := period) (prep := prep) (body := body) node req _ a b => do
    e.iterate kind period prep body (e.emitTree a false) (e.emitTree b false) (← e.enter node s) req : Code S)
  if nested then return result else e.flush result

def Emitter.assemble (e : Emitter r Γ E S) {region : Block r Γ E}
    {clocked : Bool} (plan : FramePlan region clocked) : Child S :=
  e.emitTree plan.root false

end CatSeq.Source.ControlIR
