import Tests.Composed
namespace Tests.ServiceLink
open CatSeq DeploymentPlan RTMQ RTMQ.IR RTMQ.Spec RTMQ.Lowering Deployment

def plan := MultiDomain.plan.toOption.get (by decide +kernel)
def setup := plan.publish [⟨`Lab.step,step 123⟩] (fun _ =>
  pure ((⟨[],pure (),pure ()⟩ : ReceiverConfig rack),Placement.bounds)) []
def library := setup.toOption.get (by decide +kernel)
def f := (library.lookup `Lab.step).toOption.get (by decide +kernel)
def script : ProgramM rack Unit := do
  wait 20·us
  call f ()
  wait 20·us
  call f ()
  wait 20·us
def code := plan.compile script [library.channel]

/-- Reduce the actual imports to published commands. The production
comparison stays intact, while the proof can leave the digest opaque. -/
private def last? : Source.Epochs rack (TaskBody rack) → Option (TaskBody rack)
  | .last r => some r
  | .sync .. => none

def block := (script.planned.toOption.get (by decide +kernel)).2
def region := (last? block.epochs).get (by decide +kernel)
def resolved := (plan.resolveEpoch region).toOption.get (by decide +kernel)
theorem single : block.epochs = .last region := by
  have h : last? block.epochs = some region := (Option.some_get _).symm
  generalize block.epochs = e at *
  cases e with
  | last r => exact congrArg _ (Option.some.inj h)
  | sync _ _ _ => contradiction

set_option maxRecDepth 5000 in
theorem actualRequests : resolved.remote = [⟨0,5000,wire,f⟩,⟨1,10750,wire,f⟩] := by rfl'
set_option maxRecDepth 5000 in
theorem same : library.channel.exports = [f] := by rfl'

theorem hit : library.channel.exports[f.code.val]? = some f := by
  rw [same,show f.code.val = 0 by decide +kernel]
  rfl

def item (t : Nat) := Demand.ofExport (link := wire) t (by decide +kernel)
  hit (by decide +kernel) (by decide +kernel)

def calls := [(item 5000).val,(item 10750).val]

theorem admitted : demands [library.channel] resolved = .ok calls := by
  have ok : resolved.requireRigid.isOk := by decide +kernel
  have rigid : resolved.requireRigid = .ok () := by
    cases h : resolved.requireRigid with
    | error => rw [h] at ok; contradiction
    | ok x => cases x;rfl
  simp only [demands,rigid,actualRequests,List.mapM_cons,List.mapM_nil,bind,Except.bind]
  rw [(item 5000).property,(item 10750).property]
  rfl

private theorem result {α} {a : Except String α} {x} (h : a.toOption = some x) : a = .ok x := by
  cases a with
  | ok y => exact congrArg _ (Option.some.inj h)
  | error => contradiction

def placed := ((plan.placeDemands [library.channel] resolved calls admitted).toOption.get
  (by decide +kernel))
private theorem link_ok : (DomainArtifact.compileScheduled plan.primary (placed.primary.elaborateForLink (master := some plan.primary.leader))).toOption.isSome := by
  decide +kernel

def mainImage := (DomainArtifact.compileScheduled plan.primary (placed.primary.elaborateForLink (master := some plan.primary.leader))).toOption.get link_ok

-- Project the body without reducing the entire publisher to recover Unit.
private theorem run_body {α} (a : Except String (Unit × α)) (ok : a.toOption.isSome) :
    a = .ok ((),(a.toOption.get ok).2) := by
  cases a with
  | error => contradiction
  | ok pair => cases pair with | mk u _ => cases u; rfl

def produced : {x : Standalone plan // code = .ok x} :=
  Standalone.witness (program := script) (body := block) (epoch := resolved) (last := placed)
    (image := mainImage) (channels := [library.channel]) (by decide +kernel) (result (by decide +kernel))
    (run_body script.planned (by decide +kernel)) single (result (Option.some_get _).symm) admitted
    (result (Option.some_get _).symm) (result (Option.some_get _).symm)

def obj := produced.val

theorem compiled : plan.compile script [library.channel] = .ok obj := produced.property

end Tests.ServiceLink
