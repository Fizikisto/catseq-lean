import Pipeline.RTMQ.Deployment.Table
import CatSeq.DSL.RTDef
import CatSeq.DSL.Buffer
import CatSeq.DSL.Entry

namespace Tests.Deployment
open CatSeq RTMQ.IR RTMQ.Spec

abbrev rack : Rig :=
  ⟨#[⟨.master,0,fun _ => 0⟩,⟨.master,0,fun _ => 0⟩,
     ⟨.flex Flex.installed,0,fun _ => 0⟩,⟨.master,0,fun _ => 0⟩]⟩

def addresses : AddressMap rack :=
  ⟨fun i => if i == 2 then ⟨1,7⟩ else ⟨0,if i == 0 then 7 else Fin.ofNat 65535 i.val⟩,by decide⟩

def wire : CommandLink rack :=
  ⟨.master 0 (p := 8),.master 0 (p := 9),{board := 2,source := .gpio 0},
    {board := 2,source := .gpio 1}⟩

def fabric (link : SyncLink := .rtlink) : Except String (SyncFabric rack) :=
  SyncFabric.ofRoutes 0 [(1,⟨link,{},0,0,40,0⟩)] 65535 5 8

def dac : DA8Out rack := ⟨2,0,rfl⟩
def samples : Source.Buffer rack .constant 20 .dac := ⟨2,42⟩
def marker : TtlOut rack := .master 1 (p := 10)

rtdef step (x : BitVec 20) := do
  DA8Out.commitAfter 3·us [(dac,.lit x)]

rtdef memoryOnly := do
  discard (samples.load 0)

rtdef counterOnly := do
  samples.forEachIndex (fun _ => wait 1·us) (some 2·us)

rtdef mixed := do
  ifRT (r := rack) (.gpio 0) (dac.load (.lit 2)) marker.high

rtdef coordinated := do
  marker.high
  (TtlOut.master (r := rack) 0 (p := 11)).low

rtdef plain := do (wait 1·us : Source.Builder rack (Source.arguments []) Unit)

rtdef remoteArg := fun (x : .dac) => do dac.load x
rtdef remoteResult := do return ← samples.load 0

rtdef inactive := do
  (TtlOut.master (r := rack) 3 (p := 10)).high

rtdef busy := do wire.data.high

open Source.Transport in
private def transports (plan : DeploymentPlan rack) : Except String Unit := do
  let ports : List Port := [.indexed,.frame true,.frame false,.detached,.deployment,.template]
  let check (q : Source.Invocation rack) (accepted : List Port) := do
    let site ← q.bindContract
    for port in ports do
      unless (selectFixed port q site).isOk == accepted.contains port do
        throw "wrong fixed CALL transport"
  let p : Source.MasterPulse rack := ⟨`Lab.burst,0,rfl,8,10,100,124⟩
  let pureFn : Source.Callable ⟨#[]⟩ [] [] := ⟨⟨"pure"⟩,.ok ⟨.wait (.fixed 1·us),()⟩⟩
  check (.wired (Source.request plain ())) [.indexed,.frame true,.frame false,.deployment]
  check (.wired (Source.request remoteArg 5)) [.indexed,.frame true,.deployment]
  check (.wired (Source.request remoteResult ())) [.indexed,.frame true,.deployment]
  check (.compute 1 (Source.request pureFn ())) [.indexed,.deployment]
  check (.periods plain 0 2·us) [.indexed,.deployment]
  check (.periods plain 3 2·us) [.indexed,.deployment]
  check (.register plain () ()) [.frame true,.frame false]
  check (.imported p) [.indexed,.detached]
  check (.command ⟨`Lab.step,2,0,1·us,{},"id"⟩) [.deployment]
  let choose (port : Port) (q : Source.Invocation rack) :
      Except String (Fixed rack (Source.arguments []) port) := do
    selectFixed port q (← q.bindContract)
  let closed := Source.Invocation.wired (Source.request plain ())
  let .projected .. ← choose (.frame true) closed | throw "Master lost projection"
  let .localService (.bind (ps := []) (ts := []) _ _ _ _) ← choose (.frame false) closed
    | throw "local frame lost empty register tuples"
  let .empty ← choose .deployment (.periods plain 0 2·us) | throw "zero trips required placement"
  let .candidate _ false _ _ ← choose .deployment (.periods plain 3 2·us)
    | throw "periodic service missing local placement obligation"
  let arg := Source.Invocation.wired (Source.request remoteArg 5)
  let .error "not a register service" :=
      Source.checkEntryFlow (r := rack) 2 {} (.invoke arg (← arg.bindContract))
    | throw "local dataflow accepted an open wired transfer"
  let range : Template.Field := ⟨"width",.duration 400·ns,.duration 1·us⟩
  let width : Template.Time Template.Schema.empty := .fixed 400·ns
  for port in ports do
    unless (selectWidth port p range width 5).isOk == (port == .template) do
      throw "wrong variable CALL transport"
  let bad : TaskTable rack := ⟨#[("width",p.callFor range (.lit 400·ns))]⟩
  unless (plan.elaborate bad matches .error "[width] imported width service requires a template caller") do
    throw "deployment deferred a symbolic transfer"

private def classification (plan : DeploymentPlan rack) : Except String Unit := do
  let classify (p : DeploymentPlan rack) (q : Source.Invocation rack) := do
    p.classify (← Source.Transport.selectFixed .deployment q (← q.bindContract))
  let pureFn : Source.Callable ⟨#[]⟩ [] [] := ⟨⟨"pure"⟩,.ok ⟨.wait (.fixed 1·us),()⟩⟩
  let compute := Source.request pureFn ()
  let .primary ← classify plan (.compute 1 compute) | throw "lost explicit placement"
  if (classify plan (.compute 2 compute)).isOk then throw "implicit remote compute"
  for c in [step 5,memoryOnly,counterOnly] do
    let .receiver l ← classify plan (.wired (Source.request c ())) | throw "unplaced remote"
    unless l == wire do throw "wrong route"
  for c in [coordinated,plain] do
    let .primary ← classify plan (.wired (Source.request c ())) | throw "misplaced local"
  for c in [mixed,inactive,busy] do
    if (classify plan (.wired (Source.request c ()))).isOk then throw "invalid CALL placement"
  let zero : ProgramM rack Unit := forRT 0 (call inactive ()) (some 1·us)
  let one : ProgramM rack Unit := forRT 1 (call inactive ()) (some 1·us)
  let batch (body : ProgramM rack Unit) := plan.elaborate ⟨#[("inactive",body)]⟩
  discard (batch zero)
  if (batch one).isOk then throw "nonempty periodic CALL lost its inactive board"
  if (classify plan (.register plain () ())).isOk then throw "deployment accepted register transfer"
  let detached : Source.MasterPulse rack := ⟨`Lab.burst,0,rfl,8,10,100,124⟩
  if (classify plan (.imported detached)).isOk then throw "deployment accepted detached import"
  let q := Source.Invocation.wired (Source.request coordinated ())
  let site ← q.bindContract
  let forged : Source.UserBlock rack (Source.arguments []) :=
    .emit (.external (.invoke q site) site.value.duration {})
  let segment ← Source.ControlIR.timed forged
  unless (plan.resolveTimed segment matches .error "CALL effect mismatch") do
    throw "deployment accepted altered CALL usage"
  let disconnected ← DeploymentPlan.check addresses plan.primary [.single 2] []
  if (classify plan (.wired (Source.request remoteArg 5))).isOk ||
      (classify plan (.wired (Source.request remoteResult ()))).isOk ||
      (classify disconnected (.wired (Source.request (step 5) ()))).isOk then
    throw "unsupported remote signature or missing route"

private def tables (p : DeploymentPlan rack) : Except String Unit := do
  let publish (count : Nat) := do
    let bodies ← (List.range count).mapM fun i => do
      return (← (step (BitVec.ofNat 20 i)).body).region
    DeploymentPlan.FunctionTable.publish wire bodies
  let full ← publish 16
  unless full.bodies.length == 16 do throw "wrong capacity"
  if (publish 17).isOk then throw "command overflow"
  let b := (← (step 11).body).region
  if (DeploymentPlan.FunctionTable.publish wire [b,b]).isOk then throw "ambiguous command"
  if (p.elaborate ⟨#[("body",call (step 11) ())]⟩).isOk then throw "unpublished command"
  let bad : TaskTable rack := ⟨#[("bad",call mixed ())]⟩
  if (p.elaborate bad).isOk then throw "unknown route"

def check : Except String Unit := do
  let main ← fabric
  let plan ← DeploymentPlan.check addresses main [.single 2] [wire]
  transports plan
  classification plan
  tables plan
  unless (plan.owner 1).map SyncFabric.leader == some 0 &&
      (plan.owner 2).map SyncFabric.leader == some 2 && (plan.owner 3).isNone do
    throw "incorrect active domains"
  let split ← AddressMap.check (r := rack) fun i => ⟨i.val,7⟩
  if (DeploymentPlan.check split main [] []).isOk ||
      (DeploymentPlan.check addresses main [.single 1] []).isOk ||
      (DeploymentPlan.check addresses main [] [wire]).isOk ||
      (DeploymentPlan.check addresses (← fabric .ttlTrigger) [.single 2] [wire]).isOk then
    throw "accepted invalid domain membership, barrier alias or RTLink route"
  for bad in [[wire,wire],[{wire with clock := wire.data}],
      [{wire with dataIn := wire.clockIn}],[{wire with data := .master 1 (p := 9)}],
      [{wire with dataIn := {board := 1,source := .gpio 1}}]] do
    if (DeploymentPlan.check addresses main [.single 2] bad).isOk then
      throw "accepted ambiguous link or reused pin"

end Tests.Deployment
