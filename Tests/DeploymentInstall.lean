import Pipeline.RTMQ.Exports
import Pipeline.RTMQ.Experiment
import Pipeline.RTMQ.Deployment.Installation
import Tests.MultiDomain
import Tests.Host

namespace Tests.DeploymentInstall
open CatSeq DeploymentPlan RTMQ RTMQ.IR RTMQ.Spec Deployment MultiDomain

open Tests.Receiver (data exports)

#check_failure @CatSeq.DeploymentPlan.Receiver.bindExports
#check_failure fun (c _d : Channel rack) => {c with receiver := _d.receiver}
#check_failure fun (c : Channel rack) => {c with calibration := {c.calibration with allowEarly := 100}}
#check_failure fun (c _d : Channel rack) => {c with services := _d.services}

def images {p : DeploymentPlan rack} (b : Prepared p) (part := data) :
    Except String (Images p) := do
  let registered ← b.register idle entry abi
  registered.bind (← controller p) [part]

def evidence {p : DeploymentPlan rack} (a : Images p) (armed : Receiver.State) :
    Except String (List (Readback rack)) := do
  let [ch] := a.channels | throw "expected one receiver"
  let primary := a.primary.map fun (i,w) =>
    Readback.mk i (p.addresses.resolve i) 4 a.identity w none
  let rx := ch.receiver.entry
  return primary ++ [⟨rx.board,p.addresses.resolve rx.board,4,a.identity,rx.image.words,some armed⟩]

private def membership (p : DeploymentPlan rack) (ch : Channel rack) : Except String Unit := do
  let quiet : ProgramM rack Unit := wait 20·us
  let table : TaskTable rack := ⟨#[("quiet",quiet)]⟩
  let swapped := {wire with clock := wire.data, data := wire.clock}
  let changed := {wire with dataIn := {wire.dataIn with source := .gpio 2}}
  for q in [← DeploymentPlan.check addresses (.single 0) [] [],
            ← DeploymentPlan.check addresses (.single 0) [.single 2] [],
            ← DeploymentPlan.check addresses (.single 0) [.single 2] [swapped],
            ← DeploymentPlan.check addresses (.single 0) [.single 2] [changed]] do
    let .error "undeclared receiver link" := q.compile quiet [ch]
      | throw "standalone allowed foreign wiring"
    let .error "undeclared receiver link" := q.placeTasks (← q.elaborate table) [ch]
      | throw "task allowed foreign wiring"
  discard (p.compile quiet [ch])
  let a ← images (← p.placeTasks (← p.elaborate table) [ch])
  discard (a.admit 4 (← evidence a (← Receiver.launch ch.receiver)))

private def replayStep {p : DeploymentPlan rack} (a : Images p) :
    Except String (Nat × Array (Nat × Nat)) := do
  let [(_,words)] := a.primary | throw "missing primary"
  let [ch] := a.channels | throw "missing receiver"
  let initial ← Receiver.launch ch.receiver
  discard (a.admit 4 (← evidence a initial))
  for bad in [{initial with excEnable := 2},{initial with excFlags := 2}] do
    if (a.admit 4 (← evidence a bad)).isOk then throw "EXC at receiver admission"
  let s ← settle words {ext.board := {}}
  let s ← command words {s with ext.board.trace := []} 1 0
  let outputs := s.ext.board.trace.reverse
  let project := fun t : Nat => initial.wallClock + 500 + t + t / 200000
  let events : Array RTMQ.Lowering.ImageReplay.Event := outputs.toArray.map fun e => ⟨project e.cycle,.ttl e.value⟩
  let some rise := outputs.find? (fun e => e.mask.getLsbD 8 && e.value.getLsbD 8)
    | throw "missing clock"
  let armed := {initial with ext.node.board.gpio.extTtlIn := Tests.ClockData.levels events,ext.node.board.trace := #[]}
  let some awake := Spec.Flex.gpioArrival armed (project rise.cycle) 2 | throw "missed arrival"
  let stop ← Tests.ClockData.untilHold ch.receiver.entry.image.words awake
  return (rise.cycle,Receiver.latches stop)

private def publication (p : DeploymentPlan rack) (base : Published p) : Except String Unit := do
  let old ← base.lookup `Lab.step
  let client ← tasks base
  let plans ← p.elaborate client
  let same ← Receiver.provider p Placement.bounds
  let original ← images (← p.placeTasks plans [same.channel])
  let [ch] := original.channels | throw "missing channel"
  let rows ← evidence original (← Receiver.launch ch.receiver)
  let (rise,latches) ← replayStep original
  let #[(tick,123)] := latches | throw "wrong published step"
  let changed ← p.publish [⟨`Lab.step,step 124⟩,⟨`Lab.rotate,Receiver.rotation⟩] cfg [data]
  let widened ← Receiver.provider p {Placement.bounds with allowEarly := 100}
  for provider in [changed,widened] do
    let current ← provider.lookup `Lab.step
    unless current.contractId != old.contractId && current.code == old.code do
      throw "stale identity or changed slot"
    let .error "[short] stale command import" := p.placeTasks plans [provider.channel]
      | throw "stale task accepted"
    let .error "stale command import" := p.compile (invoke (call old ())) [provider.channel]
      | throw "stale standalone accepted"
    let a ← images (← provider.prepare (← tasks provider))
    if (a.admit 4 rows).isOk then throw "stale deployment admitted"
    let actual ← replayStep a
    let expected := if provider.channel.calibration == Placement.bounds then
      (rise,#[(tick,124)]) else (rise-100,#[(tick-100,123)])
    unless actual == expected do throw s!"unexpected published step {actual}"

def check : Except String Unit := do
  let p ← MultiDomain.plan
  let lib ← Receiver.provider p Placement.bounds
  membership p lib.channel
  publication p lib
  let b ← lib.prepare (← tasks lib)
  let long := invoke (call (← lib.lookup `Lab.rotate) ())
  let reg ← b.register idle entry abi
  let resident ← controller p
  let a ← reg.bind resident [data]
  let incompatible ← Primary.prepare p.primary idle p.addresses {abi with decision := 700}
    (fun i _ => ⟨(p.addresses.resolve i).node.castSucc,11,12⟩) 30 (some (adr p.primary))
  let .error "incompatible Experiment imports" := reg.bind incompatible [data]
    | throw "accepted selector from a different ABI"
  let again ← reg.bind resident [data]
  unless again.identity == a.identity && again.primary == a.primary do throw "unstable rebinding"
  let other ← AddressMap.check (r := rack) fun i =>
    let addr := p.addresses.resolve i
    {addr with space := addr.space+1}
  let moved ← Primary.prepare p.primary idle other abi
    (fun i _ => ⟨(other.resolve i).node.castSucc,11,12⟩) 30 (some (adr p.primary))
  let .error "Controller address map mismatch" := reg.bind moved [data]
    | throw "accepted foreign inventory"
  let [c] := a.channels | throw "missing receiver"
  let armed ← Receiver.launch c.receiver
  let rows ← evidence a armed
  discard (a.admit 4 rows)
  let [head,rx] := rows | throw "wrong count"
  for bad in [[head],[head,head],[rx,head],[{head with words := #[]},rx],
      [head,{rx with deployment := "other"}],[head,{rx with generation := 3}],
      [head,{rx with address := head.address}],[head,{rx with armed := none}],
      [head,{rx with words := rx.words.pop}],[head,{rx with armed := some {armed with rsm := 0}}],
      [head,{rx with armed := some {armed with ext.node.board.gpio.ttl := 0}}],
      [head,{rx with armed := some {armed with ext.node.cache.words := {}}}]] do
    if (a.admit 4 bad).isOk then throw "bad installation accepted"
  let subset ← lib.prepare ⟨#[("only",long)]⟩
  let #[(_,slot)] := subset.slots | throw "wrong slot count"
  let [f] := slot.frames | throw "missing frame"
  let next ← (← subset.register idle entry abi).bind resident [data]
  let [shared] := next.channels | throw "missing receiver"
  unless f.code == 1 && shared.receiver.entry.image.words == c.receiver.entry.image.words &&
      a.identity != next.identity do throw "renumbered receiver or unbound primary"
  if (next.admit 4 rows).isOk then throw "stale caller"
  discard (next.admit 4 (← evidence next armed))
  let changed ← reg.bind resident [{data with words := data.words.set! 0 123}]
  if changed.identity == a.identity || (changed.admit 4 (← evidence changed armed)).isOk then
    throw "stale point data"
  let modified ← Receiver.provider p {Placement.bounds with sampleLate := 4}
  let revised ← modified.prepare (← tasks modified)
  if (← images revised).identity == a.identity then throw "unbound delay envelope"
  let different : ProgramM rack Unit := wait 20·us *> call (step 124) ()
  if (lib.prepare ⟨#[("changed",different)]⟩).isOk then throw "changed implementation"
  let direct ← p.compile long [lib.channel]
  discard (direct.bind [data])
  if (direct.bind []).isOk then throw "missing standalone data"

rtdef pulseLeaf := do light.pulse 400·ns

rtdef toneLeaf (c : RfChan r) := fun (frequency : .frequency, amplitude : .amplitude) => do
  c.set frequency amplitude
  wait 1·us

private def primaryReference : Except String (List Syscall.Reference) := do
  let provider ← Source.MasterPulse.extract `Lab pulseLeaf
  let pulse := provider.abi
  let client : ProgramM rack Unit := do
    wait 1·us
    call pulse ()
  discard (Experiment.compile client 0)
  let domain : Template.Field := ⟨"width",.duration 400·ns,.duration 1·us⟩
  let s ← Template.Schema.create [domain]
  let width ← Source.Expr.parameter {schema := s} "width" .duration
  let start : Template.Time s := .fixed 1·us
  let param ← Syscall.WidthCall.prepare pulse domain width start
  let caller : Source.Builder rack {schema := s} Unit := do
    wait 1·us
    pulse.callFor domain width
    wait 1·us
  discard (Source.Builder.prepare caller pulse.board pulse.master)
  let rf : RfChan Tests.Host.rack := .onPort 1 .full 2 (passFactor := 2)
  let (f,_) ← (Syscall.project `Lab (toneLeaf rf)).run {}
  let fields ← Template.Schema.create [⟨"frequency",.frequency 0·MHz,.frequency 60·MHz⟩,
    ⟨"amplitude",.amplitude 0·FS,.amplitude 0.5·FS⟩]
  let carrier ← Syscall.Carrier.publish f fields
  let frequency ← Source.Expr.parameter {schema := fields} "frequency" .frequency
  let amplitude ← Source.Expr.parameter {schema := fields} "amplitude" .amplitude
  let epoch := 1
  let entry := fun (_ : BoardId Tests.Host.rack) => some (⟨epoch,0,0,0,fun _ => 0,[]⟩ : Syscall.Entry)
  discard ((← carrier.prepare frequency amplitude).bind epoch entry)
  return [.pulse provider,.width param,.carrier carrier]

private def first {p : DeploymentPlan rack} (controller : Published p) :
    Except String (ProgramM rack Unit) := do
  let service ← controller.lookup `Lab.step
  return (call service () : ProgramM _ Unit)

private def second {p : DeploymentPlan rack} (controller : Published p) :
    Except String (ProgramM rack Unit) := do
  let service ← controller.lookup `Lab.rotate
  return (call service () : ProgramM _ Unit)

def reference : Except String String := do
  let p ← MultiDomain.plan
  let c ← p.publish exports cfg [data]
  let records := Syscall.referenceJson c
  let left := invoke (← first c)
  let right := invoke (← second c)
  for (tasks,codes) in [(#[("a",left),("b",right)],[0,1]), (#[("b",right),("a",left)],[1,0]),
                         (#[("only",right)],[1])] do
    let client ← c.prepare ⟨tasks⟩
    let tagged : TaskTable rack (Array Nat) := ⟨tasks.map fun (name,action) =>
      (name,do action; return if name == "a" then #[42] else #[])⟩
    let (logs,prepared) ← c.prepareWithResults tagged
    let actual ← images prepared
    let deployed ← images client
    unless logs.toList == codes.map (fun code => if code == 0 then #[42] else #[]) &&
        prepared.slots.map Prod.fst == tasks.map Prod.fst &&
        actual.identity == deployed.identity && actual.primary == deployed.primary do
      throw "result-bearing preparation changed selector order or deployment"
    let [ch] := deployed.channels | throw "missing channel"
    let observed := client.slots.toList.flatMap fun (_,slot) => slot.frames.map (·.code.val)
    unless codes == observed && ch.receiver.entry.image.words == c.channel.receiver.entry.image.words &&
        deployed.receivers.map (·.identity) == some c.package.identity do
      throw "client-dependent Controller"
  let stale := { (← c.lookup `Lab.step) with contractId := "stale" }
  let bad : TaskTable rack Nat :=
    ⟨#[("good",left *> pure 1),("bad",invoke (call stale ()) *> pure 2)]⟩
  if (c.prepareWithResults bad).isOk then throw "partial results for a stale import"
  if (p.publish (exports ++ exports) cfg [data]).isOk || (p.publish exports cfg []).isOk ||
      (c.lookup `Lab.helper).isOk || (c.prepare ⟨#[("bad",invoke (call stale ()))]⟩).isOk ||
      (c.prepare ⟨#[("body",invoke (call (step 123) ()))]⟩).isOk then throw "unverified export"
  let changed ← p.publish [⟨`Lab.step,step 124⟩,⟨`Lab.rotate,Receiver.rotation⟩] cfg [data]
  if (changed.prepare ⟨#[("old",left)]⟩).isOk || records == Syscall.referenceJson changed then
    throw "changed capture"
  return Syscall.manual ((c.channel.services.map Syscall.Reference.command) ++ (← primaryReference))

private def examples := include_str "DeploymentInstall.lean"

def checkReference : Except String Unit := do
  let blocks := ((← reference).splitOn "```lean\n").drop 1
  if blocks.isEmpty then throw "no syscall examples"
  for part in blocks do
    let snippet := (part.splitOn "\n```").head!
    unless !snippet.isEmpty && examples.contains snippet do
      throw "syscall example missing from test source"

end Tests.DeploymentInstall
