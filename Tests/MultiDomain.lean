import Tests.Placement
import Pipeline.RTMQ.Experiment.Run
import Pipeline.RTMQ.Deployment.Compile

namespace Tests.MultiDomain
open CatSeq DeploymentPlan RTMQ RTMQ.IR RTMQ.Spec RTMQ.Lowering Deployment

def cfg : Configure rack := fun i =>
  if i == 2 then pure (Receiver.config,Placement.bounds) else throw "unexpected receiver"

def plan : Except String (DeploymentPlan rack) :=
  DeploymentPlan.check addresses (.single 0) [.single 2] [wire]

def light : TtlOut rack := .master 0 (p := 10)

def invoke (program : ProgramM rack Unit) : ProgramM rack Unit := do
  wait 20·us
  par
    | program
    | light.pulse 7·us
  wait 3·us

def tasks {p : DeploymentPlan rack} (c : Published p) : Except String (TaskTable rack) := do
  let short := invoke (call (← c.lookup `Lab.step) ())
  let long := invoke (call (← c.lookup `Lab.rotate) ())
  return ⟨#[("short",short),("long",long)]⟩

def idle : IdleInvariant rack := {board := fun _ => {pins := ⟨0x700,0⟩}}

def entry : Controller.Recovery.Snapshot rack
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨3,_⟩ => {ext.board := {},stk := 256,rsm := 4}
  | ⟨2,_⟩ => {ext.board := Tests.Flex.entry.ext.node.board}

def abi : RTMQ.Controller.Protocol := {
  controller := 7,command := 1,args := 2,status := 3,decision := 4,state := 6,stopTag := 7,
  capacity := 8,capacityFits := by decide}

def adr (fab : SyncFabric rack) (i : BoardId rack) : Word :=
  BitVec.ofNat 32 (addresses.resolve i).node.val ||| (if fab.participates i then 0 else 0x80000000)

def controller (p : DeploymentPlan rack) : Except String (Primary.Resident p.primary idle) :=
  Primary.prepare p.primary idle p.addresses abi
    (fun i _ => ⟨(p.addresses.resolve i).node.castSucc,11,12⟩) 30 (some (adr p.primary))

def primary {p : DeploymentPlan rack} (b : Prepared p) : Except String (Array (BoardId rack × Assembly.Image)) := do
  let reg ← b.register idle entry abi
  (← controller p).link (some reg.package)

def settle (image : Array Word) (s : NodeState MasterExt) : Except String (NodeState MasterExt) := do
  let mut u := s
  for _ in [:30000] do
    if u.holdAt.isSome && u.ext.deadline.isNone then return u
    let some v := fetchStep image u | throw s!"task pc {u.pc}"
    u := v
    if let some (_,frame) := v.ext.sent.head? then
      if frame[3] == 7 then
        let some self := receiveData v v.wallClock (frame[2].truncate 20) frame[1] frame[0]
          | throw "local receipt"
        u := {self with ext.sent := []}
      else u := {v with ext.sent := []}
  throw "task budget"

def selectTask (image : Array Word) (s : NodeState MasterExt) (epoch selectorEpoch opcode : Word) :
    Except String (NodeState MasterExt) := do
  let t := s.wallClock + 40
  let some args := receiveData s t 2 1 epoch | throw "arguments"
  let some args := receiveData args (t+5) 4 selectorEpoch opcode | throw "selector"
  let some start := receiveData args (t+10) 1 epoch Primary.runOpcode | throw "task command"
  settle image start

def command (image : Array Word) (s : NodeState MasterExt) (epoch opcode : Word) :
    Except String (NodeState MasterExt) := do
  let done ← selectTask image s epoch epoch opcode
  unless done.ext.scratch[6] == epoch && done.stk == 0 do throw s!"task failed pc {done.pc} rsm {done.rsm} scratch {done.ext.scratch[6]} stk {done.stk} deadline {done.ext.deadline} trace {done.ext.board.trace.length}"
  return done

private def condition (value : Word) : IdleInvariant rack :=
  {board := fun _ => {pins := ⟨0x700,value⟩, direction := 255}}

private def state (value : Word) : Controller.Recovery.Snapshot rack
  | ⟨0,_⟩ => {ext.board := {ttl := value, dio := #v[255,0,0,0]},stk := 256,rsm := 4}
  | i => entry i

private def independent : Except String Unit := do
  let fab : SyncFabric rack := .single 0
  let driver ← Primary.prepare fab (condition 0) addresses abi (fun _ _ => ⟨4,11,12⟩)
    30 (some (adr fab))
  if (driver.link none).isOk then throw "unbound launch"
  let atoms : TtlOut rack := .master 0 (p := 8)
  let camera : TtlOut rack := .master 0 (p := 9)
  let transition (a b : Word) (p : ProgramM rack Unit) :=
    CheckedTransition.check (condition a) (condition b) "transition" fab (state a)
      (p *> wait 1·us)
  let load ← transition 0 256 atoms.high
  let measure ← transition 256 256 (camera.pulse 1·us)
  let move ← transition 256 256 (light.pulse 1·us)
  let restore ← transition 256 0 atoms.low
  if (transition 256 0 (wait 1·us)).isOk then throw "failed exit audit"
  let run := Experiment.Run.seq (.step load) (.seq (.times 2 (.step measure))
    (.seq (.choose 0 (.step measure) (.step move)) (.step restore)))
  let #[(i,x)] ← driver.link (some (← Experiment.compileRun run)) | throw "active membership"
  let #[(_,y)] ← driver.link (some (← Experiment.compileRun (.seq (.step load) (.step restore))))
    | throw "second Experiment"
  let some pc := x.symbols.lookup "Experiment" | throw "no entry"
  unless i == 0 && pc > 0 && y.symbols.lookup "Experiment" == some pc &&
      x.words.extract 0 pc == y.words.extract 0 pc && x.words != y.words do
    throw "resident code changed"
  for decision in ([0,1] : List Word) do
    let boot ← settle x.words {ext.board := {dio := #v[255,0,0,0],extTtlIn := fun _ => decision}}
    let done ← command x.words boot 1 Primary.runOpcode
    let markers := done.ext.board.trace.reverse.map (·.value)
    let selected := if decision == 1 then 768 else 1280
    unless markers == [256,768,256,768,256,selected,256,0] && done.ext.scratch[13] == 1 do
      throw s!"unexpected Experiment path {markers}, serial {done.ext.scratch[13]}"
    (condition 0).auditAt 0 done

def check : Except String Unit := do
  independent
  let p ← plan
  let c ← Receiver.provider p Placement.bounds
  let b ← c.prepare (← tasks c)
  let service ← c.lookup `Lab.step
  let short := invoke (call service ())
  let [ch] := b.channels | throw "duplicated receiver"
  unless ch.receiver.table.bodies.length == 2 do throw "missing specialization"
  let (_,boot) ← CatSeq.Bootstrap.prepare p.primary idle idle.board 1 [⟨0,1,.bootEntry,true⟩]
    entry (wait 1·us)
  let _ ← b.handoff boot [⟨0,1,.bootExit,true⟩] boot.predicted abi
  if (b.handoff boot [] boot.predicted abi).isOk then throw "handoff skipped receipts"
  let some timing := ch.receiver.times[0]? | throw "missing command"
  let minimum := Assembly.ClockData.quarter + timing.call.origin.toNat
  let rapid : ProgramM rack Unit := wait ⟨minimum⟩ *> call service ()
  if (c.prepare ⟨#[("repeat",rapid)]⟩).isOk then throw "unsafe task repeat"
  let #[(i,im)] ← primary b | throw "inactive board installed"
  unless i == 0 do throw "wrong primary"
  let #[(0,subset)] ← primary (← c.prepare ⟨#[("only",short)]⟩) | throw "subset"
  let some pc := im.symbols.lookup "Experiment" | throw "missing Experiment"
  unless pc > 0 && subset.symbols.lookup "Experiment" == some pc &&
      subset.words.extract 0 pc == im.words.extract 0 pc && subset.words != im.words do
    throw "task count changed the resident region"
  let mut s ← settle im.words {ext.board := {}}
  unless s.ext.board.trace.isEmpty do throw "speculative send"
  for (j,op) in ([(1,1),(2,0)] : List (Word × Word)) do
    s ← command im.words {s with ext.board.trace := []} j op
    let outputs := s.ext.board.trace.reverse
    let actual := outputs.filterMap fun e => if e.mask.getLsbD 8 && e.value.getLsbD 8 then some e.cycle else none
    unless actual.length == 10 && s.ext.board.ttl == 0 do throw s!"wrong clock edges {actual}"
  let a ← p.compile short [c.channel]
  let tagged ← p.compile (short *> pure "slot") [c.channel]
  unless tagged.result == "slot" && tagged.primary.primary == a.primary.primary do
    throw "routed result or image drift"
  let pin : TrigIn rack := {board := 0,source := .gpio 3}
  let cut : ProgramM rack Unit := waitTrigger pin
  let conflict : ProgramM rack Unit := do
    wait 20·us
    waitTrigger {board := 0,source := .gpio 8}
    wait 20·us
  let .error "occupied command pin" := p.compile conflict []
    | throw "a trigger claimed the command clock pad"
  let late : ProgramM rack Unit := do wait 20·us; call service (); cut
  let .error "receiver tail crosses cut" := p.compile late [c.channel]
    | throw "an early decision consumed the remote return budget"
  let resumed ← p.compile (short *> cut *> short) [c.channel]
  let some last := resumed.finalEpoch | throw "missing command after synchronization"
  let some first := a.finalEpoch | throw "missing standalone epoch"
  unless last.duration == first.duration && last.frames.map (·.start) == first.frames.map (·.start)
      && !last.frames.isEmpty do throw "signal placement drifted across the cut"
  let some (_,slot) := b.slots[0]? | throw "missing short slot"
  let direct ← DomainArtifact.compileScheduled p.primary (slot.primary.elaborateForLink (master := some p.primary.leader))
  unless a.primary.primary == direct.primary do throw "standalone and task lowering differ"
  let bad : IdleInvariant rack := {board := fun _ => {}}
  if (b.register bad entry abi).isOk then throw "unknown initial wire levels"
  let pulse : ProgramM rack Unit := light.pulse 5·us
  let localOnly ← p.compile pulse []
  let (_,original) ← CatSeq.compile p.primary pulse
  unless localOnly.channels.isEmpty && localOnly.finalEpoch.isSome &&
      localOnly.primary.primary == original.primary do
    throw "changed local-only image or lost declared wiring"
  let .error "occupied command pin" := p.compile (wire.data.pulse 1·us) []
    | throw "empty channel list released command pin"
  let bare ← DeploymentPlan.check addresses p.primary [.single 2] []
  let .error "undeclared receiver link" := bare.compile pulse [c.channel]
    | throw "undeclared receiver"
  let .error "command requires a deployment" := bare.compile short []
    | throw "command without a route"
  for bad in [marker.pulse 1·us,wait 20·us *> call inactive ()] do
    let .error "program outside synchronization domain" := bare.compile bad []
      | throw "unlinked deployment admitted inactive member"
  let coordinated ← Receiver.plan
  let other ← Receiver.provider coordinated Placement.bounds
  let all ← other.prepare (← tasks other)
  let fleet ← primary all
  unless fleet.map Prod.fst == #[0,1] do throw "incorrect coordinated membership"

end Tests.MultiDomain
