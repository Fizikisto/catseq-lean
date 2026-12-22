import Pipeline.RTMQ.Deployment.Placement
import Pipeline.RTMQ.Bootstrap
import Pipeline.RTMQ.Experiment.Run
import Pipeline.RTMQ.Domain

namespace CatSeq.DeploymentPlan
open Source RTMQ RTMQ.IR RTMQ.Spec RTMQ.Lowering

variable {r : Rig}

def checkCut (p : DeploymentPlan r) (frames : List (Transmission r)) (duration : Nat)
    (cut : EventSource r) : Except String Unit := do
  if let .trigger pin _ := cut then
    let pad := (WireEndpoint.input pin.board pin.source).physicalKey
    if p.links.any (fun l => l.endpoints.any (·.physicalKey == pad)) then
      throw "occupied command pin"
  if frames.any (fun f => !Scheduling.Boundary.drained f.release duration) then
    throw "receiver tail crosses cut"

/-- Only within-epoch preparation is allowed. A cut is a decision boundary
    and cannot assume any positive time in the next epoch. -/
private def lower (p : DeploymentPlan r) (channels : List (Channel r))
    (chain : Epochs r (TaskBody r)) : Except String (CompileM r Unit × Placed r) :=
  ControlIR.runEpochs (fun t _ => do p.placeEpoch channels (← p.resolveTimed t))
    (fun head cut => p.checkCut head.frames head.duration cut)
    (fun head => (head.primary,head))
    (fun head cut tail => (head.primary *> CompileM.waitForCut cut *> tail.1,tail.2)) chain ()

private theorem lower_last (p : DeploymentPlan r) (channels : List (Channel r)) (region : TaskBody r) :
    lower p channels (.last region) = (do
      let placed ← p.placeEpoch channels (← p.resolveEpoch region)
      return (placed.primary,placed)) := by
  rw [lower,ControlIR.runEpochs,resolveEpoch]
  cases ControlIR.timed region with
  | error => rfl
  | ok t =>
    simp only [Except.mapError,bind,Except.bind]
    cases p.resolveTimed t <;> rfl

/-- Transport evidence after compilation. Do not store the executable
projection action in a bindable artifact. -/
structure CommandEpoch (r : Rig) where
  frames : List (Transmission r)
  duration : Nat

structure Standalone (p : DeploymentPlan r) (α : Type := Unit) where
  private mk ::
  result : α
  primary : DomainArtifact p.primary
  channels : List (Channel r)
  /-- Only a transport installation has a final command reservation.
  A local controller may have no fixed final epoch at all. -/
  finalEpoch : Option (CommandEpoch r)

-- Every supplied receiver is installed, even if this program never calls it.
def checkChannels (p : DeploymentPlan r) (channels : List (Channel r)) : Except String Unit := do
  for ch in channels do
    unless ch.receiver.table.link ∈ p.links do throw "undeclared receiver link"

theorem no_unlinked_receivers {p : DeploymentPlan r} (free : p.links = []) {cs : List (Channel r)}
    (ok : p.checkChannels cs = .ok ()) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    unfold checkChannels at ok
    rw [free] at ok
    contradiction

private def compileRouted (p : DeploymentPlan r) (program : ProgramM r α)
    (channels : List (Channel r)) : Except String (Standalone p α) := do
  let (result,body) ← program.planned
  let placed ← lower p channels body.epochs
  let primary ← DomainArtifact.compileScheduled p.primary (placed.1.elaborateForLink (master := some p.primary.leader))
  return ⟨result,primary,channels,some ⟨placed.2.frames,placed.2.duration⟩⟩

def compile [ControlIR.Result α] (p : DeploymentPlan r) (program : ProgramM r α)
    (channels : List (Channel r)) : Except String (Standalone p α) := do
  p.checkChannels channels
  -- An empty channel list does not release declared clock/data pins.
  if p.links.isEmpty then
    let (result,primary) ← CatSeq.compile p.primary program
    return ⟨result,primary,channels,none⟩
  compileRouted p program channels

/-- For a deployment without transport the ordinary compiler determines
the entire artifact and every error, even for non-rigid programs. -/
theorem compile_unlinked [ControlIR.Result α] {p : DeploymentPlan r} (unlinked : p.links = [])
    (program : ProgramM r α) :
    p.compile program [] =
      (CatSeq.compile p.primary program).map (fun x => ⟨x.1,x.2,[],none⟩) := by
  unfold compile
  rw [show p.checkChannels [] = .ok () from rfl,unlinked]
  cases CatSeq.compile p.primary program with
  | error => rfl
  | ok x => cases x; rfl

theorem unlinked_result [ControlIR.Result α] {p : DeploymentPlan r} (unlinked : p.links = [])
    {program : ProgramM r α} {a : Standalone p α}
    (ok : p.compile program [] = .ok a) :
    CatSeq.compile p.primary program = .ok (a.result,a.primary) ∧
      a.channels = [] ∧ a.finalEpoch = none := by
  rw [compile_unlinked unlinked] at ok
  cases h : CatSeq.compile p.primary program with
  | error => rw [h] at ok; contradiction
  | ok x =>
    obtain ⟨_,primary⟩ := x
    rw [h] at ok
    cases ok
    exact ⟨rfl,rfl,rfl⟩

private theorem resolve_source {p : DeploymentPlan r} {region : TaskBody r} {epoch : Resolved p}
    (ok : p.resolveEpoch region = .ok epoch) : epoch.body = region := by
  unfold resolveEpoch at ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  unfold resolveTimed at ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  cases ok
  rfl

private theorem placed_run {p : DeploymentPlan r} {channels : List (Channel r)}
    {epoch : Resolved p} {last : Placed r} {s u : SeqState r}
    (ok : p.placeEpoch channels epoch = .ok last) (run : last.primary.run s = .ok ((),u)) :
    last.duration = epoch.segment.trace.cursor.lower.cycles.toNat ∧
    checkFrames last.duration last.frames = .ok () ∧
    ∃ before, ProgramM.emitPrimary epoch.segment
      (fun i => (epoch.remote.find? (·.row == i)).map (·.callee.symbol.toString))
      before = .ok ((),u) := by
  unfold placeEpoch at ok
  split at ok
  · contradiction
  · unfold placeDemands at ok
    obtain ⟨⟨frames,_⟩,_,ok⟩ := Block.bind_ok ok
    obtain ⟨_,checked,ok⟩ := Block.bind_ok ok
    cases ok
    refine ⟨rfl,checked,?_⟩
    simp only [StateT.run,Bind.bind,StateT.bind] at run
    obtain ⟨⟨_,before⟩,_,run⟩ := Block.bind_ok run
    exact ⟨before,run⟩

/-- Every routed epoch was resolved from its source, checked for release,
and actually executed with the selected remote substitutions. At a cut
the primary waits on precisely that source before entering the suffix. -/
theorem routed_epochs [ControlIR.Result α] {x : α} {p : DeploymentPlan r} {program : ProgramM r α}
    {channels : List (Channel r)} {body : TaskBody r} {a : Standalone p α}
    (routed : p.links.isEmpty = false) (source : program.planned = .ok (x,body))
    (ok : p.compile program channels = .ok a) :
    let step := fun (region : TaskBody r) (slot : Placed r) (s t : SeqState r) =>
      ∃ epoch, p.resolveEpoch region = .ok epoch ∧ epoch.body = region ∧
        p.placeEpoch channels epoch = .ok slot ∧ slot.primary.run s = .ok ((),t) ∧
        slot.duration = epoch.segment.trace.cursor.lower.cycles.toNat ∧
        checkFrames slot.duration slot.frames = .ok () ∧
        ∃ before, ProgramM.emitPrimary epoch.segment
          (fun i => (epoch.remote.find? (·.row == i)).map (·.callee.symbol.toString))
          before = .ok ((),t)
    let advance := fun (slot : Placed r) cut (s t : SeqState r) =>
      p.checkCut slot.frames slot.duration cut = .ok () ∧
      CompileM.waitForCut cut s = .ok ((),t)
    a.result = x ∧ a.channels = channels ∧ p.checkChannels channels = .ok () ∧
    ∃ action, ∃ last : Placed r, ∃ exit, a.finalEpoch = some ⟨last.frames,last.duration⟩ ∧
      lower p channels body.epochs = .ok (action,last) ∧
      DomainArtifact.compileScheduled p.primary (action.elaborateForLink (master := some p.primary.leader)) = .ok a.primary ∧
      Epochs.Execution step advance body.epochs last {master := some p.primary.leader} exit := by
  intro step advance
  have chain {xs : Epochs r (TaskBody r)} {start stop : SeqState r}
      {action : CompileM r Unit} {last : Placed r}
      (built : lower p channels xs = .ok (action,last)) (run : action.run start = .ok ((),stop)) :
      Epochs.Execution step advance xs last start stop := by
    induction xs generalizing start action last with
    | last region =>
      rw [lower_last] at built
      obtain ⟨epoch,resolved,built⟩ := Block.bind_ok built
      obtain ⟨slot,placed,eq⟩ := Block.bind_ok built
      cases eq
      exact .last ⟨epoch,resolved,resolve_source resolved,placed,run,placed_run placed run⟩
    | sync region cut tail ih =>
      rw [lower,ControlIR.runEpochs] at built
      obtain ⟨segment,timed,built⟩ := Block.bind_ok built
      obtain ⟨slot,first,built⟩ := Block.bind_ok built
      obtain ⟨epoch,found,placed⟩ := Block.bind_ok first
      have resolved : p.resolveEpoch region = .ok epoch := by
        rw [resolveEpoch,segment.admitted]
        exact found
      obtain ⟨_,advanceOk,built⟩ := Block.bind_ok built
      obtain ⟨⟨rest,final⟩,next,eq⟩ := Block.bind_ok built
      cases eq
      change ((slot.primary *> CompileM.waitForCut cut *> rest).run start) = _ at run
      simp only [StateT.run,SeqRight.seqRight,Bind.bind,StateT.bind] at run
      obtain ⟨⟨_,v⟩,head,restOk⟩ := Block.bind_ok run
      obtain ⟨⟨_,u⟩,firstOk,waitOk⟩ := Block.bind_ok head
      exact .sync ⟨epoch,resolved,resolve_source resolved,placed,firstOk,placed_run placed firstOk⟩
        ⟨advanceOk,waitOk⟩ (ih next restOk)
  unfold compile at ok
  obtain ⟨_,declared,ok⟩ := Block.bind_ok ok
  simp only [compileRouted,routed,Bool.false_eq_true,↓reduceIte,source] at ok
  obtain ⟨_,eq,ok⟩ := Block.bind_ok ok
  cases eq
  obtain ⟨⟨action,last⟩,placed,ok⟩ := Block.bind_ok ok
  obtain ⟨image,linked,ok⟩ := Block.bind_ok ok
  cases ok
  have evidence := linked
  unfold DomainArtifact.compileScheduled at evidence
  obtain ⟨⟨_,_⟩,built,_⟩ := Block.bind_ok evidence
  obtain ⟨exit,run⟩ := CompileM.elaborated_result built
  exact ⟨rfl,rfl,declared,action,last,exit,rfl,placed,linked,chain placed run⟩

/-- Invert the public compiler for a routed, single-epoch source.
The primary execution starts after preparation of the signal rows.
Its remote lookup is the one obtained from this exact source. -/
theorem routed_result {p : DeploymentPlan r} {program : ProgramM r Unit}
    {channels : List (Channel r)} {body region : TaskBody r} {a : Standalone p}
    (routed : p.links.isEmpty = false) (source : program.planned = .ok ((),body))
    (single : body.epochs = .last region) (ok : p.compile program channels = .ok a) :
    a.channels = channels ∧ p.checkChannels channels = .ok () ∧
    ∃ epoch last, p.resolveEpoch region = .ok epoch ∧ epoch.body = region ∧
      p.placeEpoch channels epoch = .ok last ∧ a.finalEpoch = some ⟨last.frames,last.duration⟩ ∧
      last.duration = epoch.segment.trace.cursor.lower.cycles.toNat ∧
      checkFrames last.duration last.frames = .ok () ∧
      DomainArtifact.compileScheduled p.primary (last.primary.elaborateForLink (master := some p.primary.leader)) = .ok a.primary ∧
      ∃ before exit, ProgramM.emitPrimary epoch.segment
        (fun i => (epoch.remote.find? (·.row == i)).map (·.callee.symbol.toString))
        before = .ok ((),exit) := by
  unfold compile at ok
  obtain ⟨_,declared,ok⟩ := Block.bind_ok ok
  simp only [compileRouted,routed,Bool.false_eq_true,↓reduceIte] at ok
  obtain ⟨⟨_,raw⟩,hr,ok⟩ := Block.bind_ok ok
  rw [source] at hr
  cases hr
  obtain ⟨⟨action,last⟩,placed,ok⟩ := Block.bind_ok ok
  rw [single,lower_last] at placed
  obtain ⟨epoch,resolved,next⟩ := Block.bind_ok placed
  obtain ⟨slot,done,eq⟩ := Block.bind_ok next
  cases eq
  obtain ⟨image,linked,ok⟩ := Block.bind_ok ok
  cases ok
  have evidence := linked
  unfold DomainArtifact.compileScheduled at evidence
  obtain ⟨⟨_,_⟩,built,_⟩ := Block.bind_ok evidence
  obtain ⟨exit,run⟩ := CompileM.elaborated_result built
  obtain ⟨duration,checked,before,emitted⟩ := placed_run done run
  exact ⟨rfl,declared,epoch,last,resolved,resolve_source resolved,done,rfl,
    duration,checked,linked,before,exit,emitted⟩

/-- Reconstruct a single-epoch artifact from the actual phase results.
The second projection proves it is exactly the public compiler result. -/
def Standalone.witness {p : DeploymentPlan r} {program : ProgramM r Unit}
    {channels : List (Channel r)} {body region : TaskBody r}
    {epoch : Resolved p} {ds : List (Demand r)} {last : Placed r}
    {image : DomainArtifact p.primary}
    (routed : p.links.isEmpty = false) (declared : p.checkChannels channels = .ok ())
    (run : program.planned = .ok ((),body)) (single : body.epochs = .last region)
    (resolved : p.resolveEpoch region = .ok epoch) (admitted : demands channels epoch = .ok ds)
    (placed : p.placeDemands channels epoch ds admitted = .ok last)
    (linked : DomainArtifact.compileScheduled p.primary (last.primary.elaborateForLink (master := some p.primary.leader)) = .ok image) :
    {a : Standalone p // p.compile program channels = .ok a} := by
  refine ⟨⟨(),image,channels,some ⟨last.frames,last.duration⟩⟩,?_⟩
  have eq : p.placeEpoch channels epoch = .ok last := by
    unfold placeEpoch
    split
    · rename_i h
      rw [admitted] at h
      contradiction
    · rename_i h
      rw [admitted] at h
      cases h
      exact placed
  simp only [compile,compileRouted,declared,routed,Bool.false_eq_true,↓reduceIte,run,bind,Except.bind,single,lower_last,resolved,eq,pure,Except.pure,linked]

structure Prepared (p : DeploymentPlan r) where
  private mk ::
  channels : List (Channel r)
  slots : Array (String × Placed r)

/-- The next selected task is unknown. Even a zero-gap repeat must be
    legal, independent of any host polling or dispatch latency. -/
private def transitions (slots : Array (String × Placed r)) : Except String Unit := do
  for (prev,a) in slots do
    for f in a.frames do
      for (next,b) in slots do
        if b.frames.any (fun g => f.link == g.link && !Scheduling.Boundary.handoff f.release a.duration g.start) then
          throw s!"receiver busy on transition {prev} -> {next}"

def placeTasks (p : DeploymentPlan r) (tasks : Tasks p) (channels : List (Channel r)) :
    Except String (Prepared p) := do
  p.checkChannels channels
  let slots ← tasks.mapM fun (name,body) => do
    let slot ← (p.placeEpoch channels body).mapError (fun e => s!"[{name}] {e}")
    return (name,slot)
  transitions slots
  return ⟨channels,slots⟩

variable {p : DeploymentPlan r}

/-- A compiled selector and its fixed remote imports. No source, transition
table, deferred compilation or resident is needed to retain this object. -/
structure Registered (p : DeploymentPlan r) (idle : IdleInvariant r) where
  private mk ::
  package : Experiment.Package p.primary idle
  channels : List (Channel r)

private def Prepared.checkSlots (bundle : Prepared p) (idle : IdleInvariant r)
    (entry : Controller.Recovery.Snapshot r) : Except String (Experiment.Choices p.primary idle) := do
  for ch in bundle.channels do
    let link := ch.receiver.table.link
    let pins := (idle.board p.primary.leader).pins
    for output in [link.clock,link.data] do
      let i := output.pin.index
      unless pins.mask.getLsbD i && !pins.value.getLsbD i do
        throw "command pin needs low idle contract"
  Experiment.requireMaster p.primary
  if bundle.slots.isEmpty then throw "empty task table"
  bundle.slots.mapM fun (name,slot) =>
    CheckedTransition.checkMachine idle idle name p.primary entry slot.primary

def Prepared.register (bundle : Prepared p) (idle : IdleInvariant r)
    (entry : Controller.Recovery.Snapshot r) (abi : Controller.Protocol) :
    Except String (Registered p idle) := do
  let table ← bundle.checkSlots idle entry
  return ⟨← Experiment.compileTasks table abi,bundle.channels⟩

def Prepared.handoff (bundle : Prepared p) {idle : IdleInvariant r}
    (boot : Bootstrap p.primary idle) (receipts : List (Controller.Recovery.Receipt r))
    (observed : Controller.Recovery.Snapshot r) (abi : Controller.Protocol) :
    Except String (Registered p idle) := do
  bundle.register idle (← boot.checkedEntry receipts observed) abi

theorem Prepared.registered {bundle : Prepared p} {idle : IdleInvariant r} {entry abi}
    {reg : Registered p idle} (ok : bundle.register idle entry abi = .ok reg) :
    reg.channels = bundle.channels ∧ ∃ table,
      bundle.checkSlots idle entry = .ok table ∧
      Experiment.compileTasks table abi = .ok reg.package := by
  unfold register at ok
  obtain ⟨table,hc,ok⟩ := Block.bind_ok ok
  obtain ⟨pkg,hp,eq⟩ := Block.bind_ok ok
  cases eq
  exact ⟨rfl,table,hc,hp⟩

end CatSeq.DeploymentPlan
