import Pipeline.RTMQ.Experiment.Transition
import RTMQ.Controller.Recovery

namespace CatSeq
open RTMQ RTMQ.IR RTMQ.Spec RTMQ.Controller.Recovery

/-- A single cold-start transition. Its images are not dispatchable task slots.
    The caller authenticates the generation and the source of each snapshot. -/
structure Bootstrap {r : Rig} (fab : SyncFabric r) (idle : IdleInvariant r) where
  private mk ::
  generation : Nat
  source : IdleInvariant r
  transition : CheckedTransition fab source idle

namespace Bootstrap
variable {r : Rig} {fab : SyncFabric r} {idle : IdleInvariant r}

def boundary (s : Board r i) : Bool :=
  s.stk.toNat ≥ RegisterWindow.taskFloor && s.rsm == 4 && s.wallClock == s.fetchAt &&
  s.holdAt.isNone && !s.pendingResume && !s.resumeMisaligned && s.ext.deadline.isNone &&
  s.gloStaged.isNone && s.chiStaged.isNone

-- EXC policy belongs to admission, independently of the timing boundary.
private def admissible (s : Board r i) := boundary s && s.toCoreState.excClean

/-- Supply the reset contract, or a contract for the observed starting state.
    A negative receipt denotes unknown or untrusted preconditions. -/
def prepare (fab : SyncFabric r) (idle : IdleInvariant r) (source : BoardId r → IdleBoard)
    (generation : Nat) (receipts : List (Receipt r)) (entry : Snapshot r)
    (init : ProgramM r α) : Except String (α × Bootstrap fab idle) := do
  unless complete fab generation .bootEntry receipts do throw "incomplete bootstrap entry evidence"
  for i in fab.members do
    unless (entry i).pc == 0 && admissible (entry i) &&
        (entry i).wallClock == (entry fab.leader).wallClock do throw s!"bootstrap entry core {i.val}"
  let cold := {idle with board := source}
  let (result,body) ← init.planned
  let checked ← CheckedTransition.checkMachine cold idle "bootstrap" fab entry (ProgramM.lowerRegion () body)
  for mem in fab.members.attach do
    let i := mem.val
    unless admissible (checked.replay.runAt i ((fab.mem_members i).mp mem.property)).2.exit do throw s!"bootstrap exit core {i.val}"
  return (result,⟨generation,cold,checked⟩)

theorem prepared {init : ProgramM r α} {source g receipts entry x} {boot : Bootstrap fab idle}
    (ok : prepare fab idle source g receipts entry init = .ok (x,boot)) :
    boot.generation = g ∧ boot.source = {idle with board := source} ∧
    ∃ body, init.planned = .ok (x,body) ∧
      CheckedTransition.checkMachine boot.source idle "bootstrap" fab entry
        (ProgramM.lowerRegion () body) = .ok boot.transition := by
  unfold prepare at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Source.Block.bind_ok ok
  obtain ⟨⟨_,body⟩,built,ok⟩ := Source.Block.bind_ok ok
  obtain ⟨checked,registered,ok⟩ := Source.Block.bind_ok ok
  obtain ⟨_,_,eq⟩ := Source.Block.bind_ok ok
  cases eq
  exact ⟨rfl,rfl,body,built,registered⟩

def images (b : Bootstrap fab idle) : Array (BoardId r × Array Word) :=
  fab.members.attach.toArray.map fun i =>
    (i.val,(b.transition.replay.runAt i.val ((fab.mem_members i.val).mp i.property)).1)

/-- Offline prediction only. Installation must obtain independent observations. -/
def predicted (b : Bootstrap fab idle) : Snapshot r :=
  fun i => if h : fab.participates i then (b.transition.replay.runAt i h).2.exit
    else (b.transition.inputs i).entry

theorem predicted_idle (b : Bootstrap fab idle) (i : BoardId r) (active : fab.participates i) :
    (idle.auditAt i (b.predicted i)).isOk = true := by
  simpa only [predicted, dite_eq_left active] using b.transition.exitIdle i active

/-- Require the actual post-image snapshot before registering the first table.
    Rebase only the image-local PC. Do not reset clocks, registers or devices. -/
def checkedEntry (b : Bootstrap fab idle) (receipts : List (Receipt r)) (observed : Snapshot r) :
    Except String (Snapshot r) := do
  unless complete fab b.generation .bootExit receipts do throw "incomplete bootstrap exit evidence"
  for i in fab.members do
    let s := observed i
    let expected := b.predicted i
    unless admissible s && s.pc == expected.pc && s.stk == expected.stk &&
        s.wallClock == (observed fab.leader).wallClock && s.wallClock ≥ expected.wallClock do
      throw s!"bootstrap handoff core {i.val}"
  return fun i => {observed i with pc := 0}

/-- Check the observed bootstrap exit before elaborating any task. -/
def handoffWithResults (b : Bootstrap fab idle) (receipts : List (Receipt r)) (observed : Snapshot r)
    (tasks : TaskTable r α) : Except String (Array (α × CheckedTransition fab idle idle)) := do
  tasks.registerWithResults idle fab (← b.checkedEntry receipts observed)

def handoff (b : Bootstrap fab idle) (receipts : List (Receipt r)) (observed : Snapshot r)
    (tasks : TaskTable r) : Except String (Experiment.Choices fab idle) := do
  return (← b.handoffWithResults receipts observed tasks).map Prod.snd

end Bootstrap
end CatSeq
