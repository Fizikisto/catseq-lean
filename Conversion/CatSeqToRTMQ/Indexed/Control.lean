import Conversion.CatSeqToRTMQ.Device.Inbox
import Conversion.CatSeqToRTMQ.Indexed.Island
import Conversion.CatSeqToRTMQ.Indexed.Output

namespace CatSeq.CompileM
open RTMQ.Spec RTMQ.IR RTMQ.Lowering RTProgramCompiler

private def push (k : RTProgram rig pointDomain) : CompileM rig Unit := do
  require (← get).feedback.isNone "feedback task cannot insert a control boundary"
  flushIsland
  modify fun s => {s with nodes := k :: s.nodes}

def waitForCut (cut : Source.EventSource rig) : CompileM rig Unit := do
  require (← get).feedback.isNone "feedback task cannot cross an unbounded cut"
  let some i := (← get).master | throw "missing event coordinator"
  match ← liftM (cut.coherent i) with
  | .trigger cfg start release =>
    let offset ← liftM (start.resolve Template.Schema.empty release)
    let deadline := offset.map fun (d,latency) => TriggerDeadline.mk d.lower.cycles latency
    push (.waitExtTrigger {cfg with deadline})
  | .message tag => push (.waitScpData (BitVec.ofNat 20 tag.val))

def masterCall (fn : Nat) (arguments : List Word := []) : CompileM rig Unit := do
  push (.masterCall fn arguments)
  if let some i := (← get).master then Internal.invalidate ((← get).effects i fn)
  modify fun s => {s with islandEntryShadow := s.shadow}

def resyncBarrier (phase : BarrierPhase) (msg : Broadcast := .wake) : CompileM rig Unit :=
  push (.resyncBarrier phase msg)

def programOf (s : SeqState rig) : RTProgram rig pointDomain :=
  match s.nodes.reverse with
  | [] => .island {logicalDuration := .fixed 0,sites := fun _ => []}
  | k :: ks => ks.foldl RTProgram.seq k

private def arm (action : CompileM rig Unit) (s : SeqState rig) :
    Except String (SeqState rig) :=
  ((action *> flushIsland).run {s with nodes := []}).map Prod.snd

def constBranch (yes no : CompileM rig Unit) : CompileM rig Unit := do
  require (← get).feedback.isNone "feedback task requires a rigid path"
  flushIsland
  let entry ← get
  let start := {entry with rf.uses := {}}
  let y ← liftM (arm yes start)
  let n ← liftM (arm no {start with env := y.env, families := y.families, compiled := y.compiled, services := y.services})
  let claims ← liftM (y.rf.join n.rf)
  let eqOpt {α} [BEq α] (x z : Option α) := if x == z then x else none
  let keys := (y.shadow.toList.map Prod.fst ++ n.shadow.toList.map Prod.fst).eraseDups
  let join : RigShadow rig := EndpointMap.ofList <| keys.map fun e =>
    let initial := if claims.resident.contains e then 0 else 1
    let state (s : SeqState rig) := (s.shadow.lookup e).getD {pdmSource := some initial}
    let w := state y
    let z := state n
    (e, ⟨Servo.common w.servo z.servo,
      w.sbg.join z.sbg, eqOpt w.rfGate z.rfGate,
      eqOpt w.ttlState z.ttlState, eqOpt w.pdmSource z.pdmSource⟩)
  set {entry with
    pdmWrittenBoards := (y.pdmWrittenBoards ++ n.pdmWrittenBoards).eraseDups,
    rf := {claims with uses := entry.rf.uses.union claims.uses}
    env := n.env
    families := n.families, compiled := n.compiled
    services := n.services
    shadow := join
    islandEntryShadow := join}
  push (.constBranch (programOf y) (programOf n))

def repeatUntil (attempts : Nat) (body : CompileM rig Unit) : CompileM rig Unit := do
  require (← get).feedback.isNone "feedback task cannot retry"
  flushIsland
  if attempts == 0 then return ()
  let entry ← get
  let exit ← liftM (arm body {entry with rf.uses := {}})
  require (exit.rf.supported exit.rf.uses) "retry violates protected tone amplitude or port"
  if attempts > 1 then
    require (exit.shadow.keepsUnused exit.rf.uses) "retry changes an unused grid lane"
    require (entry.shadow.latchInvariant exit.shadow) "retry would rearm a live sibling SBG"
    require (entry.shadow.servoInvariant exit.shadow) "retry changes a servo entry configuration"
    require (entry.shadow.retryPdm exit.shadow entry.pdmWrittenBoards exit.pdmWrittenBoards exit.rf.uses)
      "retry changes a PDM entry selector"
  let keeps {α} [BEq α] (x y : Option α) := x.isNone || x == y
  for (e, w) in entry.shadow.toList do
    let z := (exit.shadow.lookup e).getD {}
    require (w.sbg.covers z.sbg && keeps w.pdmSource z.pdmSource &&
      keeps w.rfGate z.rfGate && keeps w.ttlState z.ttlState) "retry body changes an established RF tone shadow"
  set {entry with
    pdmWrittenBoards := exit.pdmWrittenBoards
    rf := {exit.rf with uses := entry.rf.uses.union exit.rf.uses}
    env := exit.env
    families := exit.families, compiled := exit.compiled
    services := exit.services
    shadow := exit.shadow
    islandEntryShadow := exit.shadow}
  push (.repeatUntil attempts (programOf exit))

/-- Source elaboration only. Linking owns placement for the final ABI. -/
def elaborateForLink (program : CompileM rig α) (env : RigEnv rig := fun _ => {})
    (master : Option (BoardId rig) := none) : Except String (α × RTProgram rig pointDomain × (Σ env : RigEnv rig, Libraries env)) := do
  let (result, before) ← program.run {env, master}
  let (_, s) ← flushIsland.run before
  return (result, programOf s, ⟨s.env,s.compiled⟩)

theorem elaborated_result {program : CompileM rig α} {env : RigEnv rig}
    {master : Option (BoardId rig)}
    (ok : program.elaborateForLink env master = .ok (x,output)) :
    ∃ s, program.run {env,master} = .ok (x,s) := by
  unfold elaborateForLink at ok
  cases h : program.run {env,master} with
  | error => rw [h] at ok; contradiction
  | ok pair =>
    obtain ⟨result,before⟩ := pair
    rw [h] at ok
    simp only [Bind.bind, Except.bind] at ok
    cases hs : flushIsland.run before with
    | error => rw [hs] at ok; contradiction
    | ok pair =>
      obtain ⟨_,after⟩ := pair
      rw [hs] at ok
      cases ok
      exact ⟨before,rfl⟩

private def checkStandalone (env : RigEnv rig) : RTProgram rig pointDomain → Except String Unit
  | .island m => do
    for i in List.finRange rig.boards.size do
      let cfg := env i
      let _ ← (IslandScheduler.prepareDetailed .loopFixed3Word m i cfg.functions
        cfg.entryStk cfg.callerWidth).mapError (IslandScheduler.diagnose m i)
  | .seq a b | .constBranch a b => do
    checkStandalone env a
    checkStandalone env b
  | .repeatUntil _ body => checkStandalone env body
  | _ => pure ()

/-- Standalone callers still receive placement diagnostics without linking. -/
def runRTProgram (program : CompileM rig α) (env : RigEnv rig := fun _ => {})
    (master : Option (BoardId rig) := none) : Except String (α × RTProgram rig pointDomain × RigEnv rig) := do
  let (x, k, ⟨finalEnv, _⟩) ← program.elaborateForLink env master
  checkStandalone finalEnv k
  return (x, k, finalEnv)

end CatSeq.CompileM
