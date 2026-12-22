import RTMQ.Conversion.ScheduleToMachine.Point
import RTMQ.Conversion.ControlToMachine.Barrier
import RTMQ.Linking.Relocation
import RTMQ.Contracts.Environment
import RTMQ.Conversion.ProgramToMachine.ProgramCFG

namespace RTMQ.Lowering
open RTMQ.Spec RTMQ.IR Barrier

namespace RTProgramCompiler
open ProgramCFG IslandScheduler

private inductive Exit
  | term (t : RelocTerm)
  | callFn (fn ret : Nat)

private structure Draft (d : ParamDomain) where
  body : Body d
  exit : Exit

private abbrev Build (d : ParamDomain) := StateT (Array (Draft d)) (Except String)

private def requireSome (value : Option α) (reason : String) : Except String α :=
  value.elim (.error reason) .ok

private def here : Build d Nat := return (← get).size

private def push (b : Body d) (e : Exit) : Build d Unit :=
  modify (·.push ⟨b,e⟩)

private def words (xs : List Instr) (term : Option RelocTerm := none) : Build d Unit := do
  let id ← here
  push (← liftM (requireSome (fixed xs) "invalid fixed-width block")) (.term (term.getD (.fallthrough (id+1))))

private def patch (id : Nat) (term : RelocTerm) : Build d Unit :=
  modify fun blocks => blocks.modify id fun b => {b with exit := .term term}

private def emitIsland (m : RigidIsland r d) (i : BoardId r)
    (lib : RTLibrary r.boards[i].kind stk) (backedgeGap : Option Nat := none) :
    Build d Unit := do
  let code ← liftM <| (scheduleWith .loopFixed3Word m i (fun _ => some lib)).mapError (diagnose m i)
  let _ ← liftM <| (checkBackedge m i code backedgeGap).mapError (diagnose m i)
  for seg in code.segments do
    for p in seg.pieces do
      push (← liftM (requireSome (checkSymbolic d p) "invalid symbolic wait")) (.term (.fallthrough ((← here)+1)))
    if let some target := seg.target then
      push (linear 0) (.callFn target.fn ((← here)+1))

private structure Dispatch (r : Rig) where
  master : BoardId r
  clock : WakeClock
  release : BoardId r → BarrierPhase → Broadcast → Bool → Except String (Array LinkBlock)

private def dense (plan : BroadcastPlan r) : Dispatch r :=
  ⟨plan.master, denseClock plan, fun i p m t => Barrier.fragment plan i p m t⟩

private def barrier (fab : Dispatch r) (i : BoardId r) (phase : BarrierPhase) (msg : Broadcast)
    (terminal := false) : Build d Unit := do
  let base ← here
  for b in ← liftM (fab.release i phase msg terminal) do
    words b.body (some (b.term.relocate base))

private def trigger (cfg : TriggerConfig) : Build d Unit := do
  let (before,after) ← liftM (triggerWords cfg)
  words before (some (.barrierHold ((← here)+1)))
  words after

private def loopDepth : RTProgram r d → Nat
  | .repeatUntil 0 _ => 0
  | .repeatUntil (_+1) body => loopDepth body + 1
  | .seq a b | .constBranch a b => max (loopDepth a) (loopDepth b)
  | _ => 0

/-- Fixed launch phase. The first sampled GPIO and mailbox windows are relative
to this three-cycle prefix, including for small retry counts. -/
def retrySetup (n : Nat) : List Instr :=
  loadWord retryReg (BitVec.ofNat 32 n) ++ [.nop .next]

theorem retrySetup_length (n : Nat) : (retrySetup n).length = 3 := rfl

def footerWords : List Instr :=
  [.alu .sub retryReg (.reg retryReg) (.imm 1),.alu .equ latchReg (.reg condReg) (.imm 0),
    .alu .neq 28 (.reg retryReg) (.imm 0),.nop .next,
    .alu .and_ latchReg (.reg latchReg) (.reg 28),.nop .next]

/-- The taken footer alone drains every strobe, even for a compound loop body.
    Barrier latency can only increase this interval. -/
def retryGap := codeCycles footerWords + ptrJumpCycles

theorem retryGap_covers_ports : parUpdCycles ≤ retryGap := by decide

/-- Parameter-independent parts of a synchronized linear RTProgram. -/
inductive ControlStep where
  | startup
  | waitScpData (tag : BitVec 20)
  | waitExtTrigger (cfg : TriggerConfig)
  | shutdown

private def control (fab : Dispatch r) (i : BoardId r) : ControlStep → Build d Unit
  | .startup => words [.glo condReg 0,runningRsm]
  | .shutdown => do
    barrier fab i .steady .wake true
    words [lowRsm 0] (some .haltHold)
  | .waitScpData tag => do
    unless tag.toNat < 8192 do throw "mailbox tag out of range"
    if i = fab.master then
      words (arm tag.toNat .rtlink) (some (.barrierHold ((← here)+1)))
      words (postWake tag.toNat .wake)
    barrier fab i .steady .wake
  | .waitExtTrigger cfg => do
    if i = fab.master then trigger cfg
    barrier {fab with release := fun j p m t => startBlocks fab.clock cfg (fab.release j p m t)} i .steady .wake

private def linearFragment (fab : Dispatch r) (i : BoardId r) (step : ControlStep) (base : Nat) :
    Except String (Array (Block ⟨0,0⟩)) := do
  let (_,blocks) ← (control (d := ⟨0,0⟩) fab i step).run #[]
  blocks.mapM fun b => do
    let term ← match b.exit with
      | .term (.fallthrough id) => pure (RelocTerm.fallthrough (base + id))
      | .term (.barrierHold id) => pure (RelocTerm.barrierHold (base + id))
      | .term .haltHold => pure RelocTerm.haltHold
      | _ => throw "nonlinear synchronization fragment"
    return ⟨b.body,term⟩

/-- Instantiate the same control code at a block boundary in a Host layout.
Only forward continuations and the terminal hold are legal here. -/
def controlFragment (fab : BroadcastPlan r) (i : BoardId r) (step : ControlStep) (base : Nat) :
    Except String (Array (Block ⟨0,0⟩)) := do
  unless fab.destination.toNat < 65536 do throw "fabric destination out of range"
  linearFragment (dense fab) i step base

private def active (fab : SyncFabric r) : Dispatch r :=
  ⟨fab.leader, domainClock fab, fun i p m t => Barrier.domain fab i p m t⟩

/-- The fixed-image ABI uses the same control fragments, restricted to active members. -/
def domainFragment (fab : SyncFabric r) (i : BoardId r) (step : ControlStep) :
    Except String (Array LinkBlock) := do
  return (← linearFragment (active (Barrier.drained fab)) i step 0).map (·.atIndex 0)

theorem terminalSolo (fab : BroadcastPlan r) (base : Nat)
    (valid : fab.destination.toNat < 65536) (solo : Barrier.receivers fab = []) :
    controlFragment fab fab.master .shutdown base = .ok #[
      ⟨linear 0,.fallthrough (base+1)⟩,⟨linear 0,.fallthrough (base+2)⟩,
      ⟨fixedOfAllowed [lowRsm 0] (by decide),.haltHold⟩] := by
  unfold controlFragment linearFragment
  simp only [valid,↓reduceIte,control,barrier,dense,Barrier.terminalSolo fab solo]
  rfl'

/-- RTLink worker with no alignment padding. -/
theorem workerCut {fab : BroadcastPlan r} {i : BoardId r} (base : Nat)
    (valid : fab.destination.toNat < 65536) (worker : i ≠ fab.master)
    {tag : BitVec 20} (small : tag.toNat < 8192)
    (plan : fragment fab i .steady .wake false = .ok #[
      ⟨arm fab.tag.val .rtlink,.barrierHold 1⟩,⟨postWake fab.tag.val .wake,.fallthrough 2⟩,⟨[],.fallthrough 3⟩]) :
    controlFragment fab i (.waitScpData tag) base = .ok #[
      ⟨fixedOfAllowed (arm fab.tag.val .rtlink) rfl,.barrierHold (base+1)⟩,
      ⟨fixedOfAllowed (postWake fab.tag.val .wake) rfl,.fallthrough (base+2)⟩,
      ⟨linear 0,.fallthrough (base+3)⟩] := by
  unfold controlFragment linearFragment
  simp only [valid,control,barrier,dense,worker,small,plan,↓reduceIte]
  rfl'

/-- No padding is needed on the latest receiver. -/
theorem workerStop {fab : BroadcastPlan r} {i : BoardId r} (base : Nat)
    (valid : fab.destination.toNat < 65536)
    (plan : fragment fab i .steady .wake true = .ok #[
      ⟨arm fab.tag.val .rtlink,.barrierHold 1⟩,⟨postWake fab.tag.val .wake,.fallthrough 2⟩,⟨[],.fallthrough 3⟩]) :
    controlFragment fab i .shutdown base = .ok #[
      ⟨fixedOfAllowed (arm fab.tag.val .rtlink) rfl,.barrierHold (base+1)⟩,
      ⟨fixedOfAllowed (postWake fab.tag.val .wake) rfl,.fallthrough (base+2)⟩,
      ⟨linear 0,.fallthrough (base+3)⟩,
      ⟨fixedOfAllowed [.clo rsmAddr 0 .next] rfl,.haltHold⟩] := by
  unfold controlFragment linearFragment
  simp only [valid,control,barrier,dense,plan,↓reduceIte]
  rfl'

theorem leaderCut {fab : BroadcastPlan r} (base : Nat)
    (valid : fab.destination.toNat < 65536)
    {tag : BitVec 20} (small : tag.toNat < 8192)
    (plan : fragment fab fab.master .steady .wake false = .ok #[
      ⟨sendRt fab.destination fab.tag .wake,.fallthrough 1⟩,⟨Gap.emit .minWords 4,.fallthrough 2⟩]) :
    controlFragment fab fab.master (.waitScpData tag) base = .ok #[
      ⟨fixedOfAllowed (arm tag.toNat .rtlink) rfl,.barrierHold (base+1)⟩,
      ⟨fixedOfAllowed (postWake tag.toNat .wake) rfl,.fallthrough (base+2)⟩,
      ⟨fixedOfAllowed (sendRt fab.destination fab.tag .wake) rfl,.fallthrough (base+3)⟩,
      ⟨linear 4,.fallthrough (base+4)⟩] := by
  unfold controlFragment linearFragment
  simp only [valid,control,barrier,dense,small,plan,↓reduceIte]
  rfl'

theorem leaderStop {fab : BroadcastPlan r} (base : Nat)
    (valid : fab.destination.toNat < 65536)
    (plan : fragment fab fab.master .steady .wake true = .ok #[
      ⟨sendRt fab.destination fab.tag .wake,.fallthrough 1⟩,⟨Gap.emit .minWords 4,.fallthrough 2⟩]) :
    controlFragment fab fab.master .shutdown base = .ok #[
      ⟨fixedOfAllowed (sendRt fab.destination fab.tag .wake) rfl,.fallthrough (base+1)⟩,
      ⟨linear 4,.fallthrough (base+2)⟩,⟨fixedOfAllowed [.clo rsmAddr 0 .next] rfl,.haltHold⟩] := by
  unfold controlFragment linearFragment
  simp only [valid,control,barrier,dense,plan,↓reduceIte]
  rfl'

private def compileNode (fab : Dispatch r) (i : BoardId r) (env : BoardEnv r.boards[i].kind)
    (lib : RTLibrary r.boards[i].kind env.entryStk) (depth spillBase : Nat) : RTProgram r d → Build d Unit
  | .island m => emitIsland m i lib
  | .waitScpData tag => control fab i (.waitScpData tag)
  | .waitExtTrigger cfg => control fab i (.waitExtTrigger cfg)
  | .masterCall id args => do
    if i = fab.master then
      let fn ← liftM (requireSome env.functions[id]? "unknown master function")
      let entry ← liftM (requireSome fn.blocks[0]? "missing master function entry")
      unless fn.returns.val > 0 && entry.params.val == args.length do throw "master call signature mismatch"
      push (← liftM (requireSome (fixed (literalArgWords args)) "invalid call arguments")) (.callFn id ((← here)+1))
      words [.alu .neq condReg (.reg 2) (.imm 0),.nop .next]
    barrier fab i .steady .wake
  | .resyncBarrier phase msg => barrier fab i phase msg
  | .seq a b => do
    compileNode fab i env lib depth spillBase a
    compileNode fab i env lib depth spillBase b
  | .constBranch yes no => do
    barrier fab i .steady .decision
    let split ← here
    words []
    compileNode fab i env lib depth spillBase no
    let bypass ← here
    words []
    let yesId ← here
    compileNode fab i env lib depth spillBase yes
    patch split (.constBranch condReg yesId (split+1))
    patch bypass (.jumpAbs (← here))
  | .repeatUntil n body => do
    if n > 0 then
      unless n < 2^32 do throw "repeat count exceeds register range"
      let saved := BitVec.ofNat 8 (32+spillBase+depth-1)
      if depth > 0 then words [.alu .bor saved (.reg retryReg) (.imm 0)]
      words (retrySetup n)
      let head ← here
      match body with
      | .island m => emitIsland m i lib (if n > 1 then some retryGap else none)
      | _ => compileNode fab i env lib (depth+1) spillBase body
      barrier fab i .steady .decision
      let footer ← here
      words footerWords
        (some (.branchRel latchReg head (footer+1)))
      if depth > 0 then words [.alu .bor retryReg (.reg saved) (.imm 0),.nop .next]

private def boardBlocks (fab : Dispatch r) (i : BoardId r) (env : BoardEnv r.boards[i].kind)
    (library : Nat → Option (RTLibrary r.boards[i].kind env.entryStk))
    (k : RTProgram r d) : Except String (List (Block d)) := do
  let spillBase := env.callerWidth
  let spills := loopDepth k - 1
  unless spills == 0 || spillBase+spills ≤ 224 do throw "retry frame exceeds register window"
  let env := {env with callerWidth := spillBase+spills}
  -- Final ABI includes the outer retry frames. All islands share these
  -- functions and the linker shifts their local block ids exactly once.
  let lib ← requireSome (library spills) "invalid library ABI"
  let build : Build d Unit := do
    control fab i .startup
    compileNode fab i env lib 0 spillBase k
    control fab i .shutdown
  let (_,draft) ← build.run #[]
  let client ← draft.mapM fun b => do
    let term : RelocTerm ← match b.exit with
      | .term t => pure t
      | .callFn fn ret => do pure (RelocTerm.call (draft.size + (← requireSome (lib.callTarget? fn) "missing linked callee").1) ret)
    return Block.mk b.body term
  let routines ← lib.blocks.mapM fun b => do
    return Block.mk (← requireSome (fixed b.body) "invalid function block") (b.term.relocate draft.size)
  return (client ++ routines).toList

private def relocate (blocks : List (Block d)) :=
  requireSome (link blocks) "invalid CFG relocation"

private def collectBoards : (n : Nat) → {F : Fin n → Type} →
    ((i : Fin n) → Except String (F i)) → Except String ((i : Fin n) → F i)
  | 0,_,_ => pure (fun i => Fin.elim0 i)
  | n+1,_,f => do
    let x ← f 0
    let xs ← collectBoards n (fun i => f i.succ)
    return Fin.cases x xs

/-- The startup margin is usable only before the first dispatch, including
    on the second entry into a retry body. -/
private def checkPhases (fresh : Bool) : RTProgram r d → Option Bool
  | .island _ => some fresh
  | .masterCall .. | .waitExtTrigger _ | .waitScpData _ => some false
  | .resyncBarrier phase _ => do
    guard (phase == .steady || fresh)
    return false
  | .seq a b => do checkPhases (← checkPhases fresh a) b
  | .constBranch a b => do
    let _ ← checkPhases false a
    let _ ← checkPhases false b
    return false
  | .repeatUntil 0 _ => some fresh
  | .repeatUntil (n+1) body => do
    let _ ← checkPhases (fresh && n == 0) body
    return false

/-- Nonmembers must have no effect even in a conditional or retry arm. -/
def covers (fab : SyncFabric r) : RTProgram r d → Bool
  | .island m => IslandChecker.contained m fab.participates
  | .seq a b | .constBranch a b => covers fab a && covers fab b
  | .repeatUntil _ body => covers fab body
  | .waitExtTrigger _ | .masterCall .. => decide (r.boards[fab.leader].kind = .master)
  | .waitScpData _ | .resyncBarrier .. => true

/-- Source order of coherent tests in the emitted client, including both
arms but excluding skipped loops, local routines and barrier internals. -/
private def tests : RTProgram r d → List Bool
  | .seq a b => tests a ++ tests b
  | .constBranch yes no => true :: (tests no ++ tests yes)
  | .repeatUntil 0 _ => []
  | .repeatUntil (_+1) body => tests body ++ [false]
  | _ => []

namespace Reach

/-- A row uses local block IDs. Only the ordinal of each decision is shared. -/
structure Site where
  id : Nat
  target : Nat
  balanced : Bool

def sites (row : List (Block d)) : List Site :=
  (row.takeWhile (fun b => b.term != .haltHold)).zipIdx.filterMap fun (b,id) =>
    match b.term with
    | .constBranch flag t _ => if flag == condReg then some ⟨id,t,true⟩ else none
    | .branchRel flag t _ => if flag == latchReg then some ⟨id,t,false⟩ else none
    | _ => none

def select (wide : Bool) (t : RelocTerm) : RelocTerm :=
  if wide then match t with
    | .constBranch r y n => .wideBranch r y n true
    | .branchRel r y n => .wideBranch r y n false
    | _ => t
  else t

/-- Both arm entries agree. The scheduler may use the short taken gap as a
lower bound even when later layout forces expansion. -/
theorem timing (wide taken : Bool) (t f : Nat) :
    termCycles (select wide (.constBranch condReg t f)) taken = (if wide then 12 else 10) ∧
    codeCycles footerWords + termCycles (select wide (.branchRel latchReg t f)) taken =
      (if taken then retryGap else 13) + (if wide then 2 else 0) := by
  cases wide <;> cases taken <;> exact ⟨rfl,rfl⟩

def applyPlan (row : List (Block d)) (wide : Nat → Bool) :=
  row.mapIdx fun id b => {b with term := select (wide id) b.term}

def marked (row : List (Block d)) (plan : Array Bool) : Nat → Bool :=
  let flags := ((sites row).zip plan.toList).foldl (fun a (s,v) =>
    a.set! s.id v) (Array.replicate row.length false)
  fun id => flags[id]!

/-- Grow all members at the same logical sites. A nested expansion may push
an enclosing edge out of range. Each changed round sets at least one new bit.
No parameter values enter the reach test (ProgramCFG.layout_eq). -/
private def relax (rows : List (List (Block d))) : Nat → Array Bool → Except String (Array Bool)
  | 0, _ => throw "feedback layout did not converge"
  | fuel+1, plan => do
    let mut next := plan
    for row in rows do
      let blocks := (applyPlan row (marked row plan)).toArray
      let sym := buildSymTab (blocksAt blocks.toList 0)
      for (site,j) in (sites row).zipIdx do
        let some b := blocks[site.id]? | throw "missing feedback block"
        let pc := sym.entryPc[site.id]! + b.body.size
        if (relative sym pc site.target).isNone then next := next.set! j true
    if next == plan then return plan
    relax rows fuel next

def solve (shape : List Bool) (rows : List (List (Block d))) : Except String (Array Bool) := do
  unless rows.all (fun row => (sites row).map Site.balanced == shape) do
    throw "inconsistent coherent control sites"
  relax rows (shape.length+1) (Array.replicate shape.length false)

end Reach

private def prepareFeedback (active : BoardId r → Bool) (shape : List Bool)
    (make : BoardId r → Except String (List (Block d))) := do
  let raw ← collectBoards r.boards.size (F := fun _ => List (Block d)) fun i =>
    if active i then make i else pure []
  let rows := ((List.finRange r.boards.size).filter active).map raw
  let plan ← Reach.solve shape rows
  return fun i => Reach.applyPlan (raw i) (Reach.marked (raw i) plan)

private def coherent (active : BoardId r → Bool) (k : RTProgram r d)
    (make : BoardId r → Except String (List (Block d))) : BoardId r → Except String (List (Block d)) :=
  match tests k with
  | [] => make
  | shape =>
    let result := prepareFeedback active shape make
    fun i => result.map (· i)

private def collectActive (r : Rig) (active : BoardId r → Bool)
    (f : (i : BoardId r) → active i → Except String α) :
    Except String ((i : BoardId r) → active i → α) :=
  collectBoards r.boards.size (F := fun i => active i → α) fun i => do
    if h : active i then
      let row ← f i h
      return fun _ => row
    else return fun a => False.elim (h a)

private def projectMembers (fab : SyncFabric r) (env : RigEnv r) (k : RTProgram r d) :
    Except String (fab.Member → List (Block d)) := do
  unless covers fab k do throw "program outside synchronization domain"
  let _ ← requireSome (checkPhases true k) "invalid startup barrier phase"
  let dispatch := active fab
  let rows := coherent fab.participates k fun i =>
    boardBlocks dispatch i (env i) (resolveLibrary (env i) none) k
  let ready ← collectActive r fab.participates fun i _ => rows i
  return fun i => ready i.val ((fab.mem_members _).mp i.property)

private def projectFixed (fab : SyncFabric r) (raw : Array LinkBlock) :
    Except String (fab.Member → List (Block d)) := do
  unless fab.members.length == 1 && !raw.isEmpty do throw "expected a singleton control object"
  let blocks ← raw.toList.mapM fun b => do
    let some body := ProgramCFG.fixed (d := d) b.body | throw "invalid control block"
    return Block.mk body b.term
  return fun _ => blocks

/-- Only the results of the two checked projections may enter member
relocation. The evidence is erased, including all compiler inputs. -/
structure MemberBlocks (fab : SyncFabric r) (d : ParamDomain) where
  private mk ::
  private rows : fab.Member → List (Block d)
  private checked : (∃ env k, projectMembers fab env k = .ok rows) ∨
    (∃ raw, projectFixed fab raw = .ok rows)

def prepareMembers (fab : SyncFabric r) (env : RigEnv r) (k : RTProgram r d) :
    Except String (MemberBlocks fab d) :=
  match h : projectMembers fab env k with
  | .error e => .error e
  | .ok rows => .ok ⟨rows,.inl ⟨env,k,h⟩⟩

def prepareFixed (fab : SyncFabric r) (raw : Array LinkBlock) :
    Except String (MemberBlocks fab d) :=
  match h : projectFixed fab raw with
  | .error e => .error e
  | .ok rows => .ok ⟨rows,.inr ⟨raw,h⟩⟩

/-- Both layout modes relocate each active board once. Inactive rows have
no image and cannot demand a library or invoke the block builder. -/
private def linkActive (r : Rig) (active : BoardId r → Bool)
    (blocks : (i : BoardId r) → active i → List (Block d)) :
    Except String ((i : BoardId r) → active i → ImageFamily d) :=
  collectActive r active fun i h => relocate (blocks i h)

def linkMembers (fab : SyncFabric r) (blocks : MemberBlocks fab d) :
    Except String (fab.Member → ImageFamily d) := do
  let rows ← linkActive r fab.participates fun i h => blocks.rows ⟨i,(fab.mem_members i).mpr h⟩
  return fun i => rows i.val ((fab.mem_members i.val).mp i.property)

def layoutMembers (fab : SyncFabric r) (env : RigEnv r) (k : RTProgram r d) :
    Except String (fab.Member → ImageFamily d) := do
  linkMembers fab (← prepareMembers fab env k)

theorem members_linked {fab : SyncFabric r} {env : RigEnv r} {k : RTProgram r d}
    {plans : fab.Member → ImageFamily d} (ok : layoutMembers fab env k = .ok plans)
    (i : fab.Member) (j : d.Index) :
    covers fab k = true ∧ linkProgram (blocksAt (plans i).blocks j) =
      some ((plans i).sym,(plans i).image j) := by
  refine ⟨?_,(plans i).linked j⟩
  by_cases h : covers fab k
  · exact h
  · have failed : projectMembers fab env k = .error "program outside synchronization domain" := by
      unfold projectMembers
      split <;> first | contradiction | rfl
    unfold layoutMembers prepareMembers at ok
    split at ok <;> first | contradiction | rename_i e; rw [failed] at e; contradiction

private def layoutUsing (fab : BroadcastPlan r) (env : RigEnv r) (k : RTProgram r d)
    (libraries : (i : BoardId r) → Nat → Option (RTLibrary r.boards[i].kind (env i).entryStk)) := do
  let _ ← requireSome (checkPhases true k) "invalid startup barrier phase"
  unless fab.destination.toNat < 65536 do throw "fabric destination out of range"
  let planned := coherent (fun _ => true) k fun i =>
    boardBlocks (dense fab) i (env i) (libraries i) k
  let blocks ← collectActive r (fun _ => true) fun i _ => planned i
  let rows ← linkActive r (fun _ => true) blocks
  return fun i => rows i rfl

def checkLayout (fab : BroadcastPlan r) (env : RigEnv r) (k : RTProgram r d) :=
  layoutUsing fab env k fun i => resolveLibrary (env i) none

def checkCached (fab : BroadcastPlan r) (env : RigEnv r) (k : RTProgram r d) (cache : Libraries env) :=
  layoutUsing fab env k fun i => resolveLibrary (env i) (cache i)

theorem checkCached_eq (fab : BroadcastPlan r) (env : RigEnv r) (k : RTProgram r d)
    (cache : Libraries env) : checkCached fab env k cache = checkLayout fab env k := by
  exact congrArg (layoutUsing fab env k) (funext fun i => resolveLibrary_eq (env i) (cache i))


section Point
open Point (dom Part)
variable {r : Rig} {m : RigidIsland r dom} {i : BoardId r}

private theorem okStep {α β : Type} {x : Except String α}
    {f : α → Except String β} {y : β} (h : x >>= f = .ok y) :
    ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x with
  | error e => contradiction
  | ok z => exact ⟨z,rfl,h⟩

private theorem collect_ok {n} {F : Fin n → Type}
    {f : (i : Fin n) → Except String (F i)} {out}
    (ok : collectBoards n f = .ok out) (j : Fin n) : f j = .ok (out j) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [collectBoards] at ok
    obtain ⟨a,ha,ok⟩ := okStep ok
    obtain ⟨b,hb,ok⟩ := okStep ok
    cases ok
    cases j using Fin.cases with
    | zero => exact ha
    | succ j => exact ih hb j

private theorem coherent_origin {active : BoardId r → Bool} {k : RTProgram r d}
    {make : BoardId r → Except String (List (Block d))} {bs} (on : active i)
    (ok : coherent active k make i = .ok bs) :
    ∃ raw wide, make i = .ok raw ∧ Reach.applyPlan raw wide = bs := by
  unfold coherent at ok
  cases h : tests k with
  | nil =>
    rw [h] at ok
    refine ⟨bs,fun _ => false,ok,?_⟩
    apply List.ext_getElem?
    intro n
    simp [Reach.applyPlan,Reach.select]
  | cons b rest =>
    rw [h] at ok
    cases hp : prepareFeedback active (b::rest) make with
    | error e => simp [hp,Except.map] at ok
    | ok f =>
      have eq : f i = bs := by simpa [hp,Except.map] using ok
      unfold prepareFeedback at hp
      obtain ⟨raw,rows,hp⟩ := okStep hp
      have member := collect_ok rows i
      simp only [on,↓reduceIte] at member
      dsimp only at hp
      obtain ⟨plan,_,hp⟩ := okStep hp
      cases hp
      exact ⟨_,_,member,eq⟩

private theorem collected {α : Type} {active : BoardId r → Bool}
    {f : (i : BoardId r) → active i → Except String α} {rows}
    (ok : collectActive r active f = .ok rows) (h : active i) :
    f i h = .ok (rows i h) := by
  have e := collect_ok ok i
  simp only [h,↓reduceDIte] at e
  obtain ⟨x,hx,e⟩ := okStep e
  have chosen : (fun _ : active i => x) = rows i := Except.ok.inj e
  rw [← chosen]
  exact hx

private theorem active_row {dom : ParamDomain} {active : BoardId r → Bool}
    {f : (i : BoardId r) → active i → Except String (List (Block dom))} {blocks rows}
    (compiled : collectActive r active f = .ok blocks)
    (ok : linkActive r active blocks = .ok rows) (h : active i) :
    f i h = .ok (rows i h).blocks := by
  have placed : relocate (blocks i h) = .ok (rows i h) := collected ok h
  have hb := collected compiled h
  generalize blocks i h = bs at hb placed
  generalize rows i h = im at placed ⊢
  unfold relocate requireSome at placed
  cases eq : link bs with
  | none => rw [eq] at placed; contradiction
  | some f =>
    rw [eq] at placed
    cases placed
    unfold link at eq
    dsimp only at eq
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    cases eq;exact hb

private theorem piece_words {p : Part} {a : Body dom}
    (ok : requireSome (checkSymbolic dom p) "invalid symbolic wait" = .ok a) :
    a.words 0 = p.emit 0 := by
  cases p with
  | words xs =>
    simp only [checkSymbolic,fixed] at ok
    split at ok <;> cases ok
    rfl
  | linear | timer => cases ok;rfl
  | compact _ _ h => contradiction


private inductive Linear : Nat → List (Draft dom) → List Instr → Prop
  | nil : Linear j [] []
  | cons {j} (b : Body dom) {ds words} (rest : Linear (j+1) ds words) :
      Linear j (⟨b,.term (.fallthrough (j+1))⟩::ds) (b.words 0 ++ words)

private theorem pieces {s t : Array (Draft dom)} {ps : List Part} {y}
    (ok : (forIn ps PUnit.unit (fun p _ => (do
       let a ← liftM <| requireSome (checkSymbolic dom p) "invalid symbolic wait"
       push a (.term (.fallthrough ((← here)+1)))
       return .yield PUnit.unit : Build dom (ForInStep PUnit)))) s = .ok (y,t)) :
    ∃ ds, t.toList = s.toList ++ ds ∧ Linear s.size ds (ps.flatMap (·.emit 0)) := by
  induction ps generalizing s with
  | nil =>
    cases ok
    exact ⟨[],by simp,.nil⟩
  | cons p ps ih =>
    rw [List.forIn_cons] at ok
    cases h : requireSome (checkSymbolic dom p) "invalid symbolic wait" with
    | error e => rw [h] at ok;contradiction
    | ok b =>
      rw [h] at ok
      obtain ⟨ds,eq,tail⟩ := ih (s := s.push ⟨b,.term (.fallthrough (s.size+1))⟩) ok
      rw [Array.size_push] at tail
      rw [List.flatMap_cons,← piece_words h]
      exact ⟨_,by rw [eq,Array.toList_push,List.append_assoc];rfl,.cons b tail⟩

private theorem emitted {stk} {lib : RTLibrary r.boards[i].kind stk}
    {s t : Array (Draft dom)}
    (ok : (emitIsland m i lib).run s = .ok ((),t)) :
    ∃ code, scheduleWith .loopFixed3Word m i (fun _ => some lib) = .ok code ∧
      ∀ ps, code.segments = [⟨ps,none⟩] → ∃ ds, t.toList = s.toList ++ ds ∧ Linear s.size ds (ps.flatMap (·.emit 0)) := by
  unfold emitIsland at ok
  cases h : scheduleWith .loopFixed3Word m i (fun _ => some lib) with
  | error e => rw [h] at ok; contradiction
  | ok code =>
    refine ⟨_,rfl,?_⟩
    intro ps eq
    rw [h] at ok
    cases h' : checkBackedge m i code none with
    | error e => simp [StateT.run,bind,StateT.bind,liftM,monadLift,MonadLift.monadLift,StateT.lift,Except.bind,h',Except.mapError,pure,Except.pure] at ok
    | ok b =>
      simp only [StateT.run,bind,StateT.bind,liftM,monadLift,MonadLift.monadLift,StateT.lift,Except.bind,h',Except.mapError,pure,Except.pure,eq,List.forIn_cons,List.forIn_nil] at ok
      split at ok <;> try contradiction
      rename_i a he
      split at he <;> try contradiction
      rename_i b hb
      split at hb <;> try contradiction
      rename_i c hc
      obtain ⟨y,t'⟩ := c
      cases hb
      cases he
      cases ok
      exact pieces hc

private inductive Flat : List (Draft dom) → List Instr → Prop
  | halt (b : Body dom) : Flat [⟨b,.term .haltHold⟩] (b.words 0 ++ [.nop .hold])
  | next {n ds words} (b : Body dom) (tail : Flat ds words) :
      Flat (⟨b,.term (.fallthrough n)⟩::ds) (b.words 0 ++ words)

  | park {n ds words} (b : Body dom) (tail : Flat ds words) :
      Flat (⟨b,.term (.barrierHold n)⟩::ds) (b.words 0 ++ [.nop .hold] ++ words)

private theorem Flat.safe {ds xs} (h : Flat ds xs) : xs.all Instr.pcIndependent := by
  induction h with
  | halt b => rw [List.all_append,b.independent];rfl
  | next b _ ih | park b _ ih => simp only [List.all_append,b.independent,ih];rfl

private theorem Linear.close {j ds xs ys ws} (pre : Linear j ds xs) (last : Flat ys ws) :
    Flat (ds ++ ys) (xs ++ ws) := by
  induction pre with
  | nil => exact last
  | cons b _ ih => rw [List.append_assoc];exact .next b ih

private theorem ending {fab : Dispatch r} {s t : Array (Draft dom)}
    {suffix : List Instr} (term : Terminal (fab.release i .steady .wake true) suffix)
    (ok : (control fab i .shutdown).run s = .ok ((),t)) :
    ∃ ds, t.toList = s.toList ++ ds ∧ Flat ds (suffix ++ [.clo rsmAddr 0 .next,.nop .hold]) := by
  generalize h : fab.release i .steady .wake true = code at term
  simp only [control,barrier,h] at ok
  cases term
  · let last : Body dom := fixedOfAllowed [.clo rsmAddr 0 .next] (by decide)
    have eq : s.push ⟨last,.term .haltHold⟩ = t := congrArg Prod.snd (Except.ok.inj ok)
    exact ⟨_,eq ▸ Array.toList_push,.halt last⟩
  case send xs ys x y =>
    let last : Body dom := fixedOfAllowed [.clo rsmAddr 0 .next] (by decide)
    let a := s.push ⟨fixedOfAllowed xs x,.term (.fallthrough (s.size+1))⟩
    let b := a.push ⟨fixedOfAllowed ys y,.term (.fallthrough (s.size+2))⟩
    have fx : fixed (d := dom) xs = some (fixedOfAllowed xs x) := dite_eq_left x
    have fy : fixed (d := dom) ys = some (fixedOfAllowed ys y) := dite_eq_left y
    have eq : b.push ⟨last,.term .haltHold⟩ = t := by
      simp only [StateT.run,bind,StateT.bind,here,get,getThe,MonadStateOf.get,StateT.get,liftM,
        monadLift,MonadLift.monadLift,StateT.lift,Except.bind,pure,StateT.pure,Except.pure] at ok
      simp only [← Array.forIn_toList] at ok
      simp only [List.forIn_cons,List.forIn_nil,words,fx,fy] at ok
      exact congrArg Prod.snd (Except.ok.inj ok)
    subst t
    rw [List.append_assoc]
    exact ⟨_,by simp [a,b],.next (n := s.size+1) (fixedOfAllowed xs x)
      (.next (n := s.size+2) (fixedOfAllowed ys y) (.halt last))⟩
  case receive xs ys x y =>
    let last : Body dom := fixedOfAllowed [.clo rsmAddr 0 .next] (by decide)
    let a := s.push ⟨fixedOfAllowed xs x,.term (.barrierHold (s.size+1))⟩
    let b := a.push ⟨fixedOfAllowed ys y,.term (.fallthrough (s.size+2))⟩
    let c := b.push ⟨linear 0,.term (.fallthrough (s.size+3))⟩
    have fx : fixed (d := dom) xs = some (fixedOfAllowed xs x) := dite_eq_left x
    have fy : fixed (d := dom) ys = some (fixedOfAllowed ys y) := dite_eq_left y
    have eq : c.push ⟨last,.term .haltHold⟩ = t := by
      simp only [StateT.run,bind,StateT.bind,here,get,getThe,MonadStateOf.get,StateT.get,liftM,
        monadLift,MonadLift.monadLift,StateT.lift,Except.bind,pure,StateT.pure,Except.pure] at ok
      simp only [← Array.forIn_toList] at ok
      simp only [List.forIn_cons,List.forIn_nil,words,fx,fy] at ok
      exact congrArg Prod.snd (Except.ok.inj ok)
    subst t
    rw [List.append_assoc]
    exact ⟨_,by simp [a,b,c],.park (n := s.size+1) (fixedOfAllowed xs x)
      (.next (n := s.size+2) (fixedOfAllowed ys y) (.next (n := s.size+3) (linear 0) (.halt last)))⟩

private theorem Flat.encoded {ds xs} (flat : Flat ds xs)
    {resolve : Draft dom → Except String (Block dom)}
    (exactTerm : ∀ b term, resolve ⟨b,.term term⟩ = .ok ⟨b,term⟩)
    {sym pc client more ws} (made : ds.mapM resolve = .ok client)
    (built : linkerEmit sym pc ((client++more).map (·.atIndex 0)) = some ws) :
    ∃ tail, ws = xs.map encode ++ tail := by
  induction flat generalizing client pc ws with
  | halt b =>
    rw [List.mapM_cons,exactTerm] at made
    change Except.ok (ε := String) [_] = _ at made
    cases made
    rw [List.cons_append,List.map_cons,linkerEmit] at built
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_,ht,built⟩ := Option.bind_eq_some_iff.mp built
    cases ht
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp built
    exact ⟨_,(Option.some.inj built).symm⟩
  | next b _ ih | park b _ ih =>
    rw [List.mapM_cons,exactTerm] at made
    obtain ⟨a,ha,made⟩ := okStep made
    cases ha
    obtain ⟨ys,hs,made⟩ := okStep made
    cases made
    rw [List.cons_append,List.map_cons,linkerEmit] at built
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨branch,ht,built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_,rest,built⟩ := Option.bind_eq_some_iff.mp built
    cases built
    obtain ⟨tail,eq⟩ := ih hs rest
    first
    | have empty : branch = [] := List.eq_nil_of_length_eq_zero (resolveTerm_length ht)
      exact ⟨tail,by rw [eq,empty,List.append_nil,List.map_append,List.append_assoc];rfl⟩
    | have hold := resolve_hold rfl ht
      exact ⟨tail,by rw [eq,hold];simp only [List.map_append,List.append_assoc];rfl⟩


private theorem built {fab : Dispatch r} {env : BoardEnv r.boards[i].kind}
    {lib : RTLibrary r.boards[i].kind env.entryStk} {draft}
    {suffix : List Instr} (term : Terminal (fab.release i .steady .wake true) suffix)
    (ok : ((do
      control fab i .startup
      compileNode fab i env lib 0 env.callerWidth (.island m)
      control fab i .shutdown : Build dom Unit)).run #[] = .ok ((),draft)) :
    ∃ code, scheduleWith .loopFixed3Word m i (fun _ => some lib) = .ok code ∧
      ∀ ps, code.segments = [⟨ps,none⟩] → Flat draft.toList
        ([.glo condReg 0,runningRsm] ++ (ps.flatMap (·.emit 0) ++ (suffix ++ [Instr.clo rsmAddr 0 .next,.nop .hold]))) := by
  let first : Body dom := fixedOfAllowed [.glo condReg 0,runningRsm] (by decide)
  let start : Array (Draft dom) := #[⟨first,.term (.fallthrough 1)⟩]
  change ((emitIsland m i lib).run start >>= fun (_,next) =>
    (control fab i .shutdown).run next) = .ok ((),draft) at ok
  obtain ⟨⟨_,next⟩,h,e⟩ := okStep ok
  obtain ⟨code,plan,f⟩ := emitted h
  obtain ⟨last,l,flat⟩ := ending term e
  refine ⟨_,plan,?_⟩
  intro ps eq
  obtain ⟨ds,d,p⟩ := f ps eq
  rw [l,d,List.append_assoc]
  exact Flat.next (n := 1) first (p.close flat)


private theorem mapped {α β : Type} {as : Array α} {bs : Array β}
    {f : α → Except String β} (ok : as.mapM f = .ok bs) :
    as.toList.mapM f = .ok bs.toList := by
  obtain ⟨as⟩ := as
  change Array.mapM f as.toArray = _ at ok
  rw [List.mapM_toArray] at ok
  change (as.mapM f >>= fun zs => Except.ok zs.toArray) = _ at ok
  obtain ⟨zs,h,eq⟩ := okStep ok
  cases eq
  exact h

private theorem board_scheduled {fab : Dispatch r} {env : BoardEnv r.boards[i].kind}
    {library : Nat → Option (RTLibrary r.boards[i].kind env.entryStk)} {out : ImageFamily dom}
    {suffix : List Instr} (term : Terminal (fab.release i .steady .wake true) suffix)
    (ok : boardBlocks fab i env library (.island m) = .ok out.blocks) :
    Point.Layout m i (out.image 0) suffix := by
  unfold boardBlocks at ok
  obtain ⟨lib,hl,ok⟩ := okStep ok
  obtain ⟨⟨_,draft⟩,step,ok⟩ := okStep ok
  obtain ⟨client,hc,ok⟩ := okStep ok
  obtain ⟨more,hm,eq⟩ := okStep ok
  obtain ⟨code,plan,f⟩ := built (env := env) (m := m) (lib := lib) term step
  obtain ⟨sites,lookup,cal,ordered,pack,segments⟩ := Point.scheduled plan
  refine ⟨_,_,ordered,⟨_,_,pack⟩,?_⟩
  intro xs entries
  obtain ⟨ps,hps,gaps⟩ := segments xs entries
  have linked := out.linked 0
  have same : (client++more).toList = out.blocks := Except.ok.inj eq
  unfold linkProgram at linked
  rw [← same,Array.toList_append] at linked
  obtain ⟨_,_,linked⟩ := Option.bind_eq_some_iff.mp linked
  obtain ⟨words,emit,linked⟩ := Option.bind_eq_some_iff.mp linked
  simp only [blocksAt,List.toList_toArray] at emit
  obtain ⟨tail,layout⟩ := (f ps hps).encoded (fun _ _ => rfl) (mapped hc) emit
  have image : words.toArray = out.image 0 := congrArg Prod.snd (Option.some.inj linked)
  have safe := (f ps hps).safe
  simp only [List.all_append,Bool.and_eq_true] at safe
  exact ⟨_,tail,gaps,safe.2.1,by rw [← image,List.toList_toArray,List.append_assoc];exact layout⟩


theorem broadcast_layout {fab : BroadcastPlan r} {env : RigEnv r} {plans} {suffix}
    (ok : checkLayout fab env (.island m) = .ok plans)
    (term : Terminal (Barrier.fragment fab i .steady .wake true) suffix) :
    Point.Layout m i ((plans i).image 0) suffix := by
  unfold checkLayout layoutUsing at ok
  obtain ⟨_,_,ok⟩ := okStep ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨_,prepared,ok⟩ := okStep ok
  obtain ⟨rows,h,ok⟩ := okStep ok
  cases ok
  exact board_scheduled (out := rows i rfl) term (active_row (i := i) prepared h rfl)

theorem point_dense {fab : BroadcastPlan r} {env : RigEnv r} {plans}
    (ok : checkLayout fab env (.island m) = .ok plans) (solo : receivers fab = []) :
    Point.Layout m fab.master ((plans fab.master).image 0) := by
  apply broadcast_layout ok
  rw [Barrier.terminalSolo fab solo]
  exact .send [] [] rfl rfl

theorem member_layout {fab : SyncFabric r} {env : RigEnv r} {plans} {suffix}
    (ok : layoutMembers fab env (.island m) = .ok plans) (h : i ∈ fab.members)
    (term : Terminal (Barrier.domain fab i .steady .wake true) suffix) :
    Point.Layout m i ((plans ⟨i,h⟩).image 0) suffix := by
  unfold layoutMembers at ok
  obtain ⟨blocks,prep,ok⟩ := okStep ok
  unfold prepareMembers at prep
  split at prep <;> try contradiction
  cases prep
  rename_i _ prep
  unfold projectMembers at prep
  dsimp only at prep
  split at prep <;> try contradiction
  obtain ⟨_,_,prep⟩ := okStep prep
  obtain ⟨_,prepared,prep⟩ := okStep prep
  cases prep
  unfold linkMembers at ok
  obtain ⟨rows,h',ok⟩ := okStep ok
  cases ok
  have active := (fab.mem_members i).mp h
  exact board_scheduled (out := rows i active) term (active_row prepared h' active)

theorem point_members {env : RigEnv r} {plans}
    (ok : layoutMembers (.single i) env (.island m) = .ok plans)
    (h : i ∈ (SyncFabric.single i).members) :
    Point.Layout m i ((plans ⟨i,h⟩).image 0) := by
  apply member_layout ok h
  rw [Barrier.single_empty]
  exact .none

end Point

section Placement
variable {r : Rig} {d : ParamDomain} {i : BoardId r}

private abbrev Row (d : ParamDomain) := Array (Draft d)

private structure Grows (a b : Row d) : Prop where
  size : a.size ≤ b.size
  keep : ∀ k, k < a.size → b[k]? = a[k]?

private theorem Grows.refl (a : Row d) : Grows a a := ⟨Nat.le_refl _,fun _ _ => rfl⟩

private theorem Grows.trans {a b c : Row d} (h : Grows a b) (g : Grows b c) : Grows a c :=
  ⟨Nat.le_trans h.size g.size,fun k hk => (g.keep k (Nat.lt_of_lt_of_le hk h.size)).trans (h.keep k hk)⟩

private theorem Grows.pushOne (a : Row d) (v : Draft d) : Grows a (a.push v) :=
  ⟨by simp,by intro k hk; simp [Array.getElem?_push, Nat.ne_of_lt hk]⟩

private theorem step {α β : Type} {a b : Row d}
    {f : Build d α} {g : α → Build d β} {z : β}
    (ok : (f >>= g) a = .ok (z,b)) :
    ∃ x m, f a = .ok (x,m) ∧ g x m = .ok (z,b) := by
  change (f a >>= _) = _ at ok
  obtain ⟨⟨x,m⟩,h,k⟩ := okStep ok
  exact ⟨x,m,h,k⟩

private def Appends {α : Type} (f : Build d α) := ∀ {a b x}, f a = .ok (x,b) → Grows a b

private theorem Appends.bind {α β : Type} {f : Build d α} {g : α → Build d β}
    (h : Appends f) (k : ∀ x, Appends (g x)) : Appends (f >>= g) := by
  intro a b x ok
  obtain ⟨u,_,p,q⟩ := step ok
  exact (h p).trans (k u q)

private theorem pure_grows {α : Type} {x : α} : Appends (d := d) (pure x) := by
  intro a b x ok;cases ok;exact .refl _

private theorem here_grows : Appends (d := d) here := by
  intro a b x ok;cases ok;exact .refl _

private theorem lift_grows {α : Type} {f : Except String α} :
    Appends (d := d) (liftM f) := by
  intro a b x ok;cases f <;> cases ok;exact .refl _

private theorem push_grows {v : Body d} {e} : Appends (push v e) := by
  intro a b x ok;cases ok;exact .pushOne _ _

private theorem words_grows {xs term} : Appends (d := d) (words xs term) :=
  here_grows.bind fun _ => lift_grows.bind fun _ => push_grows

private theorem for_grows {α β : Type} {f : α → β → Build d (ForInStep β)} {xs : List α} {y : β}
    (h : ∀ x z, Appends (f x z)) : Appends (forIn xs y f) := by
  induction xs generalizing y with
  | nil => rw [List.forIn_nil];exact pure_grows
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Appends.bind (h x y)
    intro z;cases z
    · exact pure_grows
    · exact ih

private theorem barrier_grows {fab : Dispatch r} {phase msg term} :
    Appends (d := d) (barrier fab i phase msg term) := by
  unfold barrier
  apply here_grows.bind
  intro base
  apply lift_grows.bind
  intro xs
  simp only [← Array.forIn_toList]
  apply Appends.bind
  · apply for_grows
    intro b z
    exact words_grows.bind fun _ => pure_grows
  · intro;exact pure_grows

private theorem emit_grows {m : RigidIsland r d} {stk} {lib : RTLibrary r.boards[i].kind stk} {gap} :
    Appends (emitIsland m i lib gap) := by
  unfold emitIsland
  apply Appends.bind lift_grows
  intro code
  apply Appends.bind lift_grows
  intro _
  apply Appends.bind
  · apply for_grows
    intro seg z
    apply Appends.bind
    · apply for_grows
      intro p _
      exact lift_grows.bind fun _ => here_grows.bind fun _ => push_grows.bind fun _ => pure_grows
    · intro
      split
      · exact here_grows.bind fun _ => push_grows.bind fun _ => pure_grows
      · exact pure_grows
  · intro;exact pure_grows

private theorem ctrl_grows {fab : Dispatch r} {act} : Appends (d := d) (control fab i act) := by
  cases act with
  | startup => exact words_grows
  | shutdown => exact barrier_grows.bind fun _ => words_grows
  | waitExtTrigger cfg =>
    rw [control]
    split
    · apply Appends.bind
      · unfold trigger
        apply Appends.bind lift_grows
        intro ⟨xs,ys⟩
        dsimp only
        apply Appends.bind here_grows
        intro;apply Appends.bind words_grows
        intro;exact words_grows
      · intro;exact barrier_grows
    · exact barrier_grows
  | waitScpData tag =>
    simp only [control]
    split
    · split
      · exact here_grows.bind fun _ => words_grows.bind fun _ => words_grows.bind fun _ => barrier_grows
      · exact barrier_grows
    · intro a b x ok;contradiction

private theorem call_grows {fab : Dispatch r} {env : BoardEnv r.boards[i].kind}
    {lib : RTLibrary r.boards[i].kind env.entryStk} {depth base id args} :
    Appends (d := d) (compileNode fab i env lib depth base (.masterCall id args)) := by
  rw [compileNode]
  split
  · apply Appends.bind lift_grows
    intro fn
    apply Appends.bind lift_grows
    intro entry
    dsimp only
    split
    · exact lift_grows.bind fun _ => here_grows.bind fun _ => push_grows.bind fun _ =>
        words_grows.bind fun _ => barrier_grows
    · intro a b x ok;contradiction
  · exact barrier_grows

/-- Exact control sites, relative to the block table of a single active row.
    The intervals for leaf schedules and synchronization are opaque here. -/
def ControlShape (atSite : Nat → List Instr → RelocTerm → Prop) (base : Nat) :
    RTProgram r d → Nat → Nat → Nat → Prop
  | .seq x y, depth, a, b => ∃ mid,
      ControlShape atSite base x depth a mid ∧ ControlShape atSite base y depth mid b
  | .constBranch yes no, depth, a, b => ∃ split bypass,
      a ≤ split ∧ atSite split [] (.constBranch condReg (bypass+1) (split+1)) ∧
      ControlShape atSite base no depth (split+1) bypass ∧
      atSite bypass [] (.jumpAbs b) ∧ ControlShape atSite base yes depth (bypass+1) b
  | .repeatUntil n body, depth, a, b =>
      if n > 0 then
        let saved := BitVec.ofNat 8 (32+base+depth-1)
        ∃ init stop footer,
          n < 2^32 ∧ stop ≤ footer ∧
          atSite init (retrySetup n) (.fallthrough (init+1)) ∧
          ControlShape atSite base body (depth+1) (init+1) stop ∧
          atSite footer footerWords (.branchRel latchReg (init+1) (footer+1)) ∧
          (if depth > 0 then
            init = a+1 ∧ b = footer+2 ∧
            atSite a [.alu .bor saved (.reg retryReg) (.imm 0)] (.fallthrough (a+1)) ∧
            atSite (footer+1) [.alu .bor retryReg (.reg saved) (.imm 0),.nop .next] (.fallthrough b)
          else init = a ∧ b = footer+1)
      else a = b
  | _, _, a, b => a ≤ b

private abbrev Site := Nat → List Instr → RelocTerm → Prop
private def Contains (atSite : Site) (j : d.Index) (a : Nat) (xs : Row d) :=
  ∀ k b t, a ≤ k → xs[k]? = some ⟨b,.term t⟩ → atSite k (b.words j) t

private theorem Contains.sub {xs ys : Row d} {j : d.Index} {f : Site}
    (h : Contains f j a ys) (le : a ≤ b) (e : Grows xs ys) : Contains f j b xs := by
  intro k v t lo hit
  apply h k v t (Nat.le_trans le lo)
  rw [e.keep k (Array.getElem?_eq_some_iff.mp hit).choose,hit]

private structure Region (k : RTProgram r d) (base depth : Nat) (a b : Row d) : Prop where
  grows : Grows a b
  sites : ∀ f j, Contains f j a.size b → ControlShape f base k depth a.size b.size

private theorem region_seq {a b : Row d} {k l : RTProgram r d} {base depth : Nat}
    {p q : Build d Unit}
    (left : ∀ {x y}, p x = .ok ((),y) → Region k base depth x y)
    (right : ∀ {x y}, q x = .ok ((),y) → Region l base depth x y)
    (ok : (p >>= fun _ => q) a = .ok ((),b)) : Region (.seq k l) base depth a b := by
  obtain ⟨_,m,h,z⟩ := step ok
  have x := left h
  have y := right z
  refine ⟨x.grows.trans y.grows,?_⟩
  intro f j e
  rw [ControlShape]
  exact ⟨m.size,x.sites f j (e.sub (by omega) y.grows),y.sites f j (e.sub x.grows.size (.refl _))⟩

private abbrev blank (d : ParamDomain) (n : Nat) : Draft d :=
  ⟨fixedOfAllowed [] rfl,.term (.fallthrough (n+1))⟩

private theorem choice {a b : Row d} {yes no : RTProgram r d} {base depth : Nat}
    {fab : Dispatch r} {env : BoardEnv r.boards[i].kind}
    {lib : RTLibrary r.boards[i].kind env.entryStk}
    (iy : ∀ {x y}, compileNode fab i env lib depth base yes x = .ok ((),y) → Region yes base depth x y)
    (ino : ∀ {x y}, compileNode fab i env lib depth base no x = .ok ((),y) → Region no base depth x y)
    (ok : compileNode fab i env lib depth base (.constBranch yes no) a = .ok ((),b)) :
    Region (.constBranch yes no) base depth a b := by
  rw [compileNode] at ok
  obtain ⟨_,m,s,ok⟩ := step ok
  obtain ⟨_,_,e,ok⟩ := step ok
  cases e
  obtain ⟨_,_,e,ok⟩ := step ok
  cases e
  obtain ⟨_,n,h,ok⟩ := step ok
  obtain ⟨_,_,e,ok⟩ := step ok
  cases e
  obtain ⟨_,_,e,ok⟩ := step ok
  cases e
  obtain ⟨_,_,e,ok⟩ := step ok
  cases e
  obtain ⟨_,p,g,ok⟩ := step ok

  have first := barrier_grows s
  have lo : Region no base depth (m.push (blank d m.size)) n := ino h
  have hi : Region yes base depth (n.push (blank d n.size)) p := iy g
  have left : m.size+1 ≤ n.size := by simpa using lo.grows.size
  have right : n.size+1 ≤ p.size := by simpa using hi.grows.size
  have grow := (((first.trans (.pushOne m _)).trans lo.grows).trans (.pushOne n _)).trans hi.grows
  have ma := first.size
  let fork := RelocTerm.constBranch condReg (n.size+1) (m.size+1)
  let patched := (p.modify m.size fun v => {v with exit := .term fork}).modify n.size
    fun v => {v with exit := .term (.jumpAbs p.size)}
  have eq : patched = b := by
    have z := congrArg Prod.snd (Except.ok.inj ok)
    simpa only [patched,fork,Array.size_push,Array.size_modify] using z
  subst b
  have sz : patched.size = p.size := by simp [patched]
  have untouched (k : Nat) (h1 : n.size ≠ k) (h2 : m.size ≠ k) :
      patched[k]? = p[k]? := by simp only [patched,Array.getElem?_modify,h1,h2,↓reduceIte]
  refine ⟨⟨by rw [sz];exact grow.size,fun k hk =>
    (untouched k (by omega) (by omega)).trans (grow.keep k hk)⟩,?_⟩
  intro f j e
  rw [ControlShape,sz]
  refine ⟨m.size,n.size,ma,?_,?_,?_,?_⟩
  · apply e _ (fixedOfAllowed [] rfl) _ ma
    have less : m.size < (n.push (blank d n.size)).size := by simp;omega
    simp only [patched,Array.getElem?_modify,show n.size ≠ m.size by omega,↓reduceIte,
      hi.grows.keep _ less, Array.getElem?_push, lo.grows.keep m.size (by simp)]
    simp [fork,blank,show m.size ≠ n.size by omega]
  · have sub : Contains f j (m.push (blank d m.size)).size n := by
      intro k v t lk eq
      simp only [Array.size_push] at lk
      have lt := (Array.getElem?_eq_some_iff.mp eq).choose
      apply e k v t (by omega)
      rw [untouched k (by omega) (by omega),hi.grows.keep k (by simp;omega),
        Array.getElem?_push,ite_eq_right (by omega),eq]
    simpa using lo.sites f j sub
  · apply e _ (fixedOfAllowed [] rfl) _ (by omega)
    simp only [patched,Array.getElem?_modify,show m.size ≠ n.size by omega,↓reduceIte,
      hi.grows.keep n.size (by simp),Array.getElem?_push]
    rfl
  · have sub : Contains f j (n.push (blank d n.size)).size p := by
      intro k v t lk eq
      simp only [Array.size_push] at lk
      apply e k v t (by omega)
      rw [untouched k (by omega) (by omega),eq]
    simpa using hi.sites f j sub

private structure Slot (a b : Row d) (xs : List Instr) (t : RelocTerm) : Prop where
  grows : Grows a b
  len : b.size = a.size + 1
  site : ∀ f j, Contains f j a.size b → f a.size xs t

private theorem slot {a b : Row d} {xs : List Instr} {t : Option RelocTerm}
    (ok : words xs t a = .ok ((),b)) : Slot a b xs (t.getD (.fallthrough (a.size+1))) := by
  unfold words at ok
  obtain ⟨_,_,h,ok⟩ := step ok
  cases h
  unfold fixed at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨.pushOne _ _, Array.size_push _,fun _ _ g =>
      g _ (fixedOfAllowed xs h) _ (Nat.le_refl _) (by simp)⟩
  · contradiction

private theorem repeat_region {a b : Row d} {body : RTProgram r d} {n base depth : Nat}
    {fab : Dispatch r} {env : BoardEnv r.boards[i].kind}
    {lib : RTLibrary r.boards[i].kind env.entryStk}
    (ih : ∀ {x y}, compileNode fab i env lib (depth+1) base body x = .ok ((),y) →
      Region body base (depth+1) x y)
    (ok : compileNode fab i env lib depth base (.repeatUntil n body) a = .ok ((),b)) :
    Region (.repeatUntil n body) base depth a b := by
  rw [compileNode] at ok
  split at ok
  · rename_i pos
    dsimp only at ok
    split at ok
    · rename_i bound
      let saved := BitVec.ofNat 8 (32+base+depth-1)
      let act : Build d Unit := match body with
        | .island m => emitIsland m i lib (if n > 1 then some retryGap else none)
        | _ => compileNode fab i env lib (depth+1) base body
      have run {x y} (e : act x = .ok ((),y)) : Region body base (depth+1) x y := by
        unfold act at e
        split at e
        · have g := emit_grows e
          exact ⟨g,fun _ _ _ => g.size⟩
        · exact ih e
      let tail : Nat → Build d Unit := fun head => do
        barrier fab i .steady .decision
        let footer ← here
        words footerWords (some (.branchRel latchReg head (footer+1)))
        if depth > 0 then words [.alu .bor retryReg (.reg saved) (.imm 0),.nop .next]
      let save := if depth > 0 then words [.alu .bor saved (.reg retryReg) (.imm 0)] else (pure () : Build d Unit)
      have core : (do
          save
          words (retrySetup n)
          let head ← here
          act
          tail head : Build d Unit) a = .ok ((),b) := by
        unfold save act tail
        by_cases nested : depth > 0 <;> cases body <;> simp only [nested,↓reduceIte] at ok ⊢ <;> exact ok
      obtain ⟨_,ini,pre,core⟩ := step core
      obtain ⟨_,start,h,core⟩ := step core
      obtain ⟨_,_,e,core⟩ := step core
      cases e
      obtain ⟨_,stop,ex,core⟩ := step core
      have inner := run ex
      unfold tail at core
      obtain ⟨_,foot,barr,core⟩ := step core
      obtain ⟨_,_,e,core⟩ := step core
      cases e
      obtain ⟨_,endAt,z,post⟩ := step core
      have x := slot h
      have y := slot z
      have g := barrier_grows barr
      have before : Grows a ini := by
        unfold save at pre
        split at pre
        · exact words_grows pre
        · cases pre;exact .refl _
      have after : Grows endAt b := by
        split at post
        · exact words_grows post
        · cases post;exact .refl _
      have exit := y.grows.trans after
      have tailExt := g.trans exit
      have endBody := inner.grows.trans tailExt
      have all := before.trans (x.grows.trans endBody)
      refine ⟨all,?_⟩
      intro f j e
      rw [ControlShape,ite_eq_left pos]
      have headLe := before.trans x.grows
      refine ⟨ini.size,stop.size,foot.size,bound,g.size,x.site f j (e.sub before.size endBody),?_,?_,?_⟩
      · rw [← x.len];exact inner.sites f j (e.sub headLe.size tailExt)
      · rw [← x.len];exact y.site f j (e.sub ((headLe.trans inner.grows).trans g).size after)
      · unfold save at pre
        by_cases nested : depth > 0
        · rw [ite_eq_left nested] at pre post ⊢
          have s := slot pre
          have t := slot post
          refine ⟨s.len,by rw [t.len,y.len],s.site f j (e.sub (Nat.le_refl _) (x.grows.trans endBody)),?_⟩
          rw [← y.len,t.len]
          exact t.site f j (e.sub ((((headLe.trans inner.grows).trans g).trans y.grows).size) (.refl _))
        · rw [ite_eq_right nested] at pre post ⊢
          cases pre;cases post;exact ⟨rfl,y.len⟩
    · contradiction
  · cases ok
    exact ⟨.refl _,by intros;rw [ControlShape,ite_eq_right (by assumption)]⟩

private theorem region {fab : Dispatch r} {env : BoardEnv r.boards[i].kind}
    {lib : RTLibrary r.boards[i].kind env.entryStk} {base depth} {k : RTProgram r d}
    {a b : Row d} (ok : compileNode fab i env lib depth base k a = .ok ((),b)) :
    Region k base depth a b := by
  induction k generalizing depth a b with
  | seq x y hx hy => rw [compileNode] at ok;exact region_seq hx hy ok
  | constBranch yes no iy ino => exact choice iy ino ok
  | repeatUntil n body ih => exact repeat_region ih ok
  | masterCall => have g := call_grows ok;exact ⟨g,fun _ _ _ => g.size⟩
  | island => rw [compileNode] at ok;have g := emit_grows ok;exact ⟨g,fun _ _ _ => g.size⟩
  | waitScpData | waitExtTrigger =>
    rw [compileNode] at ok;have g := ctrl_grows ok;exact ⟨g,fun _ _ _ => g.size⟩
  | resyncBarrier => rw [compileNode] at ok;have g := barrier_grows ok;exact ⟨g,fun _ _ _ => g.size⟩

private theorem siteMap {f : Draft d → Except String (Block d)} {xs : List (Draft d)}
    {ys : List (Block d)} (ok : xs.mapM f = .ok ys) (k : Nat) {x : Draft d} {y : Block d}
    (atK : xs[k]? = some x) (image : f x = .ok y) : ys[k]? = some y := by
  induction xs generalizing ys k with
  | nil => simp at atK
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨v,h,ok⟩ := okStep ok
    obtain ⟨zs,z,ok⟩ := okStep ok
    cases ok
    cases k with
    | zero =>
      simp at atK
      subst x;rw [h] at image;cases image;rfl
    | succ k => exact ih z k atK

/-- Every split, jump, counter and backedge is placed in the final, linked
    image at each binding. No condition on the internal layout of either arm. -/
def Placed (out : ImageFamily d) (j : d.Index) (id : Nat) (xs : List Instr) (t : RelocTerm) :=
  out.blocks[id]?.map Block.term = some t ∧
  ∃ pc tail, out.sym.entryPc[id]? = some pc ∧
    resolveTerm out.sym (pc+xs.length) t = some tail ∧
    EncodedAt (out.image j) pc (xs ++ tail)

/-- One width choice per block, shared by every binding. The linked term
itself witnesses both targets, the test mode and the physical encoding. -/
def ControlSites (atSite : Nat → List Instr → RelocTerm → Prop) (base : Nat)
    (k : RTProgram r d) (depth first last : Nat) :=
  ∃ wide : Nat → Bool, ControlShape (fun id xs t => atSite id xs (Reach.select (wide id) t))
    base k depth first last

private theorem controlSites {fab : Dispatch r} {env : BoardEnv r.boards[i].kind}
    {library : Nat → Option (RTLibrary r.boards[i].kind env.entryStk)} {out : ImageFamily d}
    {k : RTProgram r d}
    {raw : List (Block d)} {wide : Nat → Bool}
    (ok : boardBlocks fab i env library k = .ok raw) (linked : Reach.applyPlan raw wide = out.blocks)
    (j : d.Index) :
    ∃ stop, ControlSites (Placed out j) env.callerWidth k 0 1 stop := by
  unfold boardBlocks at ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨lib,_,ok⟩ := okStep ok
  obtain ⟨⟨_,draft⟩,built,ok⟩ := okStep ok
  obtain ⟨client,hc,ok⟩ := okStep ok
  obtain ⟨more,_,eq⟩ := okStep ok
  have same : (client++more).toList = raw := Except.ok.inj eq
  unfold StateT.run at built
  obtain ⟨_,_,start,built⟩ := step built
  obtain ⟨_,m,mid,stop⟩ := step built
  have g := ctrl_grows stop
  have h := region mid
  cases start
  refine ⟨m.size,wide,h.sites (fun id xs t => Placed out j id xs (Reach.select (wide id) t)) j ?_⟩
  intro site b t _ hit
  have atD := (g.keep site (Array.getElem?_eq_some_iff.mp hit).choose).trans hit
  have src : draft.toList[site]? = some ⟨b,.term t⟩ := by simpa using atD
  have atC : client.toList[site]? = some ⟨b,t⟩ := siteMap (mapped hc) site src rfl
  let actual := Reach.select (wide site) t
  have chosen : out.blocks[site]? = some (Block.mk b actual) := by
    rw [← linked,← same, Array.toList_append]
    simp only [Reach.applyPlan,List.getElem?_mapIdx,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp atC).choose,atC]
    rfl
  have atId : (blocksAt out.blocks j)[site]? = some ((Block.mk b actual).atIndex j) := by
    simp [blocksAt,chosen]
  obtain ⟨p⟩ := linkProgram_slice (out.linked j) atId
  exact ⟨by rw [chosen];rfl,p.pc,p.tail,p.entry,p.resolved,p.encoded⟩

theorem broadcast_sites {fab : BroadcastPlan r} {env : RigEnv r} {plans} {k : RTProgram r d}
    (ok : checkLayout fab env k = .ok plans) (j : d.Index) (i : BoardId r) :
    ∃ stop, ControlSites (Placed (plans i) j) (env i).callerWidth k 0 1 stop := by
  unfold checkLayout layoutUsing at ok
  obtain ⟨_,_,ok⟩ := okStep ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨_,prepared,ok⟩ := okStep ok
  obtain ⟨rows,h,ok⟩ := okStep ok
  cases ok
  obtain ⟨_,_,made,placed⟩ := coherent_origin (i := i) rfl (active_row (i := i) prepared h rfl)
  exact controlSites (out := rows i rfl) made placed j

theorem member_sites {fab : SyncFabric r} {env : RigEnv r} {plans} {k : RTProgram r d}
    (ok : layoutMembers fab env k = .ok plans) (j : d.Index) (h : i ∈ fab.members) :
    ∃ stop, ControlSites (Placed (plans ⟨i,h⟩) j) (env i).callerWidth k 0 1 stop := by
  unfold layoutMembers at ok
  obtain ⟨blocks,prep,ok⟩ := okStep ok
  unfold prepareMembers at prep
  split at prep <;> try contradiction
  cases prep
  rename_i _ prep
  unfold projectMembers at prep
  dsimp only at prep
  split at prep <;> try contradiction
  obtain ⟨_,_,prep⟩ := okStep prep
  obtain ⟨_,prepared,prep⟩ := okStep prep
  cases prep
  unfold linkMembers at ok
  obtain ⟨rows,h',ok⟩ := okStep ok
  cases ok
  have active := (fab.mem_members i).mp h
  obtain ⟨_,_,made,placed⟩ := coherent_origin (i := i) active (active_row prepared h' active)
  exact controlSites (out := rows i active) made placed j

end Placement

private theorem release_ok {fab : BroadcastPlan r} {i : BoardId r} {phase msg terminal}
    {s t : Array (Draft d)}
    (ok : barrier (dense fab) i phase msg terminal s = .ok ((),t)) :
    ∃ blocks, fragment fab i phase msg terminal = .ok blocks := by
  unfold barrier at ok
  cases h : fragment fab i phase msg terminal with
  | ok xs => exact ⟨xs,rfl⟩
  | error e =>
    simp only [dense,h] at ok
    contradiction

theorem resync_budgets {fab : BroadcastPlan r} {i : BoardId r} {env : RigEnv r} {plans}
    {phase msg route} (ok : checkLayout fab env (.resyncBarrier (dom := d) phase msg) = .ok plans)
    (worker : i ≠ fab.master) (active : (receivers fab).lookup i = some route)
    (rt : route.link = .rtlink) :
    Admission route phase msg ∧ Admission route .steady .wake := by
  unfold checkLayout layoutUsing at ok
  obtain ⟨_,_,ok⟩ := okStep ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨_,prepared,ok⟩ := okStep ok
  obtain ⟨rows,h,ok⟩ := okStep ok
  have row := active_row (i := i) prepared h rfl
  simp only [coherent,tests] at row
  unfold boardBlocks at row
  dsimp only at row
  split at row <;> try contradiction
  obtain ⟨lib,_,row⟩ := okStep row
  obtain ⟨⟨_,draft⟩,built,_⟩ := okStep row
  unfold StateT.run at built
  obtain ⟨_,_,_,built⟩ := step built
  obtain ⟨_,_,init,stop⟩ := step built
  rw [compileNode] at init
  rw [control] at stop
  obtain ⟨_,_,endAt,_⟩ := step stop
  obtain ⟨_,first⟩ := release_ok init
  obtain ⟨_,last⟩ := release_ok endAt
  exact ⟨fragment_admitted first worker active rt,fragment_admitted last worker active rt⟩


end RTProgramCompiler

open RTProgramCompiler in
/-- Structural compilation and relocation certificate for every scan point. -/
def checkRTProgram (fab : BroadcastPlan r) (env : RigEnv r) (k : RTProgram r d) :
    Except String (BoardId r → ProgramCFG.ImageFamily d) :=
  checkLayout fab env k

open RTProgramCompiler in
def compileRTProgram (fab : BroadcastPlan r) (env : RigEnv r) (k : RTProgram r d) (j : d.Index) := do
  let boards ← checkRTProgram fab env k
  return fun i => ((boards i).sym,(boards i).image j)

open RTProgramCompiler in
theorem compileRTProgram_succeeds {r : Rig} {d : ParamDomain} {k : RTProgram r d}
    {fab : BroadcastPlan r} {env : RigEnv r} {boards : BoardId r → ProgramCFG.ImageFamily d}
    (ok : checkRTProgram fab env k = .ok boards) (j : d.Index) :
    compileRTProgram fab env k j = .ok (fun i => ((boards i).sym,(boards i).image j)) ∧
    ∀ i, linkProgram (ProgramCFG.blocksAt (boards i).blocks j) =
      some ((boards i).sym,(boards i).image j) := by
  exact ⟨by simp [compileRTProgram,ok]; rfl,fun i => (boards i).linked j⟩

end RTMQ.Lowering

namespace RTMQ.Lowering.RTProgramCompiler
open RTMQ.Spec RTMQ.IR ProgramCFG IslandChecker IslandScheduler Barrier

/-- Collect one dependent result per finite index, failing on the first missing result. -/
def gather : (n : Nat) → {F : Fin n → Type u} →
    ((i : Fin n) → Option (F i)) → Option ((i : Fin n) → F i)
  | 0,_,_ => some (fun i => Fin.elim0 i)
  | n+1,_,f => do
    let head ← f 0
    let tail ← gather n (fun i => f i.succ)
    return Fin.cases head tail

structure ShotCode (r : Rig) (d : ParamDomain) where
  fab : BroadcastPlan r
  boards : BoardId r → ImageFamily d
  j : d.Index
  env : RigEnv r
  spillBase : BoardId r → Nat

abbrev ShotCode.images (c : ShotCode r d) := fun i => (c.boards i).image c.j
abbrev Ids (r : Rig) := BoardId r → Nat

/-- Stack balance is local to each completed segment (including call/return). -/
structure Leg (c : ShotCode r d) (s : BoardStates r) where
  exit : BoardStates r
  steps : MachinePath c.fab c.images s exit
  stack : ∀ i, (exit i).stk = (s i).stk

theorem Leg.run (a : Leg c s) : MachineRTProgramRun c.fab c.images s a.exit := ⟨a.steps⟩

def Leg.append (a : Leg c s) (b : Leg c a.exit) : Leg c s :=
  ⟨b.exit,.trans a.steps b.steps,fun i => (b.stack i).trans (a.stack i)⟩

private def stationary (c : ShotCode r d) (s : BoardStates r) : Leg c s :=
  ⟨s,.localRun (fun _ => 0) (fun _ => rfl),fun _ => rfl⟩

private def locals (c : ShotCode r d) (s : BoardStates r)
    (f : (i : BoardId r) → Option (Execution (c.images i) (s i))) : Option (Leg c s) := do
  let paths ← gather r.boards.size f
  if h : ∀ i, (paths i).exit.stk = (s i).stk then
    return ⟨_,.localRun _ (fun i => (paths i).run),h⟩
  else none

private def linear (c : ShotCode r d) (ids : Ids r) (s : BoardStates r) :=
  locals c s fun i => blockExec (c.boards i) c.j (ids i) (.fallthrough (ids i+1)) (s i)

private def keep [Peripherals E] (im : Array Word) (s : NodeState E) : Execution im s := ⟨s,0,rfl⟩

private def barrierSize (c : ShotCode r d) (i : BoardId r) := if i = c.fab.master then 2 else 3

def flagWord (b : Bool) : Word := if b then -1 else 0

private def observed (s : BoardStates r) (i : BoardId r) := observeIsland _ (s i).ext.board

private def fromMaster {k : BoardKind} (h : k = .master) (s : NodeState MasterExt) : State k := by
  subst k; exact s

private theorem as_from {k : BoardKind} (h : k = .master) (s : NodeState MasterExt) :
    asMaster h (fromMaster h s) = s := by subst k; rfl

private def gpioInput (s : NodeState MasterExt) (t release : Nat) (aux : BitVec 2) :
    Option {u // triggerGpioWakeup s t aux release = some u ∧ u.resumeMisaligned = false ∧ u.holdAt = none} := do
  if g : aux = 0 then
    if h : s.holdAt.isSome ∧ s.resumeMisaligned = false ∧ s.ext.deadline = none ∧
        s.wallClock ≤ t ∧ s.holdAt.getD 0 ≤ t ∧ s.rsm.getLsbD 7 ∧ gpioEvents s.ext.board t ≠ 0 then
      have held := (Option.some_get h.1).symm
      have arm : s.holdAt.get h.1 ≤ t := by
        have le := h.2.2.2.2.1
        rwa [held] at le
      have ex := gpioWake_armed s t release _ held h.2.1 h.2.2.1 h.2.2.2.1 arm h.2.2.2.2.2.1 h.2.2.2.2.2.2
      let out := triggerGpioWakeup s t aux release
      have ok : out.isSome := by obtain ⟨_,wake,_⟩ := ex; simp only [out,g,wake,Option.isSome_some]
      return ⟨out.get ok,(Option.some_get ok).symm,by
        obtain ⟨u,wake,free,_,aligned,_⟩ := ex
        simpa only [out,g,wake,Option.get_some] using And.intro aligned free⟩
    else none
  else
    match hw : triggerGpioWakeup s t aux release with
    | none => none
    | some u =>
      if h : u.resumeMisaligned = false ∧ u.holdAt = none then return ⟨u,hw,h⟩ else none

private def frameInput (tag : Fin 8192) (dst : Word) (route : BarrierRoute) (t : Nat) (f : Frame)
    (s : NodeState (CohExt B)) (arm : Nat) (armed : arm ≤ t+route.transit) :
    Option {u // deliverFrame tag dst route (t,f) s = some u ∧ u.resumeMisaligned = false} := do
  if h : route.link = .rtlink ∧ f[3] = dst ∧ f[2] = 0x100000 + BitVec.ofNat 32 tag.val ∧
      s.holdAt = some arm ∧ s.resumeMisaligned = false ∧ s.ext.deadline = none ∧
      s.wallClock ≤ t+route.transit ∧ s.rsm.getLsbD 1 ∧
      s.ext.scp.getD 1 0 = 0x80000000 ||| BitVec.ofNat 32 tag.val then
    let u := {s with
      ext.scratch := (s.ext.scratch.set! (2*tag.val) f[1]).set! (2*tag.val+1) f[0],
      holdAt := none, pendingResume := false, wallClock := t+route.transit+route.release,
      fetchAt := t+route.transit+route.release}
    return ⟨u,by
      obtain ⟨link,dest,tagged,held,aligned,idle,clock,enabled,monitor⟩ := h
      have bits : f[2].extractLsb' 0 20 = BitVec.ofNat 20 tag.val := by
        rw [tagged]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]
      refine ⟨?_,aligned⟩
      simp only [deliverFrame]
      rw [bits]
      simpa [link,dest,tagged,u] using receiveData_armed s tag f[1] f[0] _ route.release arm
        held aligned idle clock armed enabled monitor⟩
  else none

private def checkPulse (pin : Fin 32) (t : Nat) (log : List ObsEvent) :
    Option (PLift (EmittedPulse pin t log)) := do
  match he : log with
  | lo :: hi :: rest =>
    if h : hi.cycle = t ∧ lo.cycle = t+1 ∧ hi.addr = ttlAddr ∧ lo.addr = ttlAddr ∧
        hi.mask.getLsbD pin ∧ lo.mask.getLsbD pin ∧ hi.value.getLsbD pin ∧ lo.value.getLsbD pin = false then
      return ⟨hi,lo,rest,he,h⟩
    else none
  | _ => none

private def delivery (c : ShotCode r d) (phase : BarrierPhase) (msg : Broadcast)
    (s held : BoardStates r) (i : BoardId r) :
    Option {u // FabricDelivery c.fab held i u} := do
  let fab := c.fab
  if h : i = fab.master then return ⟨held i,.sender h⟩
  else
    let route := fab.route i h
    let frameLen := if (receivers fab).any (fun p => p.2.link == .rtlink) then (sendRt fab.destination fab.tag msg).length else 0
    let send := if route.link == .rtlink then frameLen-1 else frameLen
    let park := (arm fab.tag.val route.link).length
    let masterStart := (s fab.master).wallClock
    let rx := (s i).wallClock
    let base := rx-route.receiverLag
    if valid : ValidBarrierRoute route phase msg park send then
      if envelope : base + route.senderLead ≤ masterStart then
        have armed := armedByArrival valid (show rx ≤ base+route.receiverLag by dsimp [base]; omega) envelope
        let t := masterStart+send
        if rt : route.link = .rtlink then
          match hs : (held fab.master).ext.sent with
          | [] => none
          | (stamp,f) :: tail =>
            guard (tail == (s fab.master).ext.sent)
            if time : stamp = t then
              let u ← frameInput fab.tag fab.destination route t f (held i) _ armed
              guard (msg != .decision || readTcs (s fab.master).toCoreState condReg == some f[0])
              return ⟨u.val,.frame h (t,f) (by change (t,f) ∈ (held fab.master).ext.sent; simp [hs,time]) u.property.1⟩
            else none
        else
          match gpio : r.boards[i].kind with
          | .master =>
            let pulse ← checkPulse fab.pulsePin t (asMaster fab.masterKind (held fab.master)).ext.board.trace
            let sender := (asMaster fab.masterKind (s fab.master)).ext.board
            guard (!sender.ttl.getLsbD fab.pulsePin && !(sender.dio.getD 0 0).getLsbD fab.pulsePin)
            let st := asMaster gpio (held i)
            guard (st.holdAt == some (rx+park+holdArmCycles))
            let u ← gpioInput st (t+route.transit) route.release 0
            have ttl : route.link = .ttlTrigger := by cases he : route.link <;> simp_all
            return ⟨fromMaster gpio u.val,.pulse h gpio ttl pulse.down (by rw [as_from]; exact u.property.1)⟩
          | _ => none
      else none
    else none

structure BarrierRun (c : ShotCode r d) (msg : Broadcast) (s : BoardStates r) extends Leg c s where
  awake : ∀ i, (exit i).resumeMisaligned = false ∧ (exit i).holdAt = none
  decision : msg = .decision → ∀ i, readTcs (exit i).toCoreState condReg =
    readTcs (s c.fab.master).toCoreState condReg

private def barrierExec (c : ShotCode r d) (ids : Ids r) (phase : BarrierPhase) (msg : Broadcast)
    (s : BoardStates r) : Option (BarrierRun c msg s) := do
  let sent ← locals c s fun i =>
    blockExec (c.boards i) c.j (ids i) (if i = c.fab.master then .fallthrough (ids i+1)
      else .barrierHold (ids i+1)) (s i)
  let received ← gather r.boards.size (delivery c phase msg s sent.exit)
  let u : BoardStates r := fun i => (received i).val
  if balanced : ∀ i, (u i).stk = (sent.exit i).stk then
    let wake : Leg c sent.exit := ⟨u,.broadcast fun i => (received i).property,balanced⟩
    let post ← linear c (fun i => ids i+1) u
    let delayRun ← locals c post.exit fun i =>
      if i = c.fab.master then some (keep _ _) else
        blockExec (c.boards i) c.j (ids i+2) (.fallthrough (ids i+3)) (post.exit i)
    let path := sent.append (wake.append (post.append delayRun))
    if ok : (∀ i, (path.exit i).resumeMisaligned = false ∧ (path.exit i).holdAt = none) ∧
        (msg = .decision → ∀ i, readTcs (path.exit i).toCoreState condReg =
          readTcs (s c.fab.master).toCoreState condReg) then
      return ⟨path,ok.1,ok.2⟩
    else none
  else none

end RTMQ.Lowering.RTProgramCompiler

namespace RTMQ.Lowering.RTProgramCompiler
open RTMQ.Spec RTMQ.IR ProgramCFG IslandChecker IslandScheduler

/-- A finite source and linked-machine call path. The ABI result is read before
    the kernel converts it to a predicate. -/
structure CallEvidence (c : ShotCode r d) (i : BoardId r) (fn : Nat) (s : State r.boards[i].kind)
    (P : Type) where
  semantics : PeripheralSemantics r.boards[i].kind P
  observe : CohExt r.boards[i].kind.State → P
  fuel : Nat
  path : ReferenceRun (c.env i).functions semantics observe fn fuel (c.env i).callerWidth s (c.images i)

abbrev ScpInput (c : ShotCode r d) (P : Type) := BitVec 20 → RTProgramState r P →
  State r.boards[c.fab.master].kind → Option (Nat × Word × Word × Nat)
private def noScpInput (c : ShotCode r d) : ScpInput c P := fun _ _ _ => none

structure ShotInputs (c : ShotCode r d) (P : Type) where
  trigger : TriggerConfig → RTProgramState r P → NodeState MasterExt → Option (Nat × BitVec 2 × Nat)
  call : (i : BoardId r) → (fn : Nat) → (s : State r.boards[i].kind) → Option (CallEvidence c i fn s P)

  scpData : ScpInput c P := noScpInput c

private def externalExec (c : ShotCode r d) (ids : Ids r) (s : BoardStates r)
    (wake : (u : BoardStates r) → Option (Leg c u)) : Option (Leg c s) := do
  let m := c.fab.master
  let parked ← locals c s fun i => if i = m then
    blockExec (c.boards i) c.j (ids i) (.barrierHold (ids i+1)) (s i) else some (keep _ _)
  let event ← wake parked.exit
  let post ← locals c event.exit fun i => if i = m then
      blockExec (c.boards i) c.j (ids i+1) (.fallthrough (ids i+2)) (event.exit i) else some (keep _ _)
  let sync ← barrierExec c (fun i => ids i + if i = m then 2 else 0) .steady .wake post.exit
  return parked.append (event.append (post.append sync.toLeg))

private def triggerExec (c : ShotCode r d) (inputs : ShotInputs c P) (ids : Ids r)
    (cfg : TriggerConfig) (ref : RTProgramState r P) (s : BoardStates r) : Option (Leg c s) := externalExec c ids s fun parked => do
  let m := c.fab.master
  let st := asMaster c.fab.masterKind (parked m)
  let (t,aux,release) ← inputs.trigger cfg ref st
  guard (cfg.deadline.all (·.release == release))
  guard (st.rsm == cfg.source.mask.zeroExtend 32 && st.holdAt.isSome)
  let u ← gpioInput st t release aux
  let after : BoardStates r := fun i => if h : i = m then h ▸ fromMaster c.fab.masterKind u.val else parked i
  if stack : ∀ i, (after i).stk = (parked i).stk then
    return ⟨after,.external t aux release
      (by simpa only [after,m,dite_eq_left rfl,as_from] using u.property.1)
      (by intro i h; simp [after,m,h]),stack⟩
  else none

private def scpExec (c : ShotCode r d) (inputs : ShotInputs c P) (ids : Ids r)
    (tag : BitVec 20) (ref : RTProgramState r P) (s : BoardStates r) := externalExec c ids s fun parked => do
  let m := c.fab.master
  let st := parked m
  let (t,hi,lo,release) ← inputs.scpData tag ref st
  let arm ← st.holdAt
  if h : st.holdAt = some arm ∧ tag.toNat < 8192 ∧ st.resumeMisaligned = false ∧ st.ext.deadline = none ∧
      st.wallClock ≤ t ∧ arm ≤ t ∧ st.rsm.getLsbD 1 ∧ st.ext.scp.getD 1 0 = 0x80000000 ||| BitVec.ofNat 32 tag.toNat then
    let u := {st with
      ext.scratch := (st.ext.scratch.set! (2*tag.toNat) hi).set! (2*tag.toNat+1) lo,
      holdAt := none, pendingResume := false, wallClock := t+release, fetchAt := t+release}
    let after : BoardStates r := fun i => if eq : m = i then eq ▸ u else parked i
    return ⟨after,.scpExternal t tag hi lo release (by
      obtain ⟨hHold,bound,aligned,idle,clock,armed,enabled,monitor⟩ := h
      simpa [after,m,u] using receiveData_armed st ⟨tag.toNat,bound⟩ hi lo t release arm hHold aligned idle clock armed enabled monitor)
      (by intro i ne; simp [after,m,Ne.symm ne]),by
        intro i; by_cases eq : m = i
        · subst i; simp [after,u,st]
        · simp [after,eq]⟩
  else none

private def masterExec (c : ShotCode r d) (inputs : ShotInputs c P) (ids : Ids r)
    (fn : Nat) (args : List Word) (v : Word) (s : BoardStates r) : Option (Leg c s) := do
  let call ← locals c s fun i => do
    if i ≠ c.fab.master then return keep _ _
    let f := c.boards i
    let b ← f.blocks[ids i]?
    let .call _ ret := b.term | none
    guard (ret == ids i+1 && f.sym.entryPc[ids i]? == some (s i).pc && b.body.words c.j == literalArgWords args)
    let setup ← fromFetch (c.images i) (s i) b.body.size
    let evidence ← inputs.call i fn setup.exit
    let cert := evidence.path
    guard (returnValues cert.inputCount setup.exit == args && (returnValues cert.outputCount cert.exit).head? == some v)
    let callRun := cert.execution_and_refinement
    let post ← blockExec f c.j ret (.fallthrough (ret+1)) cert.exit
    return setup.thenRun ((Execution.mk _ _ callRun.2.1).thenRun post)
  let sync ← barrierExec c (fun i => ids i + if i = c.fab.master then 2 else 0) .steady .wake call.exit
  return call.append sync.toLeg

/-- Whole-program validation uses the same zero-based library as
boardBlocks. The final client offset is checked at the linked CALL. -/
structure IslandPlan (c : ShotCode r d) (m : RigidIsland r d) (i : BoardId r) where
  lib : CachedLibrary (c.env i)
  code : Scheduled r.boards[i].kind (c.env i).entryStk .loopFixed3Word d.span
  generated : (scheduleWith .loopFixed3Word m i (fun _ => some lib.val)).toOption = some code

/-- The tree includes both branch arms, but exactly one copy of each
retry body. An exhausted loop emits no blocks even if its body is invalid. -/
inductive ClientLayout (c : ShotCode r d) : RTProgram r d → Type where
  | island (plans : (i : BoardId r) → IslandPlan c m i) : ClientLayout c (.island m)
  | scp : ClientLayout c (.waitScpData tag)
  | trigger : ClientLayout c (.waitExtTrigger cfg)
  | call : ClientLayout c (.masterCall fn args)
  | barrier : ClientLayout c (.resyncBarrier phase msg)
  | seq (a : ClientLayout c x) (b : ClientLayout c y) : ClientLayout c (.seq x y)
  | branch (yes : ClientLayout c x) (no : ClientLayout c y) : ClientLayout c (.constBranch x y)
  | zero : ClientLayout c (.repeatUntil 0 x)
  | loop (body : ClientLayout c x) : ClientLayout c (.repeatUntil (n+1) x)

private def ClientLayout.checkLoop {c : ShotCode r d} (n : Nat) :
    {k : RTProgram r d} → ClientLayout c k → Option Unit
  | .island m, .island plans => do
    for i in List.finRange r.boards.size do
      let _ ← (checkBackedge m i (plans i).code (if n > 0 then some retryGap else none)).toOption
  | _, _ => some ()

def ClientLayout.build (c : ShotCode r d) (libs : (i : BoardId r) → CachedLibrary (c.env i)) :
    (k : RTProgram r d) → Option (ClientLayout c k)
  | .island m => do
    let plans ← gather r.boards.size (F := IslandPlan c m) fun i => do
      let some code := (scheduleWith .loopFixed3Word m i (fun _ => some (libs i).val)).toOption.attach
        | none
      return ⟨libs i,code.val,code.property⟩
    return .island plans
  | .waitScpData _ => some .scp
  | .waitExtTrigger _ => some .trigger
  | .masterCall .. => some .call
  | .resyncBarrier .. => some .barrier
  | .seq x y => do return .seq (← build c libs x) (← build c libs y)
  | .constBranch x y => do return .branch (← build c libs x) (← build c libs y)
  | .repeatUntil 0 _ => some .zero
  | .repeatUntil (n+1) x => do
    guard (n+1 < 2^32)
    let body ← build c libs x
    body.checkLoop n
    return .loop body

theorem IslandPlan.unique {c : ShotCode r d} (a b : IslandPlan c m i) : a = b := by
  obtain ⟨⟨l,hl⟩,x,hx⟩ := a
  obtain ⟨⟨r,hr⟩,y,hy⟩ := b
  cases Option.some.inj (hl.symm.trans hr)
  cases Option.some.inj (hx.symm.trans hy)
  rfl

/-- Count block IDs, including zero-word fallthroughs and both bypasses.
No instruction is re-lowered to recover a subtree size. -/
def ClientLayout.size {c : ShotCode r d} {k : RTProgram r d} (depth : Nat) (i : BoardId r) :
    ClientLayout c k → Nat
  | .island plans => ((plans i).code.segments.map fun seg =>
      seg.pieces.length + (if seg.target.isSome then 1 else 0)).sum
  | .scp | .trigger | .call => (if i = c.fab.master then 2 else 0) + barrierSize c i
  | .barrier => barrierSize c i
  | .seq a b => a.size depth i + b.size depth i
  | .branch yes no => barrierSize c i + 1 + no.size depth i + 1 + yes.size depth i
  | .zero => 0
  | .loop body => (if depth > 0 then 2 else 0) + 1 + body.size (depth+1) i + barrierSize c i + 1

private def islandBoard (c : ShotCode r d) (m : RigidIsland r d) (i : BoardId r) (start : Nat)
    (s : State r.boards[i].kind) (p : IslandPlan c m i) : Option (CallExecution (c.images i) s) := do
  let env := c.env i
  let f := c.boards i
  let image := c.images i
  let table := f.blocks.toArray
  let mut path := keep image s
  let mut calls : List (IssuedCall image s) := []
  let mut id := start
  for seg in p.code.segments do
    for piece in seg.pieces do
      let part ← match hb : table[id]? with
        | none => none
        | some b => do
          guard (b.term == .fallthrough (id+1) && f.sym.entryPc[id]? == some path.exit.pc)
          match piece with
          | .timer x y bounds => timerExit f c.j image rfl path.exit id b (by
              simpa only [table,List.getElem?_toArray] using hb) x y bounds
          | .linear n => do
            guard (b.body.words c.j == linearWait n)
            fromFetch image path.exit (linearWait n).length
          | .words ws => do
            guard (b.body.words c.j == ws)
            fromFetch image path.exit ws.length
          | .compact .. => none
      path := path.thenRun part
      id := id+1
    if let some target := seg.target then
      let b ← table[id]?
      let .call callee ret := b.term | none
      guard (ret == id+1 && b.body.size == 0 && f.sym.entryPc[id]? == some path.exit.pc &&
        path.exit.wallClock == s.wallClock+target.due.eval c.j)
      let code ← p.code.library.functions[target.fn]?
      let expected := target.effect path.exit.wallClock (observeIsland _ path.exit.ext.board)
      let addr ← f.sym.entryPc[callee]?
      let cert ← checkFunctionCall image addr code path.exit env.callerWidth
        (fun e _ => decide (observeIsland _ e.board = expected.snapshot))
      calls := IssuedCall.ofCert target.desired target.fn path.run expected.snapshot cert :: calls
      path := path.thenRun ⟨cert.exit,_,cert.fetch⟩
      id := id+1
  guard (path.exit.wallClock == s.wallClock+m.duration.eval (d.param c.j))
  calls := calls.reverse
  guard (callRoster m i c.j s.wallClock env.callerWidth == some (calls.map IssuedCall.key))
  let _ ← checkPdm m i c.j s image path.fetches
  return ⟨path,calls⟩

/-- Each entry is the shared predicate sampled at an executed repeat footer.
    Nesting preserves the decisions of each individual invocation. -/
inductive ControlTrace
  | leaf
  | seq (a b : ControlTrace)
  | branch (taken : Bool) (arm : ControlTrace)
  | loop (attempts : List (ControlTrace × Bool))
  deriving Inhabited

inductive Attempts : Nat → List (ControlTrace × Bool) → Prop where
  | zero : Attempts 0 []
  | hit : Attempts (n+1) [(body,true)]
  | miss (tail : Attempts n rest) : Attempts (n+1) ((body,false)::rest)

theorem Attempts.exactCount (h : Attempts cap xs) :
    xs.length = firstQualifying (fun i => (xs[i]?.map Prod.snd).getD false) cap := by
  induction h with
  | zero => rfl
  | hit => rfl
  | miss tail ih =>
    simp only [firstQualifying,List.getElem?_cons_zero,Option.map_some,Option.getD_some,
      Bool.false_eq_true,ite_false,List.length_cons,Nat.add_comm 1]
    exact congrArg Nat.succ ih

/- Structural source execution. A repeat records only bodies actually run. -/
mutual
inductive RTProgramExec {d : ParamDomain} (io : RTProgramInputs r P) (j : d.Index) :
    RTProgram r d → RTProgramState r P → RTProgramState r P → ControlTrace → Prop where
  | island (h : (RTProgram.island m).referenceNode io j a = some b) : RTProgramExec io j (.island m) a b .leaf
  | scpData (h : io.scpData tag a = some b) : RTProgramExec io j (.waitScpData tag) a b .leaf
  | trigger (h : io.trigger cfg a = some b) : RTProgramExec io j (.waitExtTrigger cfg) a b .leaf
  | call (h : io.call fn args a = some (v,b)) : RTProgramExec io j (.masterCall fn args) a {b with cond := v} .leaf
  | barrier (h : io.barrier ph msg a = some b) : RTProgramExec io j (.resyncBarrier ph msg) a b .leaf
  | seq (left : RTProgramExec io j x a b l) (right : RTProgramExec io j y b e t) :
      RTProgramExec io j (.seq x y) a e (.seq l t)
  | branch (arm : RTProgramExec io j (if a.cond != 0 then x else y) a b t) :
      RTProgramExec io j (.constBranch x y) a b (.branch (a.cond != 0) t)
  | loop (steps : AttemptExec io j body cap a b ts) : RTProgramExec io j (.repeatUntil cap body) a b (.loop ts)
inductive AttemptExec {d : ParamDomain} (io : RTProgramInputs r P) (j : d.Index) :
    RTProgram r d → Nat → RTProgramState r P → RTProgramState r P → List (ControlTrace × Bool) → Prop where
  | zero : AttemptExec io j body 0 a a []
  | hit (step : RTProgramExec io j body {a with attempts := a.attempts+1} b t) (done : b.cond ≠ 0) :
      AttemptExec io j body (n+1) a b [(t,true)]
  | miss (step : RTProgramExec io j body {a with attempts := a.attempts+1} b t) (retry : b.cond = 0)
      (tail : AttemptExec io j body n b e ts) : AttemptExec io j body (n+1) a e ((t,false)::ts)
end

theorem RTProgramExec.reference (h : RTProgramExec io j k a b t) : k.referenceNode io j a = some b := by
  induction h using RTProgramExec.rec
      (motive_2 := fun k n a b _ _ => runAttempts (k.referenceNode io j) n a = some b) with
  | island h | scpData h | trigger h | barrier h => exact h
  | call h => simp [RTProgram.referenceNode,h]
  | seq _ _ l r => simp [RTProgram.referenceNode,l,r]
  | branch _ ih => unfold RTProgram.referenceNode; split <;> rename_i test <;> simpa only [test,Bool.false_eq_true,ite_true,ite_false] using ih
  | loop _ ih => exact ih
  | zero => rfl
  | hit _ done ih => simp [runAttempts,ih]; exact fun h => (done h).elim
  | miss _ retry _ ih tail => simp [runAttempts,ih,retry,tail]

theorem AttemptExec.count (h : AttemptExec io j k cap a b ts) : Attempts cap ts := by
  induction cap generalizing a b ts with
  | zero => cases h; exact .zero
  | succ n ih =>
    cases h with
    | hit => exact .hit
    | miss _ _ tail => exact .miss (ih tail)

theorem RTProgramExec.firstQualifying (path : RTProgramExec io j (.repeatUntil cap body) a b (.loop ts)) :
    ts.length = firstQualifying (fun i => (ts[i]?.map Prod.snd).getD false) cap := by
  cases path with
  | loop steps => exact steps.count.exactCount

structure NodeRun (c : ShotCode r d) (io : RTProgramInputs r P) (k : RTProgram r d)
    (a : RTProgramState r P) (s : BoardStates r) extends Leg c s where
  refExit : RTProgramState r P
  trace : ControlTrace
  source : RTProgramExec io c.j k a refExit trace
  agrees : ∀ i, observed exit i = refExit.observation i

private def finishNode (c : ShotCode r d) (io : RTProgramInputs r P) (k : RTProgram r d) (a b : RTProgramState r P)
    (t : ControlTrace) (source : RTProgramExec io c.j k a b t) (leg : Leg c s) : Option (NodeRun c io k a s) :=
  if h : ∀ i, observed leg.exit i = b.observation i then some ⟨leg,b,t,source,h⟩ else none

end RTMQ.Lowering.RTProgramCompiler

namespace RTMQ.Lowering.RTProgramCompiler
open RTMQ.Spec RTMQ.IR ProgramCFG IslandChecker

private def footerExec (c : ShotCode r d) (head footer : Ids r) (n : Nat) (qualifies : Bool)
    (s : BoardStates r) : Option (Leg c s) := locals c s fun i => do
  let f := c.boards i
  let taken := !qualifies && n != 0
  let b ← f.blocks[footer i]?
  guard (f.sym.entryPc[footer i]? == some (s i).pc && b.body.words c.j == footerWords)
  guard (readTcs (s i).toCoreState retryReg == some (BitVec.ofNat 32 (n+1)) &&
    readTcs (s i).toCoreState condReg == some (flagWord qualifies))
  let body ← fromFetch (c.images i) (s i) footerWords.length
  let u := body.exit
  guard (readTcs u.toCoreState retryReg == some (BitVec.ofNat 32 n))
  if b.term != .branchRel latchReg (head i) (footer i+1) then
    let dest ← f.sym.entryPc[head i]?
    guard (dest < u.pc)
    let branch ← wideExec f c.j (footer i) (head i) (footer i+1) false taken u
    guard (!taken || (s i).wallClock+retryGap ≤ branch.exit.wallClock)
    return body.thenRun branch
  match rel : relative f.sym u.pc (head i) with
  | none => none
  | some off =>
    let dest ← f.sym.entryPc[head i]?
    if h : off.toInt < 0 ∧ Quiet u ∧ readTcs u.toCoreState latchReg = some (flagWord taken) ∧
        (c.images i)[u.pc]? = some (encode (conditionalWord latchReg off)) ∧
        f.sym.entryPc[head i]? = some dest then
      have step : stepInstr u (conditionalWord latchReg off) = some (afterBranch u dest taken) := by
        obtain ⟨pc,entry,room,_,addr⟩ := relative_sound rel
        have eq := Option.some.inj (entry.symm.trans h.2.2.2.2)
        rw [eq] at addr room
        exact conditional_step u _ off _ taken dest h.2.1.toIssueReady h.2.1.idle h.2.2.1
          (by cases taken <;> decide) addr room
      have fetch : runImage (c.images i) 1 u = some (afterBranch u dest taken) := by
        rw [runImage_eq_iter]
        simp [Iter,fetchStep,h.2.1.bound,h.2.2.2.1,guard,decode_encode,step]
      let branch := Execution.mk _ 1 fetch
      guard (f.sym.entryPc[if taken then head i else footer i+1]? == some branch.exit.pc)
      guard (!taken || (s i).wallClock+retryGap ≤ branch.exit.wallClock)
      return body.thenRun branch
    else none

structure LoopRun (c : ShotCode r d) (io : RTProgramInputs r P) (body : RTProgram r d) (n : Nat)
    (a : RTProgramState r P) (s : BoardStates r) extends Leg c s where
  refExit : RTProgramState r P
  attempts : List (ControlTrace × Bool)
  path : AttemptExec io c.j body n a refExit attempts

private def checkAttempts (c : ShotCode r d) (io : RTProgramInputs r P) (body : RTProgram r d)
    (visit : (a : RTProgramState r P) → (s : BoardStates r) → Option (NodeRun c io body a s))
    (head sync : Ids r) :
    (n : Nat) → (a : RTProgramState r P) → (s : BoardStates r) → Option (LoopRun c io body n a s)
  | 0,a,s => some ⟨stationary c s,a,[],.zero⟩
  | n+1,a,s => do
    let pass ← visit {a with attempts := a.attempts+1} s
    let b := pass.refExit
    let wake ← barrierExec c sync .steady .decision pass.exit
    let edge ← footerExec c head (fun i => sync i+barrierSize c i) n (b.cond != 0) wake.exit
    let leg := pass.toLeg.append (wake.append edge)
    if h : b.cond = 0 then
      let rest ← checkAttempts c io body visit head sync n b leg.exit
      return ⟨leg.append rest.toLeg,rest.refExit,(pass.trace,false)::rest.attempts,.miss pass.source h rest.path⟩
    else return ⟨leg,b,[(pass.trace,true)],.hit pass.source h⟩

/-- Client boundaries are block IDs even when consecutive fallthrough
    blocks have the same instruction address. -/
structure LocatedRun (c : ShotCode r d) (io : RTProgramInputs r P) (k : RTProgram r d)
    (depth : Nat) (ids : Ids r) (a : RTProgramState r P) (s : BoardStates r) extends NodeRun c io k a s where
  blockCount : Ids r
  layout : ∃ tree : ClientLayout c k, ∀ i, blockCount i = tree.size depth i
  entryPc : ∀ i, (c.boards i).sym.entryPc[ids i]? = some (s i).pc
  exitPc : ∀ i, (c.boards i).sym.entryPc[ids i+blockCount i]? = some (exit i).pc

/-- Every block in the half-open client interval has a relocated slice
in the final image, even for the unselected arm. PC bounds alone cannot
identify an empty block, so the interval is measured in block IDs. -/
theorem LocatedRun.placed {c : ShotCode r d} (run : LocatedRun c io k depth ids a s)
    (i : BoardId r) (off : Nat) (lt : off < run.blockCount i) :
    ∃ b, (c.boards i).blocks[ids i + off]? = some b ∧
      Nonempty (BlockPlacement (c.images i) (c.boards i).sym (b.atIndex c.j) (ids i + off)) := by
  let f := c.boards i
  have linked := f.linked c.j
  have sym : f.sym = buildSymTab (blocksAt f.blocks c.j) := by
    unfold linkProgram at linked
    obtain ⟨_,_,linked⟩ := Option.bind_eq_some_iff.mp linked
    obtain ⟨_,_,linked⟩ := Option.bind_eq_some_iff.mp linked
    exact (congrArg Prod.fst (Option.some.inj linked)).symm
  have len (xs : List LinkBlock) (pc : Nat) : (RTMQ.Lowering.layout pc xs).1.length = xs.length := by
    induction xs generalizing pc with
    | nil => rfl
    | cons x xs ih => simp [RTMQ.Lowering.layout,ih]
  have exit := run.exitPc i
  change f.sym.entryPc[_]? = _ at exit
  obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp exit
  rw [sym] at bound
  simp [buildSymTab,len,blocksAt] at bound
  have idx : ids i + off < f.blocks.length := by omega
  refine ⟨f.blocks[ids i + off],List.getElem?_eq_getElem idx,linkProgram_slice linked ?_⟩
  simp [blocksAt,List.getElem?_eq_getElem idx]

/-- The join PC is already witnessed by both children. No fresh
placement or PC comparisons are needed to assemble a sequence. -/
def LocatedRun.seq {c : ShotCode r d}
    (left : LocatedRun c io x depth ids a s)
    (right : LocatedRun c io y depth (fun i => ids i + left.blockCount i) left.refExit left.exit) :
    LocatedRun c io (.seq x y) depth ids a s :=
  ⟨⟨left.toLeg.append right.toLeg,right.refExit,_,.seq left.source right.source,right.agrees⟩,
    fun i => left.blockCount i + right.blockCount i,by
      obtain ⟨l,hl⟩ := left.layout
      obtain ⟨r,hr⟩ := right.layout
      exact ⟨.seq l r,fun i => by rw [hl,hr]; rfl⟩,
    left.entryPc,fun i => by simpa only [Nat.add_assoc,Leg.append] using right.exitPc i⟩

private def locate (c : ShotCode r d) (io : RTProgramInputs r P) (k : RTProgram r d)
    (depth : Nat) (ids : Ids r) (a : RTProgramState r P) (s : BoardStates r)
    (tree : ClientLayout c k)
    (action : Option (NodeRun c io k a s)) : Option (LocatedRun c io k depth ids a s) := do
  let run ← action
  let n := fun i => tree.size depth i
  if h : (∀ i, (c.boards i).sym.entryPc[ids i]? = some (s i).pc) ∧
      (∀ i, (c.boards i).sym.entryPc[ids i+n i]? = some (run.exit i).pc) then
    return ⟨run,n,⟨tree,fun _ => rfl⟩,h.1,h.2⟩
  else none

/-- Translation validation at client block IDs. Only the selected arm and
    the executed iterations need witnesses. All calls use the final images. -/
private def certifyLayout (c : ShotCode r d) (io : RTProgramInputs r P) (inputs : ShotInputs c P) :
    (k : RTProgram r d) → ClientLayout c k → (depth : Nat) → (ids : Ids r) → (a : RTProgramState r P) → (s : BoardStates r) →
      Option (LocatedRun c io k depth ids a s)
  | .island m,.island plans,depth,ids,a,s => locate c io _ depth ids a s (.island plans) do
    guard (∀ i, io.islandStart a.externalState i = (s i).wallClock)
    let paths ← gather r.boards.size fun i => islandBoard c m i (ids i) (s i) (plans i)
    guard (alignedCalls m (d.param c.j) (fun i => (paths i).calls))
    let leg ← locals c s fun i => some (paths i).toExecution
    match h : (RTProgram.island m).referenceNode io c.j a with
    | some b => finishNode c io _ a b .leaf (.island h) leg
    | none => none
  | .waitScpData tag,.scp,depth,ids,a,s => locate c io _ depth ids a s (.scp) do
    let leg ← scpExec c inputs ids tag a s
    match h : io.scpData tag a with
    | some b => finishNode c io _ a b .leaf (.scpData h) leg
    | none => none
  | .waitExtTrigger cfg,.trigger,depth,ids,a,s => locate c io _ depth ids a s (.trigger) do
    let leg ← triggerExec c inputs ids cfg a s
    match h : io.trigger cfg a with
    | some b => finishNode c io _ a b .leaf (.trigger h) leg
    | none => none
  | .masterCall fn args,.call,depth,ids,a,s => locate c io _ depth ids a s (.call) do
    match h : io.call fn args a with
    | some (v,b) =>
      let leg ← masterExec c inputs ids fn args v s
      guard (readTcs (leg.exit c.fab.master).toCoreState condReg == some (flagWord (v != 0)))
      finishNode c io _ a _ .leaf (.call h) leg
    | none => none
  | .resyncBarrier ph msg,.barrier,depth,ids,a,s => locate c io _ depth ids a s (.barrier) do
    let leg ← barrierExec c ids ph msg s
    match h : io.barrier ph msg a with
    | some b => finishNode c io _ a b .leaf (.barrier h) leg.toLeg
    | none => none
  | .seq x y,.seq l rgt,depth,ids,a,s => do
    let left ← certifyLayout c io inputs x l depth ids a s
    let right ← certifyLayout c io inputs y rgt depth (fun i => ids i+left.blockCount i) left.refExit left.exit
    return left.seq right
  | .constBranch x y,.branch yes no,depth,ids,a,s => locate c io _ depth ids a s (.branch yes no) do
    let sync ← barrierExec c ids .steady .decision s
    let size := fun i => no.size depth i
    let split := fun i => ids i+barrierSize c i
    let bypass := fun i => split i+1+size i
    let branch ← locals c sync.exit fun i => branchExec (c.boards i) c.j (split i) (bypass i+1) (split i+1)
      (a.cond != 0) (sync.exit i)
    let start := sync.append branch
    if h : a.cond != 0 then
      let arm ← certifyLayout c io inputs x yes depth (fun i => bypass i+1) a start.exit
      return ⟨start.append arm.toLeg,arm.refExit,_,.branch (by simpa only [h,ite_true] using arm.source),arm.agrees⟩
    else
      let arm ← certifyLayout c io inputs y no depth (fun i => split i+1) a start.exit
      let yesSize := fun i => yes.size depth i
      let jump ← locals c arm.exit fun i =>
        blockExec (c.boards i) c.j (bypass i) (.jumpAbs (bypass i+1+yesSize i)) (arm.exit i)
      finishNode c io _ a arm.refExit _ (.branch (by simpa only [h,Bool.false_eq_true,ite_false] using arm.source))
        (start.append (arm.toLeg.append jump))
  | .repeatUntil 0 _,.zero,depth,ids,a,s => locate c io _ depth ids a s (.zero) <|
    finishNode c io _ a a (.loop []) (.loop .zero) (stationary c s)
  | .repeatUntil (cap+1) body,.loop sub,depth,ids,a,s => locate c io _ depth ids a s (.loop sub) do
    let nested := if depth > 0 then 1 else 0
    let save ← if depth > 0 then linear c ids s else some (stationary c s)
    let init ← linear c (fun i => ids i+nested) save.exit
    let head := fun i => ids i+nested+1
    let size := fun i => sub.size (depth+1) i
    let sync := fun i => head i+size i
    let loop ← checkAttempts c io body
      (fun ref st => (certifyLayout c io inputs body sub (depth+1) head ref st).map LocatedRun.toNodeRun) head sync (cap+1) a init.exit
    let restore ← if depth > 0 then linear c (fun i => sync i+barrierSize c i+1) loop.exit
      else some (stationary c loop.exit)
    finishNode c io _ a loop.refExit _ (.loop loop.path) (save.append (init.append (loop.toLeg.append restore)))

def certifyNode (c : ShotCode r d) (io : RTProgramInputs r P) (inputs : ShotInputs c P)
    (k : RTProgram r d) (depth : Nat) (ids : Ids r) (a : RTProgramState r P) (s : BoardStates r) :
    Option (LocatedRun c io k depth ids a s) := do
  let libs ← gather r.boards.size (F := fun i => CachedLibrary (c.env i)) fun i =>
    let env := c.env i
    (compileRTFunc env.functions 0 env.entryStk env.callerWidth).attach
  let plan ← ClientLayout.build c libs k
  certifyLayout c io inputs k plan depth ids a s

def shotCode (fab : BroadcastPlan r) (env : RigEnv r) (boards : BoardId r → ImageFamily d)
    (k : RTProgram r d) (j : d.Index) : ShotCode r d :=
  ⟨fab,boards,j,fun i => {env i with callerWidth := (env i).callerWidth + (loopDepth k - 1)},
    fun i => (env i).callerWidth⟩

/-- The terminal barrier can contribute a physical TTL pulse to the Master
    observation. Check its two source-projected writes against the local trace. -/
private def terminal (c : ShotCode r d) (ids : Ids r) (s : BoardStates r) (pulse : Option (OutputPulse r)) :
    Option {leg : Leg c s // ∀ i, (leg.exit i).holdAt.isSome ∧ (leg.exit i).resumeMisaligned = false ∧
      observed leg.exit i = OutputPulse.project pulse (observed s) i} := do
  let sync ← barrierExec c ids .steady .wake s
  let halt ← locals c sync.exit fun i => do
    let f := c.boards i
    let id := ids i+barrierSize c i
    let b ← f.blocks[id]?
    guard (b.body.words c.j == [.clo rsmAddr 0 .next])
    let park ← blockExec f c.j id .haltHold (sync.exit i)
    guard (park.exit.rsm == 0 && park.exit.pc == (sync.exit i).pc+2)
    return park
  let leg := sync.append halt
  if h : ∀ i, (leg.exit i).holdAt.isSome ∧ (leg.exit i).resumeMisaligned = false ∧
      observed leg.exit i = OutputPulse.project pulse (observed s) i then return ⟨leg,h⟩ else none

end RTMQ.Lowering.RTProgramCompiler

namespace RTMQ.Lowering
open RTMQ.Spec RTMQ.IR ProgramCFG RTProgramCompiler

structure CertifiedShot (fab : BroadcastPlan r) (env : RigEnv r) (boards : BoardId r → ImageFamily d)
    (k : RTProgram r d) (j : d.Index) (io : RTProgramInputs r P) (a : RTProgramState r P) (entries : BoardStates r) where
  initial : a.cond = 0 ∧ ∀ i, (entries i).pc = 0 ∧ observed entries i = a.observation i
  inputs : ShotInputs (shotCode fab env boards k j) P
  prolog : Leg (shotCode fab env boards k j) entries
  started : linear (shotCode fab env boards k j) (fun _ => 0) entries = some prolog
  body : LocatedRun (shotCode fab env boards k j) io k 0 (fun _ => 1) a prolog.exit
  executed : certifyNode (shotCode fab env boards k j) io inputs k 0 (fun _ => 1) a prolog.exit = some body
  parked : {leg : Leg (shotCode fab env boards k j) body.exit //
    ∀ i, (leg.exit i).holdAt.isSome ∧ (leg.exit i).resumeMisaligned = false ∧ observed leg.exit i =
      OutputPulse.project (io.terminalPulse body.refExit) (observed body.exit) i}
  stopped : terminal (shotCode fab env boards k j) (fun i => 1+body.blockCount i) body.exit (io.terminalPulse body.refExit) = some parked

section
variable {r : Rig} {d : ParamDomain} {P : Type} {fab : BroadcastPlan r} {env : RigEnv r}
  {boards : BoardId r → ImageFamily d} {k : RTProgram r d} {j : d.Index}
  {io : RTProgramInputs r P} {a : RTProgramState r P} {s : BoardStates r}

abbrev CertifiedShot.exits (x : CertifiedShot fab env boards k j io a s) := x.parked.val.exit
abbrev CertifiedShot.refExit (x : CertifiedShot fab env boards k j io a s) := io.finishShot x.body.refExit

end

def certifyShot (fab : BroadcastPlan r) (env : RigEnv r) (boards : BoardId r → ImageFamily d)
    (k : RTProgram r d) (j : d.Index) (io : RTProgramInputs r P) (a : RTProgramState r P) (entries : BoardStates r)
    (inputs : ShotInputs (shotCode fab env boards k j) P) : Option (CertifiedShot fab env boards k j io a entries) := do
  let c := shotCode fab env boards k j
  if initial : a.cond = 0 ∧ ∀ i, (entries i).pc = 0 ∧ observed entries i = a.observation i then
    match hs : linear c (fun _ => 0) entries with
    | none => none
    | some p =>
      match he : certifyNode c io inputs k 0 (fun _ => 1) a p.exit with
      | none => none
      | some b =>
        match ht : terminal c (fun i => 1+b.blockCount i) b.exit (io.terminalPulse b.refExit) with
        | none => none
        | some t => return ⟨initial,inputs,p,hs,b,he,t,ht⟩
  else none

theorem compileRTProgram_sound {r : Rig} {d : ParamDomain} {k : RTProgram r d}
    {fab : BroadcastPlan r} {env : RigEnv r} {boards : BoardId r → ImageFamily d}
    {j : d.Index} {io : RTProgramInputs r P} {a : RTProgramState r P} {entries : BoardStates r}
    (ok : checkRTProgram fab env k = .ok boards) (exec : CertifiedShot fab env boards k j io a entries) :
    compileRTProgram fab env k j = .ok (fun i => ((boards i).sym,(boards i).image j)) ∧
    k.reference io j a = some exec.refExit ∧
    MachineRTProgramRun fab (fun i => (boards i).image j) entries exec.exits ∧
    ∀ i, (exec.exits i).holdAt.isSome ∧ (exec.exits i).resumeMisaligned = false ∧
      (exec.exits i).stk = (entries i).stk ∧ observeIsland _ (exec.exits i).ext.board = exec.refExit.observation i := by
  let path := exec.prolog.append (exec.body.toLeg.append exec.parked.val)
  refine ⟨(compileRTProgram_succeeds ok j).1,congrArg (Option.map io.finishShot) exec.body.source.reference,path.run,fun i => ?_⟩
  obtain ⟨held,aligned,obs⟩ := exec.parked.property i
  exact ⟨held,aligned,path.stack i,obs.trans
    (congrArg (fun f => OutputPulse.project (io.terminalPulse exec.body.refExit) f i) (funext exec.body.agrees))⟩

end RTMQ.Lowering
