import RTMQ.Conversion.ProgramToMachine.RTProgramCompiler
import Conversion.CatSeqToRTMQ.Indexed.Point

namespace CatSeq
open RTMQ.Spec RTMQ.IR RTMQ.Lowering RTProgramCompiler

/-- Structural check and relocation for every index in the domain.
Execution requires a separate shot certificate with concrete inputs. -/
structure LinkedArtifact (rig : Rig) (dom : ParamDomain) where
  fab : BroadcastPlan rig
  env : RigEnv rig
  rtProgram : RTProgram rig dom
  plans : BoardId rig → ProgramCFG.ImageFamily dom
  ok : checkRTProgram fab env rtProgram = .ok plans

private def checkedArtifact (fab : BroadcastPlan rig) (env : RigEnv rig) (rtProgram : RTProgram rig dom)
    (check : Except String (BoardId rig → ProgramCFG.ImageFamily dom))
    (same : check = checkRTProgram fab env rtProgram) : Except String (LinkedArtifact rig dom) :=
  match check with
  | .error message => .error message
  | .ok plans => .ok ⟨fab, env, rtProgram, plans, same.symm⟩

/-- Check the RTProgram layout and produce a family of linked images. -/
def compileLinked (fab : BroadcastPlan rig) (env : RigEnv rig) (rtProgram : RTProgram rig dom) :
    Except String (LinkedArtifact rig dom) :=
  checkedArtifact fab env rtProgram (checkRTProgram fab env rtProgram) rfl

def compileCached (fab : BroadcastPlan rig) (env : RigEnv rig) (k : RTProgram rig dom)
    (cache : Libraries env) :=
  checkedArtifact fab env k (checkCached fab env k cache) (checkCached_eq fab env k cache)

private theorem compileCached_eq (fab : BroadcastPlan rig) (env : RigEnv rig) (k : RTProgram rig dom)
    (cache : Libraries env) : compileCached fab env k cache = compileLinked fab env k := by
  unfold compileCached compileLinked
  simp only [checkCached_eq, checkRTProgram]

/-- Keep the result of the same elaboration that produced the linked RTProgram.
    For a WriterT action, pass its `run` to retain both the value and the log. -/
def compileWithResult (fab : BroadcastPlan rig) (program : ProgramM rig α)
    (env : RigEnv rig := fun _ => {}) : Except String (α × LinkedArtifact rig pointDomain) := do
  let (result, rtProgram, ⟨env,cache⟩) ← program.lower.elaborateForLink env (some fab.master)
  return (result, ← compileCached fab env rtProgram cache)

/-- Linked images for a single point, accessed with `imagesAt 0`. -/
abbrev PointArtifact (r : Rig) := LinkedArtifact r pointDomain

/-- Elaborate a sequence and link its RTProgram without running a shot. -/
def compileSeqLinked (fab : BroadcastPlan rig) (program : ProgramM rig α)
    (env : RigEnv rig := fun _ => {}) : Except String (LinkedArtifact rig pointDomain) :=
  (compileWithResult fab program env).map Prod.snd

/-- Discarding the result agrees with linking the original RTProgram directly,
    including failures during elaboration or linking. -/
theorem compileWithResult_linked (fab : BroadcastPlan rig) (program : ProgramM rig α)
    (env : RigEnv rig) :
    (compileWithResult fab program env).map Prod.snd = (do
      let (_, rtProgram, ⟨finalEnv,_⟩) ← program.lower.elaborateForLink env (some fab.master)
      compileLinked fab finalEnv rtProgram) := by
  unfold compileWithResult
  cases program.lower.elaborateForLink env (some fab.master) with
  | error => rfl
  | ok out =>
    obtain ⟨result, rtProgram, ⟨finalEnv, cache⟩⟩ := out
    simp only [Except.bind, Bind.bind, Except.pure, Pure.pure, compileCached_eq]
    cases compileLinked fab finalEnv rtProgram <;> rfl

def LinkedArtifact.imagesAt (b : LinkedArtifact rig dom) (j : dom.Index) :
    BoardId rig → Array Word :=
  fun i => (b.plans i).image j

theorem LinkedArtifact.control_sites (b : LinkedArtifact rig dom) (j : dom.Index) (i : BoardId rig) :
    ∃ stop, ControlSites (Placed (b.plans i) j) (b.env i).callerWidth b.rtProgram 0 1 stop :=
  broadcast_sites b.ok j i

theorem LinkedArtifact.linked_at (b : LinkedArtifact rig dom) (j : dom.Index) :
    compileRTProgram b.fab b.env b.rtProgram j =
      .ok (fun i => ((b.plans i).sym, b.imagesAt j i)) ∧
    ∀ i, linkProgram (ProgramCFG.blocksAt (b.plans i).blocks j) =
      some ((b.plans i).sym, b.imagesAt j i) :=
  compileRTProgram_succeeds b.ok j

private theorem link_origin {fab : BroadcastPlan r} {env : RigEnv r} {k : RTProgram r d}
    {check} {same : check = checkRTProgram fab env k} {a : LinkedArtifact r d}
    (ok : checkedArtifact fab env k check same = .ok a) :
    a.fab = fab ∧ a.env = env ∧ a.rtProgram = k := by
  cases check with
  | error => contradiction
  | ok => cases ok; exact ⟨rfl,rfl,rfl⟩

/-- Execution of the planned effects at their reference times.
    The raw loop and its realization are linked by Build.planned_source. -/
def IndexedOrigin (fab : BroadcastPlan r) (program : ProgramM r α) (env : RigEnv r) (x : α) : Prop :=
  let entry : SeqState r := {env, master := some fab.master}
  ∃ src exit, program.planned = .ok (x,src) ∧ program.lower entry = .ok (x,exit) ∧
    ProgramM.AccountedEpochs src.epochs ∧ ProgramM.IndexedRun src.epochs entry exit

/-- The result, source epochs and linked program are from one elaboration.
    Physical observation additionally requires a shot certificate. -/
theorem compilePoint_origin {fab : BroadcastPlan r} {program : ProgramM r α} {env : RigEnv r}
    {a : PointArtifact r} (ok : compileWithResult fab program env = .ok (x,a)) :
    IndexedOrigin fab program env x ∧
    a.fab = fab ∧
    (∃ cache, (program.lower).elaborateForLink env (some fab.master) =
      .ok (x,a.rtProgram,⟨a.env,cache⟩)) ∧
    (∀ i, linkProgram (ProgramCFG.blocksAt (a.plans i).blocks 0) =
      some ((a.plans i).sym, a.imagesAt 0 i)) := by
  unfold compileWithResult at ok
  cases h : (program.lower).elaborateForLink env (some fab.master) with
  | error => rw [h] at ok; contradiction
  | ok out =>
    obtain ⟨result,k,⟨finalEnv,cache⟩⟩ := out
    rw [h] at ok
    change (do
      let linked ← compileCached fab finalEnv k cache
      pure (result,linked) : Except String _) = _ at ok
    cases hl : compileCached fab finalEnv k cache with
    | error => rw [hl] at ok; contradiction
    | ok linked =>
      rw [hl] at ok
      cases ok
      obtain ⟨hf,he,hk⟩ := link_origin (same := checkCached_eq fab finalEnv k cache) hl
      obtain ⟨exit,built⟩ := CompileM.elaborated_result h
      obtain ⟨src,run,accounted⟩ := ProgramM.lower_source built
      subst finalEnv k
      exact ⟨⟨src,exit,run,built,accounted⟩,hf,⟨cache,rfl⟩,(a.linked_at 0).2⟩

/-- All evidence supplied for one complete RTProgram, indexed by its linked
images and scan point. P is the source model's external state. -/
structure ShotRequest (b : LinkedArtifact rig dom) (j : dom.Index) (P : Type) where
  io : RTProgramInputs rig P
  initial : RTProgramState rig P
  entries : BoardStates rig
  inputs : ShotInputs (shotCode b.fab b.env b.plans b.rtProgram j) P

section
variable {rig : Rig} {dom : ParamDomain} {b : LinkedArtifact rig dom}
  {j : dom.Index} {P : Type}

/-- The backend certificate stores its concrete trigger, SCP and CALL inputs
as a field. Tie that field to the request as well as the indexed entries. -/
structure ShotRequest.Certificate (q : ShotRequest b j P) where
  shot : CertifiedShot b.fab b.env b.plans b.rtProgram j q.io q.initial q.entries
  inputs_eq : shot.inputs = q.inputs

/-- Check the complete shot, including its prologue and terminal barrier. -/
def ShotRequest.certify (q : ShotRequest b j P) : Option q.Certificate :=
  match h : certifyShot b.fab b.env b.plans b.rtProgram j q.io q.initial q.entries q.inputs with
  | none => none
  | some shot => some ⟨shot, by
      simp only [certifyShot] at h
      split at h
      all_goals repeat' first | contradiction | split at h
      all_goals cases h; rfl⟩

/-- Source agreement and machine execution for exactly the requested point. -/
theorem ShotRequest.Certificate.sound {q : ShotRequest b j P} (c : q.Certificate) :
    b.rtProgram.reference q.io j q.initial = some c.shot.refExit ∧
    MachineRTProgramRun b.fab (b.imagesAt j) q.entries c.shot.exits ∧
    ∀ i, (c.shot.exits i).holdAt.isSome ∧ (c.shot.exits i).resumeMisaligned = false ∧
      (c.shot.exits i).stk = (q.entries i).stk ∧
      observeIsland _ (c.shot.exits i).ext.board = c.shot.refExit.observation i :=
  (compileRTProgram_sound b.ok c.shot).2

/-- Source accounting and concrete machine agreement for the same point.
    The observation reference here is the lowered RTProgram. -/
theorem compilePoint_certified {r : Rig} {fab : BroadcastPlan r} {program : ProgramM r α}
    {env : RigEnv r} {a : PointArtifact r} (ok : compileWithResult fab program env = .ok (x,a))
    {q : ShotRequest a 0 P} (c : q.Certificate) :
    IndexedOrigin fab program env x ∧
    (∃ cache, (program.lower).elaborateForLink env (some fab.master) =
      .ok (x,a.rtProgram,⟨a.env,cache⟩)) ∧
    a.rtProgram.reference q.io 0 q.initial = some c.shot.refExit ∧
    MachineRTProgramRun fab (a.imagesAt 0) q.entries c.shot.exits ∧
    ∀ i, observeIsland _ (c.shot.exits i).ext.board = c.shot.refExit.observation i := by
  obtain ⟨source,hf,lowered,_⟩ := compilePoint_origin ok
  obtain ⟨ref,run,exits⟩ := c.sound
  exact ⟨source,lowered,ref,hf ▸ run,fun i => (exits i).2.2.2⟩

end

end CatSeq
