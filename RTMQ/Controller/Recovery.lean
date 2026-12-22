import RTMQ.Dialect.Program.Control
import RTMQ.Controller.Model
import RTMQ.Checker.BoardState

/-! Optional supervisory protocol. A generation belongs to the whole fleet.
The transport must drain old traffic, authenticate each source and supply
fresh machine snapshots. Recovery images are separate from the installed
command loop. No event here resumes a machine halted by that loop. -/
namespace RTMQ.Controller.Recovery
open RTMQ.Spec RTMQ.IR

abbrev Board (r : Rig) (i : BoardId r) := NodeState (CohExt r.boards[i].kind.State)
abbrev Snapshot (r : Rig) := (i : BoardId r) → Board r i

/-- Precompiled, bounded actions. Entry is an application-specific minimum
    condition, which can be weaker than idle. Exit is always audited. -/
structure Plan (r : Rig) where
  fabric : SyncFabric r
  idle : IdleInvariant r
  accepts : (i : BoardId r) → Board r i → Bool
  image : BoardId r → Array Word

inductive Stage where
  | quiesced | restored | reinitialized | bootEntry | bootExit
  deriving DecidableEq

structure Receipt (r : Rig) where
  board : BoardId r
  generation : Nat
  stage : Stage
  ok : Bool

variable {r : Rig}

def complete (fabric : SyncFabric r) (g : Nat) (stage : Stage) (rs : List (Receipt r)) : Bool :=
  (rs.map (·.board)).Nodup && rs.all (fun a => fabric.participates a.board) && fabric.members.all fun i =>
    rs.any fun a => a.board == i && a.generation == g && a.stage == stage && a.ok

theorem every_board {fabric : SyncFabric r} {g stage} {rs : List (Receipt r)} (h : complete fabric g stage rs)
    (i : BoardId r) (active : fabric.participates i) : ∃ a ∈ rs, a.board = i ∧ a.generation = g ∧ a.stage = stage ∧ a.ok := by
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i ((fabric.mem_members i).mpr active)
  simpa [List.any_eq_true, and_assoc] using all

/-- At a detached execution boundary, with no active task, armed wake,
    pending timer or partial immediate. Exclusive access is a transport premise. -/
def quiet {k : BoardKind} (s : NodeState (CohExt k.State)) : Bool :=
  s.stk == 0 && s.rsm == 0 && s.holdAt.isNone && !s.pendingResume &&
  !s.resumeMisaligned && s.toCoreState.excClean && s.ext.deadline.isNone && s.gloStaged.isNone && s.chiStaged.isNone

def Plan.idleAt (p : Plan r) (i : BoardId r) (s : Board r i) : Bool :=
  quiet (k := r.boards[i].kind) s && ((p.idle.board i).audit _ s).isOk

def Plan.allIdle (p : Plan r) (snap : Snapshot r) : Bool :=
  p.fabric.members.all fun i => p.idleAt i (snap i)

/-- Simulate every action from the submitted boundary before authorizing
    any participant. A failed fetch or an early hold rejects the plan. -/
def Plan.admissible (p : Plan r) (snap : Snapshot r) : Bool :=
  p.fabric.members.all fun i =>
    let s := snap i
    let words := p.image i
    quiet (k := r.boards[i].kind) s && s.pc == 0 && p.accepts i s &&
      (runImage words words.size s).any fun u => u.pc == words.size && p.idleAt i u

inductive Reason where
  | recoverable | externalResetRequired
  deriving DecidableEq

/-- Only the active case can retain a binding or an unfinished batch. -/
inductive State (p : Plan r) where
  | active (generation : Nat) (control : Coordinator (p.fabric.members.length - 1)) (binding : Option Word)
  | fault (generation : Nat) (reason : Reason)
  | quiescing (generation : Nat)
  | restoring (generation : Nat)
  | resetting (generation : Nat)

inductive Event (p : Plan r) where
  | control (generation : Nat) (input : Input (p.fabric.members.length - 1))
  | failure (reason : Reason)
  | recover
  | externalReset
  | ready (receipts : List (Receipt r)) (entry : Snapshot r)
  | commit (receipts : List (Receipt r)) (exit : Snapshot r)
  | timeout

variable {p : Plan r}

def standby (g : Nat) : State p := .active g ⟨{},.standby⟩ none

/-- Commit checks observed exits independently of the predicted exits.
    A malformed, late or incomplete batch of receipts fails closed. -/
def finish (g : Nat) (stage : Stage) (rs : List (Receipt r)) (exit : Snapshot r) : State p :=
  if complete p.fabric g stage rs && p.allIdle exit then standby g
  else .fault g .externalResetRequired

def step (abi : Protocol) (slots : Nat) : State p → Event p → State p
  | .active g s binding, .control epoch input =>
    if g != epoch then .active g s binding else
    match Coordinator.step abi slots s input with
    | none => .active g s binding
    | some t => if t.phase == .fault then .fault g .externalResetRequired else .active g t binding
  | .active g .., .failure why => .fault g why
  | .active g .., .timeout | .fault g _, .failure .externalResetRequired =>
    .fault g .externalResetRequired
  | .fault g .recoverable, .recover => .quiescing (g+1)
  | .fault g _, .externalReset => .resetting (g+1)
  | .quiescing g, .ready rs entry =>
    if complete p.fabric g .quiesced rs && p.admissible entry then .restoring g
    else .fault g .externalResetRequired
  | .restoring g, .commit rs exit => finish g .restored rs exit
  | .resetting g, .commit rs exit => finish g .reinitialized rs exit
  | .quiescing g, .timeout | .restoring g, .timeout | .resetting g, .timeout
  | .quiescing g, .failure _ | .restoring g, .failure _ | .resetting g, .failure _ =>
    .fault g .externalResetRequired
  | s, _ => s

variable (abi : Protocol) (slots g : Nat)

theorem no_direct_return (why : Reason) (e : Event p) (g' : Nat) :
    step (p := p) abi slots (.fault g why) e ≠ standby g' := by
  cases why <;> cases e <;> simp [step,standby] <;> rename_i reason <;> cases reason <;> simp

theorem restore_requires_quiescence (rs : List (Receipt r)) (snap : Snapshot r)
    (h : step (p := p) abi slots (.quiescing g) (.ready rs snap) = .restoring g) :
    complete p.fabric g .quiesced rs ∧ p.admissible snap := by
  simp [step] at h
  exact h

theorem commit_checked (rs : List (Receipt r)) (snap : Snapshot r)
    (h : step (p := p) abi slots (.restoring g) (.commit rs snap) = standby g) :
    complete p.fabric g .restored rs ∧ p.allIdle snap := by
  simp [step,finish,standby] at h
  exact h

theorem no_retry (stage : Stage) (rs : List (Receipt r)) (snap : Snapshot r)
    (c : Coordinator (p.fabric.members.length - 1)) (binding : Option Word)
    (h : finish (p := p) g stage rs snap = .active g c binding) :
    c.phase = .standby ∧ c.session = {} ∧ binding = none := by
  unfold finish standby at h
  split at h <;> cases h
  exact ⟨rfl,rfl,rfl⟩

open RTMQ.Lowering
variable {g slots : Nat} {abi : Protocol}

/-- For every accepted snapshot, not just the boot witness, the recovery
image runs to a detached idle exit. Fresh commit evidence is still required. -/
theorem authorized {rs : List (Receipt r)} {snap : Snapshot r}
    (ok : step (p := p) abi slots (.quiescing g) (.ready rs snap) = .restoring g)
    (i : BoardId r) (active : p.fabric.participates i) :
    let words := p.image i
    let s := snap i
    quiet (k := r.boards[i].kind) s ∧ s.pc = 0 ∧ p.accepts i s ∧
      ∃ u, runImage words words.size s = some u ∧ u.pc = words.size ∧
        quiet (k := r.boards[i].kind) u ∧ (p.idle.auditAt i u).isOk := by
  have h := (restore_requires_quiescence abi slots g rs snap ok).2
  have row := List.all_eq_true.mp h i ((p.fabric.mem_members i).mpr active)
  simpa only [Plan.idleAt,IdleInvariant.auditAt,Bool.and_eq_true,beq_iff_eq,
    Option.any_eq_true,and_assoc] using row

theorem restored {rs : List (Receipt r)} {snap : Snapshot r}
    (ok : step (p := p) abi slots (.restoring g) (.commit rs snap) = standby g)
    (i : BoardId r) (active : p.fabric.participates i) :
    quiet (k := r.boards[i].kind) (snap i) ∧ (p.idle.auditAt i (snap i)).isOk := by
  have h := (commit_checked abi slots g rs snap ok).2
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i ((p.fabric.mem_members i).mpr active))


/-- An external launch failure discards a previous binding. A successful
recovery always increments the generation, including after partial batches. -/
theorem cycle (p : Plan r) (abi : Protocol) (slots g : Nat)
    (control : Coordinator (p.fabric.members.length-1)) (binding : Option Word)
    (rs exit : List (Receipt r)) (entry observed : Snapshot r)
    (quiesced : complete p.fabric (g+1) .quiesced rs) (plan : p.admissible entry)
    (installed : complete p.fabric (g+1) .restored exit) (readback : p.allIdle observed) :
    let advance := step (p := p) abi slots
    advance (.active g control binding) (.failure .recoverable) = .fault g .recoverable ∧
    advance (.fault g .recoverable) .recover = .quiescing (g+1) ∧
    advance (.quiescing (g+1)) (.ready rs entry) = .restoring (g+1) ∧
    advance (.restoring (g+1)) (.commit exit observed) = standby (g+1) := by
  simp [step,finish,quiesced,plan,installed,readback]

end RTMQ.Controller.Recovery
