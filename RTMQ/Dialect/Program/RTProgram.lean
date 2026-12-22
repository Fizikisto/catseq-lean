import RTMQ.Dialect.Program.Control
import RTMQ.Dialect.Schedule.RigidIsland
import Init.Data.List.Sort.Lemmas

namespace RTMQ.IR
open RTMQ.Spec

inductive RTProgram (rig : Rig) (dom : ParamDomain)
  | island (body : RigidIsland rig dom)
  | waitExtTrigger (config : TriggerConfig)
  | waitScpData (tag : BitVec 20)
  | masterCall (functionId : Nat) (arguments : List Word)
  | resyncBarrier (phase : BarrierPhase) (message : Broadcast)
  | constBranch (yes no : RTProgram rig dom)
  | seq (first next : RTProgram rig dom)
  | repeatUntil (maxRetries : Nat) (body : RTProgram rig dom)

end RTMQ.IR

namespace RTMQ.IR
open RTMQ.Spec

private def chronologicalFrom (key : α → Nat) (prev : Nat) : List α → Bool
  | [] => true
  | p :: rest => prev ≤ key p && chronologicalFrom key (key p) rest

private theorem chronological_sound (ok : chronologicalFrom (α := α) key prev sites) :
    (∀ p ∈ sites, prev ≤ key p) ∧ sites.Pairwise (fun p q => key p ≤ key q) := by
  induction sites generalizing prev with
  | nil => simp
  | cons p rest ih =>
    simp only [chronologicalFrom,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨lower,sorted⟩ := ih ok.2
    refine ⟨?_,List.pairwise_cons.mpr ⟨lower,sorted⟩⟩
    intro q member
    rcases List.mem_cons.mp member with rfl | member
    · exact ok.1
    · exact Nat.le_trans ok.1 (lower q member)

-- The structural fast path lets chronological source traces reduce in the kernel.
def chronological (key : α → Nat) (sites : List α) :=
  if chronologicalFrom key 0 sites then sites else sites.mergeSort (fun p q => key p ≤ key q)

theorem chronological_eq (key : α → Nat) (sites : List α) :
    chronological key sites = sites.mergeSort (fun p q => key p ≤ key q) := by
  unfold chronological
  split
  · symm
    apply List.mergeSort_of_pairwise
    simpa only [decide_eq_true_eq] using (chronological_sound ‹chronologicalFrom key 0 sites = true›).2
  · rfl

/-- Project one rigid island at the supplied local start cycle. -/
def RigidIsland.projectAt (m : RigidIsland r d) (j : d.Index) (i : BoardId r)
    (start : Nat) (initial : IslandObservation) : Option IslandObservation := do
  let board := r.boards[i]
  if let .flex _ := board.kind then none
  let sites ← (m.sites i).mapM fun site => do
    let requested := m.lead + site.desired.eval (d.param j)
    let delay := board.trigSkew + board.outputDelay site.channel
    guard (delay ≤ requested)
    pure (start + (requested-delay), site.op)
  return (chronological Prod.fst sites).foldl (fun obs (t,op) =>
    op.project t obs) initial

structure RTProgramState (r : Rig) (P : Type) where
  externalState : P
  cond : Word := 0
  observation : BoardId r → IslandObservation
  attempts : Nat := 0

/-- A source-visible pulse on the coordinating Master's TTL output. -/
structure OutputPulse (r : Rig) where
  sender : BoardId r
  pin : Fin 32
  cycle : Nat

def OutputPulse.project (pulse : Option (OutputPulse r)) (obs : BoardId r → IslandObservation) :=
  fun i => match pulse with
    | none => obs i
    | some p =>
      if i = p.sender then
        let mask : Word := 1 <<< p.pin.val
        let hi := projectOp .master p.cycle (obs i) (.ttlWrite mask mask)
        projectOp .master (p.cycle+1) hi (.ttlWrite mask 0)
      else obs i

/-- Source environment for a shot. The clock model supplies calibrated local
    entry cycles. The Master callback supplies the RTFunc's source result. -/
structure RTProgramInputs (r : Rig) (P : Type) where
  islandStart : P → BoardId r → Nat
  finishIsland : P → Nat → P
  trigger : TriggerConfig → RTProgramState r P → Option (RTProgramState r P)
  call : Nat → List Word → RTProgramState r P → Option (Word × RTProgramState r P)
  barrier : BarrierPhase → Broadcast → RTProgramState r P → Option (RTProgramState r P)
  /-- Optional physical output of the implicit terminal barrier. -/
  terminalPulse : RTProgramState r P → Option (OutputPulse r) := fun _ => none

  scpData : BitVec 20 → RTProgramState r P → Option (RTProgramState r P) := fun _ _ => none

private def projectBoards {α : Type} : (n : Nat) → (Fin n → Option α) → Option (Fin n → α)
  | 0,_ => some Fin.elim0
  | n+1,f => do
    let head ← f 0
    let tail ← projectBoards n fun i => f i.succ
    return Fin.cases head tail

def runAttempts (step : RTProgramState r P → Option (RTProgramState r P)) :
    Nat → RTProgramState r P → Option (RTProgramState r P)
  | 0,s => some s
  | n+1,s => do
    let u ← step {s with attempts := s.attempts+1}
    if u.cond != 0 then return u else runAttempts step n u

theorem runAttempts_firstQualifying
    (step : RTProgramState r P → Option (RTProgramState r P)) (states : Nat → RTProgramState r P)
    (attempt : ∀ i, step {states i with attempts := (states i).attempts+1} = some (states (i+1)))
    (cap start : Nat) :
    runAttempts step cap (states start) =
      some (states (start + firstQualifying (fun i => (states (start+i+1)).cond != 0) cap)) := by
  induction cap generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [runAttempts,firstQualifying,attempt,Nat.add_zero]
    by_cases done : (states (start+1)).cond = 0
    · simpa [done,Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (start+1)
    · simp
      split <;> rename_i h
      · exact False.elim (done h)
      · rfl

def RTProgram.referenceNode (io : RTProgramInputs r P) (j : d.Index) :
    RTProgram r d → RTProgramState r P → Option (RTProgramState r P)
  | .island m,s => do
    let obs ← projectBoards r.boards.size fun i =>
      (m.projectAt j i (io.islandStart s.externalState i) (s.observation i)).map IslandObservation.snapshot
    let next := io.finishIsland s.externalState (m.duration.eval (d.param j))
    return {s with observation := obs, externalState := next}
  | .waitScpData tag,s => io.scpData tag s
  | .waitExtTrigger cfg,s => io.trigger cfg s
  | .masterCall fn args,s => do
    let (v,u) ← io.call fn args s
    return {u with cond := v}
  | .resyncBarrier phase msg,s => io.barrier phase msg s
  | .constBranch yes no,s => if s.cond != 0 then yes.referenceNode io j s else no.referenceNode io j s
  | .seq a b,s => (a.referenceNode io j s).bind (b.referenceNode io j)
  | .repeatUntil cap body,s => runAttempts (body.referenceNode io j) cap s

def RTProgramInputs.finishShot (io : RTProgramInputs r P) (s : RTProgramState r P) :=
  {s with observation := OutputPulse.project (io.terminalPulse s) s.observation}

def RTProgram.reference (io : RTProgramInputs r P) (j : d.Index) (k : RTProgram r d) (s : RTProgramState r P) :=
  (k.referenceNode io j s).map io.finishShot

end RTMQ.IR
