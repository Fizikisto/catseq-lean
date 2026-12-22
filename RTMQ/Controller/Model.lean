import RTMQ.Controller.Protocol

/-! Command-level semantics. Each worker index names a configured peer.
Receipt events assume ordered, exclusive delivery to the configured tag.
Only completion tokens are read back by the current driver. A command
receipt conveys no parameter or physical-state evidence. -/

namespace RTMQ.Controller
open RTMQ.Spec

structure Command where
  epoch : Word
  opcode : Word
  count : Word
  argsEpoch : Word
  deriving DecidableEq, Repr

structure Session where
  epoch : Word := 0
  serial : Word := 0
  rejected : Word := 0
  deriving DecidableEq, Repr

def Command.valid (cmd : Command) (abi : Protocol) (slots : Nat) (epoch : Word) : Bool :=
  cmd.epoch == epoch + 1 && cmd.argsEpoch == cmd.epoch &&
    cmd.opcode.toNat ≤ slots && cmd.count.toNat ≤ abi.capacity

/-- A command can contain several shots. Serial numbers count completed shots. -/
structure Batch where
  opcode : Word
  remaining : Nat
  deriving DecidableEq, Repr

inductive Phase (n : Nat) where
  | boot | standby
  | between (batch : Batch)
  | preparing (batch : Batch) (pending : List (Fin n))
  | running (batch : Batch) (pending : List (Fin n))
  | collecting (batch : Batch) (pending : List (Fin n))
  | parking (pending : List (Fin n))
  | parked | fault
  deriving DecidableEq, Repr

structure Coordinator (n : Nat) where
  session : Session := {}
  phase : Phase n := .boot
  deriving DecidableEq, Repr

inductive Input (n : Nat) where
  | initialized
  | request (cmd : Command)
  | poll (stop : Bool)
  | accepted (worker : Fin n)
  | release
  | returned
  | completed (worker : Fin n) (token : Word)
  | report
  | parkAck (worker : Fin n)
  | resume
  | timeout

namespace Coordinator
variable {n : Nat}

/-- A missing transition means the event cannot advance this state. Timeout
    describes the completion polling budget, not a limit on host silence. -/
def step (abi : Protocol) (slots : Nat) (s : Coordinator n) (e : Input n) :
    Option (Coordinator n) := do
  let a := s.session
  let next (p : Phase n) := {s with phase := p}
  match s.phase, e with
  | .boot, .initialized | .parked, .resume => return next .standby
  | .standby, .request c =>
    if !c.valid abi slots a.epoch then
      return ⟨{a with rejected := a.rejected + 1},.standby⟩
    let p := if c.opcode.toNat == slots then Phase.parking (List.finRange n)
      else .between ⟨c.opcode,c.count.toNat⟩
    return ⟨{a with epoch := c.epoch},p⟩
  | .between b, .poll stop =>
    if stop || b.remaining == 0 then return next .standby
    return next (.preparing b (List.finRange n))
  | .preparing b (i :: rest), .accepted j =>
    guard (i == j)
    return next (.preparing b rest)
  | .preparing b [], .release => return next (.running b (List.finRange n))
  | .running b pending, .returned => return next (.collecting b pending)
  | .running b pending, .completed i token =>
    guard (token == a.serial + 1 && pending.contains i)
    return next (.running b (pending.erase i))
  | .collecting b pending, .completed i token =>
    guard (token == a.serial + 1 && pending.contains i)
    return next (.collecting b (pending.erase i))
  | .collecting b [], .report =>
    return ⟨{a with serial := a.serial + 1},.between {b with remaining := b.remaining - 1}⟩
  | .collecting _ (_ :: _), .timeout => return next .fault
  | .parking (i :: rest), .parkAck j =>
    guard (i == j)
    return next (.parking rest)
  | .parking [], .report => return next .parked
  | _, _ => none

variable (abi : Protocol) (slots : Nat) (a : Session)

theorem reject (c : Command) (h : c.valid abi slots a.epoch = false) :
    step abi slots (n := n) ⟨a,.standby⟩ (.request c) =
      some ⟨{a with rejected := a.rejected + 1},.standby⟩ := by simp [step,h]

theorem release_ready {s t : Coordinator n} (h : step abi slots s .release = some t) :
    ∃ b, s.phase = .preparing b [] ∧ t.phase = .running b (List.finRange n) := by
  cases s with
  | mk session phase =>
    cases phase <;> simp [step] at h
    case preparing b pending =>
      cases pending <;> simp at h
      subst t
      exact ⟨b,rfl,rfl⟩

theorem stop_between (b : Batch) :
    step abi slots (n := n) ⟨a,.between b⟩ (.poll true) = some ⟨a,.standby⟩ := by
  simp [step]

theorem warm_resume :
    step abi slots (n := n) ⟨a,.parked⟩ .resume = some ⟨a,.standby⟩ := rfl

theorem parked_no_start (c : Command) :
    step abi slots (n := n) ⟨a,.parked⟩ (.request c) = none := rfl

theorem fault_latched (e : Input n) :
    step abi slots ⟨a,.fault⟩ e = none := by cases e <;> rfl

end Coordinator

inductive Worker where
  | standby
  | accepted (op token : Word)
  | running (op token : Word)
  | parked
  deriving DecidableEq, Repr

inductive WorkerInput where
  | decision (op token : Word)
  | release (op : Word)
  | returned
  | resume

/-- The release barrier must carry the agreed opcode. An invalid decision
    produces no worker receipt. -/
def Worker.step (slots : Nat) : Worker → WorkerInput → Option Worker
  | .standby, .decision op token =>
    if op.toNat < slots then some (.accepted op token)
    else if op.toNat == slots then some .parked else some .standby
  | .accepted expected token, .release op =>
    if op == expected then some (.running op token) else none
  | .running .., .returned | .parked, .resume => some .standby
  | _, _ => none

theorem Worker.parked_no_release (slots : Nat) (op : Word) :
    Worker.step slots .parked (.release op) = none := rfl

end RTMQ.Controller
