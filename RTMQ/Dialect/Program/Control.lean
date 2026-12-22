import RTMQ.Profile.Rig

namespace RTMQ.IR
open RTMQ.Spec

inductive BarrierPhase | initial | steady deriving DecidableEq
inductive Broadcast | wake | decision deriving DecidableEq

structure BarrierBudget where
  initialBudget : Nat := 38
  steadyBudget : Nat := 29

def BarrierBudget.limit (b : BarrierBudget) : BarrierPhase → Nat
  | .initial => b.initialBudget
  | .steady => b.steadyBudget

/-- The RTLink receivers share a destination and tag on the broadcast fabric.
    TTL receivers share an output pin on the coordinating Master. -/
inductive SyncLink | rtlink | ttlTrigger deriving DecidableEq

structure BarrierRoute where
  link : SyncLink
  budget : BarrierBudget := {}
  /-- Upper bound on receiver arrival at the parking code, relative to entry. -/
  receiverLag : Nat
  /-- Lower bound on sender arrival at the dispatch code, relative to entry. -/
  senderLead : Nat
  /-- Calibrated cycles from the send instruction to delivery and from delivery to issue. -/
  transit : Nat
  release : Nat

/-- Total routes for the dense, coordinated machine projection. -/
structure BroadcastPlan (r : Rig) where
  master : BoardId r
  masterKind : r.boards[master].kind = .master
  route : (i : BoardId r) → i ≠ master → BarrierRoute
  destination : Word
  tag : Fin 8192
  pulsePin : Fin 32

/-- Coherent receivers are addressed physically. Timing budgets are
checked at each barrier, where phase and dispatch costs are known. -/
def BarrierRoute.supported (route : BarrierRoute) : BoardKind → Bool
  | .master => true
  | .rwg _ | .rsp => route.link == .rtlink
  | .flex _ => false

structure CoordinatedFabric (r : Rig) where
  master : BoardId r
  masterKind : r.boards[master].kind = .master
  receivers : List (BoardId r × BarrierRoute)
  destination : Fin 65536
  tag : Fin 8192
  pulsePin : Fin 32
  nonempty : receivers ≠ []
  unique : (master :: receivers.map Prod.fst).Nodup
  supported : receivers.all (fun p => p.2.supported r.boards[p.1].kind) = true

/-- Each receiver supplies its own route. The remaining addresses are
outside this domain. Use a singleton for an independent core. -/
inductive SyncFabric (r : Rig) where
  | single (board : BoardId r)
  | coordinated (bus : CoordinatedFabric r)

namespace SyncFabric
variable {r : Rig}

def members : SyncFabric r → List (BoardId r)
  | .single i => [i]
  | .coordinated bus => bus.master :: bus.receivers.map Prod.fst

def leader : SyncFabric r → BoardId r
  | .single i => i
  | .coordinated bus => bus.master

def participates (f : SyncFabric r) (i : BoardId r) : Bool := i ∈ f.members

abbrev Member (f : SyncFabric r) := { i : BoardId r // i ∈ f.members }

theorem unique (f : SyncFabric r) : f.members.Nodup := by
  cases f with
  | single i => simp [members]
  | coordinated bus => exact bus.unique

theorem mem_members (f : SyncFabric r) (i : BoardId r) :
    i ∈ f.members ↔ f.participates i := by simp [participates]

theorem leader_active (f : SyncFabric r) : f.participates f.leader := by
  cases f <;> simp [participates, members, leader]

@[simp] theorem single_iff (i j : BoardId r) :
    (single i).participates j ↔ j = i := by simp [participates, members]

theorem receiver_iff (bus : CoordinatedFabric r) (i : BoardId r) (h : i ≠ bus.master) :
    (coordinated bus).participates i ↔ ∃ route, (i,route) ∈ bus.receivers := by
  rw [← mem_members]
  simp [members,h]

/-- Validate a physical route table at the configuration boundary. -/
def ofRoutes (master : BoardId r) (receivers : List (BoardId r × BarrierRoute))
    (destination : Fin 65536) (tag : Fin 8192) (pulsePin : Fin 32) : Except String (SyncFabric r) := do
  if hm : r.boards[master].kind = .master then
    if hn : receivers ≠ [] then
      if hu : (master :: receivers.map Prod.fst).Nodup then
        if hs : receivers.all (fun p => p.2.supported r.boards[p.1].kind) then
          return .coordinated ⟨master,hm,receivers,destination,tag,pulsePin,hn,hu,hs⟩
        throw "unsupported synchronization route"
      throw "duplicate synchronization member"
    throw "use a singleton without receivers"
  throw "coordinator must be a Master"

end SyncFabric

inductive TriggerSource | gpio | trg1 | trg0 deriving DecidableEq

def TriggerSource.mask : TriggerSource → BitVec 20
  | .gpio => 0x80
  | .trg1 => 0x100
  | .trg0 => 0x200

/-- Remaining time from the sampled edge to the next island entry.
The caller has already reserved that island's physical preparation. -/
structure TriggerDeadline where
  available : Int
  release : Nat

structure TriggerConfig where
  source : TriggerSource := .gpio
  preload : Option (BitVec 31) := none
  flush : Bool := false
  readTag : Bool := false
  deadline : Option TriggerDeadline := none

/-- Number of attempts executed. Predicate index zero is the first attempt. -/
def firstQualifying (qualifies : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if qualifies 0 then 1 else 1 + firstQualifying (qualifies ∘ Nat.succ) n

theorem firstQualifying_le (q : Nat → Bool) (n : Nat) : firstQualifying q n ≤ n := by
  induction n generalizing q with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [firstQualifying]
    split <;> first | omega | have := ih (q ∘ Nat.succ); omega

end RTMQ.IR
