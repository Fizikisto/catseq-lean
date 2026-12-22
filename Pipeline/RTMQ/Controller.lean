import RTMQ.Contracts.BoardState
import RTMQ.Profile.Address
import RTMQ.Conversion.ControlToMachine.Barrier
import RTMQ.Linking.Relocation
import Conversion.CatSeqToRTMQ.Control.Shell
import RTMQ.Assembly.Arithmetic

namespace CatSeq
open RTMQ
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

namespace Primary

def resync (fab : SyncFabric r) (i : BoardId r)
    (msg : Broadcast := .decision) : Assembly.Code Unit := do
  let blocks ← liftM (Barrier.domain fab i .steady msg)
  let base ← Assembly.here
  for b in blocks do
    unless bodyAllowed b.body do throw "invalid barrier body"
    Assembly.emit b.body
    Assembly.finish (b.term.relocate base)

/-- Broadcast the full opcode after all recipients are armed. Both sender and
    receivers copy the delivered word at the common calibrated release epoch. -/
def distribute (fab : SyncFabric r) (i : BoardId r)
    (opcode : Reg) : Assembly.Code Unit := do
  Assembly.emit [runningRsm]
  if fab matches .single _ then return
  if i == fab.leader then Assembly.copy condReg opcode
  resync fab i .decision
  Assembly.copy opcode condReg

end Primary

/-- Validate logical peers against physical unicast addresses. A sparse
    bus requires ADR readback, including bit 31 on excluded receivers. -/
private def checkAddresses (fab : SyncFabric r) (addresses : AddressMap r)
    (abi : Controller.Protocol) (peers : (i : BoardId r) → i ≠ fab.leader → Controller.Peer)
    (host : Word) (adr : Option (BoardId r → Word)) : Except String Unit := do
  if let .coordinated bus := fab then
    if addresses.aliasesNode fab.leader bus.destination then throw "broadcast aliases physical board"
  for i in List.finRange r.boards.size do
    if !addresses.sameBus fab.leader i then
      if fab.participates i then throw "participant on another bus"
      continue
    let dst := (addresses.resolve i).node.val
    if host.toNat == dst then throw "host aliases physical board"
    if h : i = fab.leader then
      unless abi.controller.val == dst do throw "coordinator address mismatch"
    else if fab.participates i && (peers i h).node.val != dst then
      throw s!"worker address mismatch at {i.val}"
    if let some observed := adr then
      let word := observed i
      unless (word.truncate 16).toNat == dst do throw s!"ADR mismatch at {i.val}"
      if i != fab.leader && word.getLsbD 31 == fab.participates i then
        throw s!"broadcast membership at {i.val}"
    else if !fab.participates i then throw "missing RTLink ADR observations"

namespace Primary
open Assembly

/-- The sole public program entry is independent of Experiment policy.
    Park is the immediately following opcode in the command protocol. -/
def runOpcode : Word := 0
def parkOpcode : Word := BitVec.ofNat 32 Controller.Protocol.park

/-- The key order is preserved even when the computation can fail at any row. -/
theorem order {α β κ : Type} {xs : List α} {ys : Array β}
    {f : α → Except String β} {key : β → κ} {expected : α → κ}
    (built : xs.toArray.mapM f = .ok ys)
    (same : ∀ x y, f x = .ok y → key y = expected x) :
    ys.toList.map key = xs.map expected := by
  rw [List.mapM_toArray] at built
  obtain ⟨zs,m,done⟩ := Source.Block.bind_ok built
  cases done
  clear built
  induction xs generalizing zs with
  | nil => change Except.ok [] = _ at m; cases m; rfl
  | cons i is ih =>
    rw [List.mapM_cons] at m
    obtain ⟨z,first,rest⟩ := Source.Block.bind_ok m
    obtain ⟨ys,next,eq⟩ := Source.Block.bind_ok rest
    cases eq
    rw [List.map_cons,List.map_cons,same i _ first,ih ys next]

private def enter : Code Unit := do
  discard (Entry.LocalCall.issueGroup ⟨"Experiment",#[],0⟩ 0 [] [])

private def build (fab : SyncFabric r) (addresses : AddressMap r)
    (abi : Controller.Protocol) (peers : (i : BoardId r) → i ≠ fab.leader → Controller.Peer)
    (host : Word) (adr : Option (BoardId r → Word))
    (record : Reg → Reg → Reg → Reg → Reg → Reg → List Reg → Code Unit) :
    Except String (Array (BoardId r × Assembly.Object)) := do
  unless decide (r.boards[fab.leader].kind = .master) do throw "primary requires Master"
  checkAddresses fab addresses abi peers host adr
  let ids := fab.members
  let workers := ids.filterMap fun i => if h : i = fab.leader then none else some (peers i h)
  ids.toArray.mapM fun i => do
    let role : ControllerUnit.Role :=
      if h : i = fab.leader then .coordinator workers host else .worker (peers i h)
    let (_,obj) ← ControllerUnit.compile i (.primary abi role {
      enter, release := distribute fab i, record})
    unless obj.entries.lookup "Experiment" == some obj.blocks.size do throw "invalid program entry"
    return (i,obj)

private theorem covers {fab : SyncFabric r} {addresses abi peers host adr record boards}
    (ok : build fab addresses abi peers host adr record = .ok boards) :
    boards.toList.map Prod.fst = fab.members := by
  unfold build at ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,h⟩ := Source.Block.bind_ok ok
  refine (order (expected := id) h ?_).trans (List.map_id _)
  intro i y done
  obtain ⟨⟨_,_⟩,_,eq⟩ := Source.Block.bind_ok done
  dsimp only at eq
  split at eq <;> try contradiction
  cases eq
  rfl

structure Resident {r : Rig} (fab : SyncFabric r) (idle : IdleInvariant r) where
  private mk ::
  boards : Array (BoardId r × Assembly.Object)
  abi : Controller.Protocol
  host : Word
  addresses : AddressMap r
  private compiled : ∃ peers adr record, build fab addresses abi peers host adr record = .ok boards

theorem Resident.members (resident : Resident fab idle) :
    resident.boards.toList.map Prod.fst = fab.members := by
  obtain ⟨_,_,_,ok⟩ := resident.compiled
  exact covers ok

theorem Resident.nonempty (resident : Resident fab idle) : resident.boards ≠ #[] := by
  intro bad
  have h := (fab.mem_members fab.leader).mpr fab.leader_active
  rw [← resident.members,bad] at h
  simp at h

def prepare (fab : SyncFabric r) (idle : IdleInvariant r) (addresses : AddressMap r)
    (abi : Controller.Protocol) (peers : (i : BoardId r) → i ≠ fab.leader → Controller.Peer)
    (host : Word) (adr : Option (BoardId r → Word) := none)
    (record : Reg → Reg → Reg → Reg → Reg → Reg → List Reg → Code Unit :=
      fun _ _ _ _ _ _ _ => pure ()) :
    Except String (Resident fab idle) :=
  match ok : build fab addresses abi peers host adr record with
  | .error e => .error e
  | .ok boards => .ok ⟨boards,abi,host,addresses,peers,adr,record,ok⟩

end Primary
end CatSeq
