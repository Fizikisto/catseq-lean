import RTMQ.Controller.Model
import Pipeline.RTMQ.Installation.Artifact
import RTMQ.Controller.Loader

namespace CatSeq.Install
open Source RTMQ RTMQ.IR RTMQ.Spec RTMQ.Controller.Loader

/-- A row of consumed frames, keyed to the loaded ICH and input revision.
Offline replay assumes an exclusive, ordered trace from the transport. -/
structure Delivery (r : Rig) where
  board : BoardId r
  address : PhysicalAddress
  installation : String
  inputs : String
  generation : Nat
  frames : Array Frame
  deriving DecidableEq

structure Snapshot (r : Rig) where
  board : BoardId r
  ich : Array Word
  machine : Machine

def Section.frames (s : Section r) (dst : Fin 65535) : Array Frame := Id.run do
  let mut xs := #[]
  match s.placement.location with
  | .scp first =>
    for j in [:(s.words.size+1)/2] do
      xs := xs.push (deposit dst (first+j) s.words[2*j]! (s.words[2*j+1]?.getD 0))
  | .dch a =>
    xs := xs.push (assign dst dcfAddr 0)
    for j in [:s.words.size] do
      xs := xs.push (assign dst dcaAddr (BitVec.ofNat 32 (a+4*j)))
      xs := xs.push (assign dst dcdAddr s.words[j]!)
    xs := xs.push (assign dst dcfAddr 0)
  return xs

def Section.matchesState (s : Section r) (m : Machine) : Bool :=
  s.words.toList.zipIdx.all fun (w,j) =>
    match s.placement.location with
    | .dch a => m.cache.word (a/4+j) == w
    | .scp first => m.scratch[2*first+j]? == some w

def Package.plan (p : Package r) (generation : Nat) : List (Delivery r) :=
  let identity := p.identity
  let inputs := inputDigest p.sections
  p.nodes.map fun n =>
    let localData := p.sections.filter (·.placement.obj.owner == n.board)
    ⟨n.board,n.address,identity,inputs,generation,localData.toArray.flatMap (·.frames n.address.node)⟩

def replay (n : Node r) (snapshot : Snapshot r) (frames : Array Frame)
    (expected : List (Section r)) : Except String (Snapshot r) := do
  let m := snapshot.machine
  unless snapshot.board == n.board && snapshot.ich == n.entry.image.words &&
      m.supports r.boards[n.board].kind && m.quiescent do throw "invalid held installation snapshot"
  let mut u := m
  for f in frames do
    let some v := u.deliver n.address.node f | throw "failed installation frame"
    u := v
  unless u.quiescent && u.core.pc == m.core.pc && u.core.holdAt == m.core.holdAt do
    throw "installation changed execution state"
  for s in expected do
    unless s.placement.obj.owner == n.board && s.matchesState u do throw "incomplete section"
  if expected.any (fun s => s.placement.location matches .dch _) then
    unless u.cache.flags == 0 && u.cache.armed.isNone do throw "DCH still selected"
  return {snapshot with machine := u}

structure Ready (r : Rig) where
  private mk ::
  image : Package r
  generation : Nat
  fleet : List (Snapshot r)

/-- ICH is preinstalled and read back. A plan alone cannot establish
readiness. Check every consumed frame and replay every node. -/
def verifyInstallation (p : Package r) (generation : Nat) (start : List (Snapshot r))
    (consumed : List (Delivery r)) : Except String (Ready r) := do
  unless consumed == p.plan generation do throw "stale, partial or corrupt installation"
  unless start.map (·.board) == p.nodes.map Node.board do throw "missing installation snapshot"
  let mut fleet := #[]
  for n in p.nodes, s in start, d in consumed do
    unless s.machine.core.pc == 0 do throw "unexpected installation PC"
    let expected := p.sections.filter (·.placement.obj.owner == n.board)
    fleet := fleet.push (← replay n s d.frames expected)
  return ⟨p,generation,fleet.toList⟩

inductive Method where
  | direct
  | staged (tag : Nat)

structure Update (r : Rig) where
  installation : String
  generation : Nat
  previousInputs : String
  replacement : Section r
  method : Method
  maxFrames : Nat

/-- A Controller standby observation and a quiescent machine snapshot
are both required. A hold inside an active task is insufficient. -/
def Ready.prepare (current : Ready r) (controller : Controller.Coordinator n)
    (request : Update r) : Except String (Package r × Delivery r) := do
  unless controller.phase == .standby do throw "update requires Controller standby"
  let p := current.image
  let id := p.identity
  unless request.installation == id && request.generation == current.generation &&
      request.previousInputs == inputDigest p.sections do throw "stale update"
  let s := request.replacement
  let i := s.placement.obj.owner
  unless s.placement.obj.life == .input && p.sections.any (·.placement == s.placement) do
    throw "replacement must match one installed input"
  s.check
  let some node := p.nodes.find? (·.board == i) | throw "unknown target"
  let some snap := current.fleet.find? (·.board == i) | throw "missing target"
  unless current.fleet.all (·.machine.quiescent) do throw "active fleet"
  let next ← link p.addresses (p.nodes.map Node.entry) (p.sections.map fun x => if x.placement == s.placement then s else x)
  let frames ← match request.method, s.placement.location with
    | .direct, _ => pure (s.frames node.address.node)
    | .staged tag, .dch a => do
      let boxes := p.nodes.flatMap (·.entry.mailboxes)
      if boxes.contains ⟨i,tag⟩ then throw "staging would overwrite mailbox"
      Memory.checkLayout (p.sections.map (·.placement)) (⟨i,tag⟩ :: boxes)
      pure (staged node.address.node a tag s.words snap.machine)
    | .staged _, .scp _ => throw "SCP inputs use data deposits"
  unless frames.size ≤ request.maxFrames do throw "update exceeds frame budget"
  return (next,⟨i,node.address,id,inputDigest next.sections,current.generation+1,frames⟩)

/-- Use the current authoritative snapshot again at commit. Interrupted
physical transfers require readback/recovery before reusing a snapshot. -/
def Ready.update (current : Ready r) (controller : Controller.Coordinator n)
    (request : Update r) (consumed : Delivery r) : Except String (Ready r) := do
  let (next,expected) ← current.prepare controller request
  unless consumed == expected do throw "incomplete or stale input update"
  let mut fleet := #[]
  for node in next.nodes, old in current.fleet do
    if node.board != consumed.board then
      fleet := fleet.push old
      continue
    let new ← replay node old consumed.frames [request.replacement]
    if let .staged _ := request.method then
      unless new.machine.scratch == old.machine.scratch && new.machine.scp[0] == 0 &&
          bank new.machine.core scpAddr == 0 do throw "staging postcondition"
    fleet := fleet.push new
  return ⟨next,consumed.generation,fleet.toList⟩

end CatSeq.Install
