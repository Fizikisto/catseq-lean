import Pipeline.RTMQ.Experiment.Run
import Pipeline.RTMQ.Installation.Artifact
import RTMQ.Controller.Recovery

/-! Offline, exclusive secondary-port replacement. The supervisor owns
    freshness, access exclusion, readback and transport drain. -/
namespace CatSeq.Primary.Replacement
open RTMQ RTMQ.Spec RTMQ.IR Controller.Recovery Lean
variable {r : Rig} {fab : SyncFabric r} {idle : IdleInvariant r}

/-- Index every addressed ICH write relative to the first replaceable PC. -/
structure Write where
  offset : Nat
  word : Word
  deriving DecidableEq

def Write.pc (w : Write) (entry : Nat) := entry + w.offset

theorem protected_prefix (w : Write) (entry : Nat) : entry ≤ w.pc entry :=
  Nat.le_add_right _ _

structure Region (r : Rig) where
  private mk ::
  board : BoardId r
  address : PhysicalAddress
  entry : Nat
  resume : Nat
  prior : Array Word
  target : Array Word
  writes : Array Write

structure Revision where
  generation : Nat
  abi : String
  deployment : String
  deriving DecidableEq

structure Plan (fab : SyncFabric r) (idle : IdleInvariant r) where
  private mk ::
  regions : List (Region r)
  old : Revision
  new : Revision
  data : List (Install.Section r)

private def region (address : PhysicalAddress) (i : BoardId r) (a b : Assembly.Image) :
    Except String (Region r) := do
  let some entry := a.symbols.lookup "Experiment" | throw "no entry"
  let some resume := a.symbols.lookup "Controller.warmResume" | throw "no park"
  unless resume < entry && entry < min a.words.size b.words.size &&
      b.symbols.lookup "Experiment" == some entry &&
      b.symbols.lookup "Controller.warmResume" == some resume &&
      a.words.extract 0 entry == b.words.extract 0 entry do throw "incompatible Controller"
  let mut writes := #[]
  for pc in [entry:b.words.size] do
    if a.words[pc]? != b.words[pc]? then writes := writes.push ⟨pc-entry,b.words[pc]!⟩
  return ⟨i,address,entry,resume,a.words,b.words,writes⟩

/-- Both clients must link against this exact resident. Data and persistent
    allocations are frozen for the entire transaction. -/
def plan (driver : Resident fab idle) (old new : Experiment.Package fab idle) (generation : Nat)
    (data : List (Install.Section r)) : Except String (Plan fab idle) := do
  unless generation > 0 && generation+1 < 2^32 do throw "invalid generation"
  for d in data do
    d.check
    unless fab.participates d.placement.obj.owner do throw "inactive allocation"
  Source.Memory.checkLayout (data.map (·.placement)) []
  let a ← driver.link (some old)
  let b ← driver.link (some new)
  let regions ← a.toList.mapM fun (i,x) => do
    let some y := b.toList.lookup i | throw "missing member"
    region (driver.addresses.resolve i) i x y
  let abi := Install.digest (toJson ("primary-v1",regions.map fun x =>
    (x.board.val,x.address.space,x.address.node.val,x.entry,x.resume,Artifact.sha256Hex (x.prior.extract 0 x.entry))))
  let sections := data.map fun d =>
    (d.placement.obj.owner.val,d.placement.obj.id,reprStr d.placement.location,Artifact.sha256Hex d.words)
  let id (code : Region r → Array Word) := Install.digest
    (toJson (abi,regions.map fun x => Artifact.sha256Hex (code x),sections))
  return ⟨regions,⟨generation,abi,id (·.prior)⟩,⟨generation+1,abi,id (·.target)⟩,data⟩

/-- The secondary port effect is an explicit assumption. This function
    models addressed writes within the new executable extent only. -/
def Region.apply (x : Region r) (consumed : Array Write) : Except String (Array Word) := do
  unless consumed == x.writes do throw "interrupted or reordered ICH writes"
  let mut words := x.prior.extract 0 x.target.size
  for w in consumed do
    let pc := w.pc x.entry
    if pc == words.size then words := words.push w.word
    else if pc < words.size then words := words.set! pc w.word
    else throw "invalid ICH address"
  unless words == x.target do throw "incomplete ICH replacement"
  return words

structure Evidence (r : Rig) where
  board : BoardId r
  address : PhysicalAddress
  revision : Revision
  ich : Array Word
  icf : Word
  drained : Bool

private def inspect (p : Plan fab idle) (states : Snapshot r) (rows : List (Evidence r))
    (after : Bool) : Except String (PLift (rows.map (·.board) = fab.members)) := do
  let h ← if h : rows.map (·.board) = fab.members then pure (PLift.up h) else throw "wrong participants"
  for x in p.regions, e in rows do
    let i := x.board
    let u := states i
    unless i == e.board && e.address == x.address && e.revision == (if after then p.new else p.old) &&
        e.ich == (if after then x.target else x.prior) && e.icf == 0 && e.drained do
      throw "wrong installation readback"
    unless u.pc == x.resume && u.holdAt.isSome && u.rsm == 0 && u.stk == 0 &&
        !u.resumeMisaligned && !u.pendingResume && u.toCoreState.excClean && u.ext.deadline.isNone &&
        u.chiStaged.isNone && u.gloStaged.isNone && u.ext.cache.armed.isNone do
      throw "not quiescent at warm park"
    idle.auditAt i u
    for d in p.data do
      if d.placement.obj.owner != i then continue
      for (w,j) in d.words.toList.zipIdx do
        let actual := match d.placement.location with
          | .dch a => u.ext.cache.word (a/4+j)
          | .scp t => u.ext.scratch.getD (2*t+j) 0
        unless actual == w do throw "invalid installed data"

  return h

structure Staged (p : Plan fab idle) where
  private mk ::
  fleet : Snapshot r

def beginUpdate (p : Plan fab idle) (before : Snapshot r) (start : List (Evidence r)) :
    Except String (Staged p) := do
  discard (inspect p before start false)
  return ⟨before⟩

structure Ready (p : Plan fab idle) where
  private mk ::
  fleet : Snapshot r
  verified : List (Evidence r)
  complete : verified.map (·.board) = fab.members

/-- No admission capability is returned for any partial transaction.
    Recovery requires a fresh quiescent fleet and a complete re-audit. -/
def Staged.commit {p : Plan fab idle} (staged : Staged p) (after : Snapshot r) (readback : List (Evidence r))
    (consumed : List (Array Write)) : Except String (Ready p) := do
  let before := staged.fleet
  unless consumed.length == p.regions.length do throw "missing writes"
  for x in p.regions, writes in consumed do
    discard (x.apply writes)
    let a := before x.board
    let b := after x.board
    unless a.holdAt == b.holdAt && a.tcsMem == b.tcsMem && a.ext.scratch == b.ext.scratch &&
        a.ext.cache.words.toList == b.ext.cache.words.toList do throw "persistent state changed"
  let h ← inspect p after readback true
  return ⟨after,readback,h.down⟩

/-- Re-entry is available only after fleet-wide admission. -/
def Ready.resume {p : Plan fab idle} (accepted : Ready p) (i : BoardId r) (atTick : Nat) :
    Except String (Board r i) := do
  unless fab.participates i do throw "inactive board"
  let some u := resumeAt (accepted.fleet i) atTick | throw "early replacement release"
  return u

end CatSeq.Primary.Replacement
