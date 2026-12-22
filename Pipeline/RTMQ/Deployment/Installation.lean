import Pipeline.RTMQ.Deployment.Compile
import Pipeline.RTMQ.Installation.Admission

namespace CatSeq.DeploymentPlan
open RTMQ RTMQ.Spec RTMQ.IR Lean

variable {r : Rig} {p : DeploymentPlan r}

structure Images (p : DeploymentPlan r) where
  private mk ::
  primary : List (BoardId r × Array Word)
  channels : List (Channel r)
  receivers : Option (Install.Package r)
  identity : String
  members : primary.map Prod.fst = p.primary.members

private def wireId (c : Channel r) : Json :=
  let l := c.receiver.table.link
  let pin (i : TrigIn r) := match i.source with
    | .gpio n _ => n
    | _ => gpioPinCount r.boards[i.board].kind
  let a := c.calibration
  Json.mkObj [
    ("pins",toJson [l.clock.pin.board.val,l.clock.pin.index,l.data.pin.index,
      l.target.val,pin l.clockIn,pin l.dataIn]),
    ("bounds",toJson [a.earliest,a.latest,a.sampleEarly,a.sampleLate,a.allowEarly,a.allowLate]),
    ("armed",toJson c.receiver.armedPc),
    ("commands",toJson (c.receiver.times.map fun t =>
      (t.call.origin,t.call.duration,t.call.completion,t.phase,t.reentry,t.ready)))]

private def bindImages (p : DeploymentPlan r) (main : List (BoardId r × Array Word))
    (ordered : main.map Prod.fst = p.primary.members)
    (channels : List (Channel r)) (sections : List (Install.Section r)) :
    Except String (Images p) := do
  let receivers ← if channels.isEmpty then do
      unless sections.isEmpty do throw "orphan receiver data"
      pure none
    else some <$> Install.link p.addresses (channels.map (·.receiver.entry)) sections
  let inventory := (List.finRange r.boards.size).map fun i =>
    let a := p.addresses.resolve i
    (i.val,a.space,a.node.val)
  let control := match p.primary with
    | .single _ => Json.null
    | .coordinated f => toJson (f.destination.val,f.tag.val,f.pulsePin.val,
        f.receivers.map fun (i,b) => (i.val,b.link == SyncLink.rtlink,b.transit,b.release,
          b.receiverLag,b.senderLead,b.budget.initialBudget,b.budget.steadyBudget))
  let identity := Install.digest (Json.mkObj [
    ("format",toJson "catseq.deployment.v1"),("addresses",toJson inventory),
    ("fabric",control),("links",toJson (channels.map wireId)),
    ("primary",toJson (main.map fun (i,w) => (i.val,Artifact.sha256Hex w))),
    ("receivers",toJson (receivers.map fun q => (q.identity,Install.inputDigest q.sections)))])
  return ⟨main,channels,receivers,identity,ordered⟩

def Standalone.bind (a : Standalone p α) (sections : List (Install.Section r)) :
    Except String (Images p) :=
  bindImages p (p.primary.members.attach.map fun i => (i.val,a.primary.image i))
    (by simp [Function.comp_def]) a.channels sections

/-- The physical inventory includes inactive nodes on a broadcast bus.
Changing it invalidates the Controller's isolation check. -/
def Registered.bind {idle : IdleInvariant r} (reg : Registered p idle)
    (resident : Primary.Resident p.primary idle) (sections : List (Install.Section r)) :
    Except String (Images p) := do
  unless (List.finRange r.boards.size).all (fun i =>
      resident.addresses.resolve i == p.addresses.resolve i) do
    throw "Controller address map mismatch"
  match ok : resident.link (some reg.package) with
  | .error e => throw e
  | .ok rows =>
    bindImages p (rows.toList.map fun (i,im) => (i,im.words))
      (by rw [List.map_map]; exact Primary.Resident.linked_members ok) reg.channels sections

/-- Transport-authenticated snapshot at a quiescent installation boundary.
    Idle on the primary and exclusive ownership are external premises. -/
structure Readback (r : Rig) where
  board : BoardId r
  address : PhysicalAddress
  generation : Nat
  deployment : String
  words : Array Word
  armed : Option (NodeState Spec.Flex.Ext)

private def armedInputs (link : CommandLink r) (g : Gpio) : Bool := Id.run do
  let .gpio clk _ := link.clockIn.source | return false
  let .gpio data _ := link.dataIn.source | return false
  let active : Word := 1 <<< clk
  let both := active ||| ((1 : Word) <<< data)
  return g.dio[0] &&& both == both && g.dio[1] &&& both == 0 &&
    g.dio[2].getLsbD clk && !g.dio[3].getLsbD clk && g.ttl &&& g.dio[0] == active

private def Images.matchesBoard (a : Images p) (row : Readback r) : Bool := Id.run do
  if let some words := a.primary.lookup row.board then
    return row.armed.isNone && words == row.words
  let some ch := a.channels.find? (·.receiver.entry.board == row.board) | return false
  let some pkg := a.receivers | return false
  let some u := row.armed | return false
  let board := u.ext.node.board
  return row.words == ch.receiver.entry.image.words && u.holdAt.isSome &&
    u.pc == ch.receiver.armedPc && u.rsm == 0x80 && u.stk == 0 &&
    !u.pendingResume && !u.resumeMisaligned && u.toCoreState.excClean && u.ext.node.deadline.isNone &&
    u.lastIchPc < RTMQ.Spec.Flex.ichLimit && board.tags.isEmpty &&
    board.spi.all (·.active.isNone) && armedInputs ch.receiver.table.link board.gpio &&
    r.boards[row.board].kind == .flex board.caps &&
    pkg.sections.all (fun part => part.placement.obj.owner != row.board || part.matchesState (.flex u))

def Images.accepts (a : Images p) (generation : Nat) (row : Readback r) : Bool :=
  row.generation == generation && row.deployment == a.identity &&
    row.address == p.addresses.resolve row.board && a.matchesBoard row

structure Admitted (a : Images p) (generation : Nat) where
  private mk ::
  observed : List (Readback r)
  checked : ∀ row ∈ observed, a.accepts generation row = true
  complete : observed.map (·.board) = p.primary.members ++ a.channels.map (·.receiver.entry.board)

/-- Verify actual installed words and data, even when a previous application
    left a compatible receiver in place. No reinstall or code renumbering. -/
def Images.admit (a : Images p) (generation : Nat) (rows : List (Readback r)) :
    Except String (Admitted a generation) := do
  let expected := p.primary.members ++ a.channels.map (·.receiver.entry.board)
  if h : rows.map (·.board) = expected then
    if ok : rows.all (a.accepts generation) then
      return ⟨rows,List.all_eq_true.mp ok,h⟩
    throw "stale, mismatched or unarmed deployment"
  throw "incomplete or reordered deployment evidence"

theorem Images.accepted_fields {a : Images p} {g} {row : Readback r} (h : a.accepts g row) :
    row.generation = g ∧ row.deployment = a.identity ∧
    row.address = p.addresses.resolve row.board ∧
    match a.primary.lookup row.board with
    | some words => words = row.words ∧ row.armed = none
    | none => ∃ ch ∈ a.channels, ch.receiver.entry.board = row.board ∧
      row.words = ch.receiver.entry.image.words ∧
      ∃ u, row.armed = some u ∧ u.rsm = 0x80 ∧ u.ext.node.deadline = none ∧
        u.lastIchPc < RTMQ.Spec.Flex.ichLimit := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hg,hd⟩,ha⟩,h⟩ := h
  refine ⟨hg,hd,ha,?_⟩
  cases hw : a.primary.lookup row.board with
  | some w =>
    simp [matchesBoard,hw] at h
    exact ⟨h.2,h.1⟩
  | none =>
    cases hc : a.channels.find? (·.receiver.entry.board == row.board) with
    | none => simp [matchesBoard,hw,hc] at h
    | some c =>
      cases hp : a.receivers with
      | none => simp [matchesBoard,hw,hc,hp] at h
      | some pkg =>
        cases hu : row.armed with
        | none => simp [matchesBoard,hw,hc,hp,hu] at h
        | some u =>
          simp [matchesBoard,hw,hc,hp,hu] at h
          refine ⟨c,List.mem_of_find?_eq_some hc,?_,?_,u,rfl,?_,?_,?_⟩
          · simpa using List.find?_some hc
          all_goals simp_all

end CatSeq.DeploymentPlan
