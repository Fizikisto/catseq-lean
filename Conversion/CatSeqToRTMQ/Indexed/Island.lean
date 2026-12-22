import Conversion.CatSeqToRTMQ.Device.Resolution
import Scheduling.Timeline
import Conversion.CatSeqToRTMQ.Indexed.Output
import RTMQ.Dialect.Board.Merge
import RTMQ.Checker.IslandChecker

namespace CatSeq
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

/-- A masked edit becomes a full PDM word during physical resolution.
Keep even implicit sibling closures for a subsequent control join. -/
def RfUses.emitted (i : BoardId r) (u : RfUses r) : (k : BoardKind) → Site k → RfUses r
  | .rwg _, ⟨_,_,.peripheral (.pdmWrite w)⟩ =>
    (List.finRange 4).foldl (fun a p => a.gate i p (w &&& Source.portMask p == 0)) u
  | _,_ => u

namespace CompileM
attribute [local instance] lexOrd

private def stageId : (k : BoardKind) → IslandOp k → Option (Fin 128)
  | .rwg _, .peripheral (.rwgStage i _) => some i
  | _, _ => none

def projectSite (b : BoardDescriptor) (tick : Int) (ch : Nat) (op : IslandOp k) :=
  let role := match op with
    | .callIso fn .. => IssueKind.call fn
    | .peripheral .. => (stageId k op).elim .commit IssueKind.prepare
  TimedOp.project b ch tick role op

def lowerAnchor (a : Anchor) (shift : Nat) (label : String) : Except String CycleExpr :=
  let offset := a.b + shift
  if offset < 0 then
    .error (label ++ "negative normalized site")
  else .ok (.fixed offset.toNat)

/-- Physical effect time, relative to the epoch entry. The source
coordinate precedes both channel compensation and normalization. -/
theorem physical_time (m : RigidIsland r d) (i : BoardId r)
    (s : Site r.boards[i].kind) (j : d.Index) (a : Anchor)
    (shift entry : Nat) (lead : Int)
    (normalized : lowerAnchor ⟨a.b - lead⟩ shift label = .ok s.desired)
    (placed : IslandScheduler.localIssue m i s = some x) :
    (↑(entry + x.eval j + r.boards[i].trigSkew +
      r.boards[i].outputDelay s.channel) : Int) + lead =
      ↑(entry + m.lead + shift) + a.b := by
  have eq := IslandScheduler.compensation m i s placed j
  unfold lowerAnchor at normalized
  dsimp only at normalized
  split at normalized
  · contradiction
  have e := Except.ok.inj normalized
  rw [← e] at eq
  simp only [Scheduling.CycleExpr.fixed,Scheduling.CycleExpr.eval,Nat.zero_mul,Nat.zero_add] at eq ⊢
  omega

def pendingRow (board : BoardDescriptor) (effects : Nat → List (Fin 128)) :
    (k : BoardKind) → Pending k → Except String (Device.Row Anchor (Pending k) k)
  | k, x => do
    let make (op : IslandOp k) (mask : Word) : Device.Row Anchor (Pending k) k :=
      let kind := (projectSite board x.due.b x.channel op).kind
      {timed := TimedOp.project board x.channel x.due kind op
       attachments := [x], present := by simp
       label := x.label, authorized := x.authorized, pdmInput := x.pdmInput
       boundary := x.boundary, pdmMask := mask, parked := x.parked
       invalidates := match op with | .callIso id .. => effects id | _ => []}
    let mut row := make x.op 0
    if let some idx := stageId _ x.op then
      let some mode := x.mode | throw "missing RWG stage facts"
      row := {row with stages := [(idx,SbgLatch.ofMode mode)]}
    match k,x.op with
    | .rwg _, .peripheral (.pdmWrite _) =>
      let mask : Word := 7 <<< (4 * x.channel)
      return {row with pdmMask := mask}
    | _,_ => return row

def resolveSites (i : BoardId r) (s : SeqState r) (shift : Nat) :
    Except String (List (Site r.boards[i].kind) × PdmNeeds) := do
  let clock := Device.Clock.concrete (fun t delay => {t with b := t.b - delay}) Anchor.b
  let sh := s.islandEntryShadow
  let (pdm,unknown) := sh.pdmBits i
  -- Preserve full-word ownership across cuts even when the shadow lists only edited ports.
  let written := sh.written s.pdmWrittenBoards i
  let mut buffers : Std.TreeMap (Fin 128) SbgBuffer := {}
  for (e,w) in sh.toList do
    if let .generator b idx := e then
      if b == i then
        buffers := buffers.insert idx {active := w.sbg.latch}
  let entry : Device.State := {pdm,unknown,written,buffers,servo := sh.servoInputs i}
  let invalidates (id : Nat) := (s.effects i id).filterMap fun
    | .generator b idx => if b == i then some idx else none
    | _ => none
  let rows ← (s.sites i).reverse.mapM (pendingRow r.boards[i] invalidates _)
  let result ← Device.resolve i clock entry rows (fun p => s.rf.resident.contains (.rwgPdm i p))
  let expected := s.pdm i
  if !rows.isEmpty && result.exit.unknown == 0 && expected.2 == 0 && result.exit.pdm != expected.1 then
    throw "reordered PDM switches"
  -- Only the resolved physical order may justify the next island's
  -- entry. The logical CALL boundary can refer to a different anchor.
  unless result.exit.latchesCovered s.shadow i do
    throw "reordered RWG phase reset"
  if r.boards[i].kind == .rsp && result.exit.servo != s.shadow.servoInputs i then
    throw "reordered Servo writes"
  let sites ← result.rows.mapM fun x => do
    return (⟨← lowerAnchor x.timed.desired shift x.label,x.timed.channel,x.timed.payload⟩ : Site _)
  return (sites,result.exit.needs)

/-- Resolve actual pending sites, preserving their grouped contributions
through normalization. All selected input effects with strictly increasing
issue times survive in the same order, including across unrelated ties. -/
theorem resolveSites_trace {r : Rig} {i : BoardId r} {s : SeqState r} {shift sites needs}
    (ok : resolveSites i s shift = .ok (sites,needs)) :
    let c := Device.Clock.concrete (fun t delay => {t with b := t.b - delay}) Anchor.b
    ∃ f raw entry, ∃ a : Device.Resolved i c (fun p => s.rf.resident.contains (.rwgPdm i p)) entry raw,
      (s.sites i).reverse.mapM (pendingRow r.boards[i] f _) = .ok raw ∧
      (a.rows.mapM fun x => do
        return (⟨← lowerAnchor x.timed.desired shift x.label,x.timed.channel,x.timed.payload⟩ : Site _)) =
        .ok sites ∧
      a.exit.needs = needs ∧
      a.rows.flatMap (Device.Row.effects c Anchor.b) =
        (Device.inputOrder c raw).flatMap (Device.Row.effects c Anchor.b) ∧
      ∀ select : Pending r.boards[i].kind → List (Pending r.boards[i].kind),
        (raw.flatMap (Device.Row.observe c Anchor.b select)).Pairwise (fun x y => x.1 < y.1) →
        a.rows.flatMap (Device.Row.observe c Anchor.b select) =
          raw.flatMap (Device.Row.observe c Anchor.b select) := by
  -- Keep buffer construction and the CALL clobber map abstract. Only
  -- the resolver and normalization consume the ordered rows.
  delta resolveSites at ok
  dsimp only at ok
  generalize hbuf : forIn (m := Except String) s.islandEntryShadow.toList
    ({} : Std.TreeMap (Fin 128) SbgBuffer) _ = prepared at ok
  clear hbuf
  generalize convert : pendingRow r.boards[i] _ r.boards[i].kind = resolve at ok
  simp only [bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i inputs hi
  rw [← convert] at hi
  split at ok <;> try contradiction
  rename_i result hr
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i placed hs
  cases ok
  refine ⟨_,inputs,_,result,hi,hs,rfl,?_,?_⟩
  · exact result.trace _ (fun _ _ h g => Int.le_antisymm (of_decide_eq_true h) (of_decide_eq_true g))
  · exact result.selected _ (fun _ _ h => of_decide_eq_true h)

def reserve (i : BoardId rig) (duration : CycleExpr) (b : TimedOp.Span)
    (row : Site rig.boards[i].kind) : Except String TimedOp.Span := do
  let event := projectSite rig.boards[i] (row.desired.b) row.channel row.op
  let cost : TimedOp.Budget ← match row.op with
    | .callIso _ args _ => pure ⟨CallABI.literalCycles args.length,1,0⟩
    | .peripheral op => TimedOp.Budget.board event.kind op
  return b.add duration.b ⟨cost,event.issue,row.desired.b⟩

def layout (i : BoardId rig) (rows : List (Site rig.boards[i].kind))
    (duration : CycleExpr) : Except String (Nat × Nat) := do
  let sorted := Scheduling.Placement.byDeadline (fun row => row.desired.b) rows
  let b ← sorted.foldlM (reserve i duration) {}
  return (b.lead,b.tail)

def checkClosed (s : SeqState rig) : Except String Unit := do
  if let some log := s.feedback then
    unless s.epoch == 0 do throw "feedback task must end in its original island"
    for i in List.finRange rig.boards.size do
      for ch in List.finRange 2 do
        if (log.find? fun x => x.board == i.val && x.lane == ch).any (·.edge == some .reconnect) then
          throw s!"RSP {ch}: missing feedback enable"
  for (e, w) in s.shadow.toList do
    if let .generator i idx := e then
      if w.sbg.staged.isSome || w.sbg.active.tone.any (·.2.segment?.isSome) then
        let context := s.label ++ String.join ((s.sites i).map Pending.label).eraseDups
        let problem := if w.sbg.staged.isSome then "uncommitted RWG stage" else "unstopped RWG ramp"
        throw (context ++ s!"{problem} on SBG {idx}")

def startShift (s : SeqState rig) : Nat :=
  let first := (List.finRange rig.boards.size).foldl (fun acc i =>
    (s.sites i).foldl (fun n p => max n (-p.due.b).toNat) acc) 0
  s.grids.foldl (fun n g => max n (-g.1.b).toNat) first

/-- Only the immediately preceding cut owns the next island's pre-roll.
The fabric-specific clock is resolved at link time. -/
def reserveOrigin (origin : Nat) : List (RTProgram rig pointDomain) → List (RTProgram rig pointDomain)
  | .waitExtTrigger cfg :: xs =>
    let deadline := cfg.deadline.map fun d => {d with available := d.available - origin}
    .waitExtTrigger {cfg with deadline} :: xs
  | xs => xs

def flushIsland : CompileM rig Unit := do
  let s ← get
  require (!s.rigid) "elastic control in rigid window"
  let ids := List.finRange rig.boards.size
  liftM (checkClosed s)
  modify fun t => {t with stageOrigin := {}, epoch := t.epoch + 1}
  if s.cursor == {} && ids.all (fun i => (s.sites i).isEmpty) then return ()
  let shift := startShift s
  let duration ← liftM (lowerAnchor s.cursor shift s.cursorLabel)
  let mut placed : (i : BoardId rig) → List (Site rig.boards[i].kind) × PdmNeeds := fun _ => ([],{})
  let mut lead := 0
  let mut tail := 0
  for i in ids do
    let rows ← liftM (resolveSites i s shift)
    let context := String.join ((s.sites i).map Pending.label).eraseDups
    let (l, t) ← liftM ((layout i rows.1 duration).mapError (context ++ ·))
    placed := fun j => if h : i = j then h ▸ rows else placed j
    lead := max lead l
    tail := max tail t
  let grids ← s.grids.mapM fun (a,g) => do return {g with issue := ← liftM (lowerAnchor a shift s.label)}
  for g in grids do
    tail := max tail (g.issue.b + g.duration - duration.b)
  -- Source checks finish here. Retain label lookup for the placement
  -- consumer without capturing the environment or the preceding islands.
  let pending := s.sites
  let offset := shift
  let origin (i : BoardId rig) (time : CycleExpr) :=
    ((pending i).find? fun x =>
      x.due.b + (offset : Int) == (time.b : Int)).map Pending.label
  let m : RigidIsland rig pointDomain := ⟨lead,duration,tail,fun i => (placed i).1,grids,origin⟩
  let switched := s.writes.toList.filterMap fun (e, _) => match e with
    | .rwgPdm i _ => some i
    | _ => none
  let uses := ids.foldl (fun u i => (m.sites i).foldl (fun acc row => acc.emitted i _ row) (u.depend i (placed i).2)) s.rf.uses
  set {s with
    rf.uses := uses
    feedbackOrigin := shift + lead
    pdmWrittenBoards := (switched ++ s.pdmWrittenBoards).eraseDups,
    stageOrigin := {}
    epoch := s.epoch + 1
    islandEntryShadow := s.shadow
    sites := fun _ => []
    grids := []
    cursor := {}
    latest := {}
    writes := {}
    pdmReads := {}
    nodes := .island m :: reserveOrigin (lead + shift) s.nodes}

end CompileM

end CatSeq
