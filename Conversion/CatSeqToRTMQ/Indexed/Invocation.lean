import Conversion.CatSeqToRTMQ.Device.WidthCall
import Conversion.CatSeqToRTMQ.Indexed.Core
import Conversion.CatSeqToRTMQ.Indexed.CallContract
import Conversion.CatSeqToRTMQ.Func.RTProjection
import RTMQ.Conversion.FuncToMachine.PeriodicPlacement

namespace CatSeq
open RTMQ
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

namespace RTDefinition
open Placement

private structure GateInputs where
  assigned : Word := 0
  needed : Word := 0
  hot : Word := 0

private def gateInputs (p : CallRegions r) (i : BoardId r) : GateInputs := Id.run do
  let scan (t : RegionRows r) (start : GateInputs) := (boardEvents t i).foldl (init := start) fun s event =>
    let a := event.payload
    match a.rf with
    | none => s
    | some c =>
      let bits := Source.portMask c.port
      if a.tone.isSome then
        -- A static preset neither reads nor modifies PDM. Ramps and
        -- protected carriers need a proven open port on every path.
        if c.safety == .muteOnStop && !(a.command matches
            .rf _ (.ramp ..) | .rf _ (.rampFtw ..)) then s else
        let needed := bits &&& ~~~s.assigned
        {s with needed := s.needed ||| needed, hot := s.hot ||| needed}
      else
        let reads := if a.command matches .rf _ (.gate _ .closed) then 0x7777 else 0x7777 &&& ~~~bits
        {s with needed := s.needed ||| (reads &&& ~~~s.assigned), assigned := s.assigned ||| bits}
  let mut entry : GateInputs := {}
  if let some b := p.branch then
    let head := scan b.head entry
    let y := scan b.yes head
    let n := scan b.no head
    entry := ⟨y.assigned &&& n.assigned,y.needed ||| n.needed,y.hot ||| n.hot⟩
  return scan p.toRegionRows entry

private def checkAmplitude (i : BoardId r) (bounds : List (Fin 128 × Nat)) : CompileM r Unit := do
  let floors := (← get).rf.floors
  for (sbg,bound) in bounds do
    if (floors.lookup (.generator i sbg)).any (bound < ·) then
      throw "subroutine violates protected tone amplitude"

private def regionStarts (code : FuncCode k) (leaf : Bool) : Except String (Array Nat) :=
  match code.diamond? with
  | none => pure #[CallABI.entry leaf]
  | some diamond => do
    let block (n : Nat) (taken : Bool) : Option Nat := do
      let b ← diamond.blocks[n]?
      return b.elapsed taken
    let some starts := (do
      let y := CallABI.entry false + (← block 1 true) + (← block 3 true)
      let n := CallABI.entry false + (← block 1 false) + (← block 2 false)
      return #[CallABI.entry false,y,n,y+(← block 4 true)] : Option (Array Nat)) | throw "invalid diamond"
    pure starts

private def specialize (defn : RTDefinition r) (out : List RtExpr)
    (events : List (Nat × RtAction r)) (periods : Option Series)
    (publish : PlacedFamily (fun i : BoardId r => r.boards[i].kind) →
      (BoardId r → FunctionOperands) → (BoardId r → Word) → CompileM r (Family r)) :
    CompileM r (Family r) := do
  -- Derive both the entry obligations and the charged jobs from exactly
  -- the same ordered occurrences, including cross-period issue skew.
  let p := periods.elim defn.regions (fun s => s.rows defn.regions)
  let reads (i : BoardId r) := (gateInputs p i).needed
  let boards := (events.map (·.2.board)).eraseDups
  let state ← get
  let shadow (i : BoardId r) : FunctionOperands :=
    let hot := (gateInputs p i).hot
    let (pdm,unknown) := state.pdm i
    let device : Device.State := {
      pdm := pdm &&& ~~~hot, unknown := unknown &&& ~~~hot, written := 0x7777
      servo := state.shadow.servoInputs i}
    {device
     protectedPorts := (List.finRange 4).filter (fun port => state.rf.resident.contains (.rwgPdm i port))}
  let key := FamilyKey.wired defn.name defn.arity out defn.regions (boards.map fun i =>
    let entry := shadow i
    let mask := reads i
    ⟨i,entry.device.pdm &&& mask,entry.device.unknown &&& mask,entry.protectedPorts,
      entry.device.servo.map (·.map fun lane => {lane with parallelData := 0, muaHeld := 0})⟩) (periods.map fun s => (s.trips,s.ticks))
  if events.any (fun row => row.2.command matches .feedback ..) && state.feedback.isNone then
    throw "feedback CALL requires a checked RSP task"
  if let some f := state.families.lookup key then
    for member in f.members do checkAmplitude member.handle.board member.ampBounds
    return f
  let form := periods.elim ProviderEntry.ordinary ProviderEntry.counted
  let placed ← liftM (PreparedSlice.place (kind := fun i : BoardId r => r.boards[i].kind) form p out
    (boards.map fun i => ⟨i,.port i (shadow i)⟩) state.feedback.isSome)
  let family ← publish placed shadow reads
  modify fun s => {s with families := (key,family) :: s.families}
  return family

private def requests (p : CallRegions r) (i : BoardId r) (series : Option Series) :
    List Servo.Request := Id.run do
  let body := (boardEvents p.toRegionRows i).filterMap fun event =>
    match event.payload.command with
    | .feedback c edge => some (event.desired,c.channel,edge)
    | _ => none
  if body.isEmpty then return []
  let n := series.elim 1 (·.trips)
  let period := series.elim p.endTick (·.ticks)
  return (List.range n).flatMap fun j => body.map fun (t,lane,edge) =>
    ⟨t - ((n-j)*period : Nat),lane,edge⟩

/-- The only backedge producer consumes already placed members. Its
stationarity check sees the instructions and slack of the entire family. -/
private def registerCounted (defn : RTDefinition r) (series : Series)
    (placed : PlacedFamily (fun i : BoardId r => r.boards[i].kind))
    (entry : BoardId r → FunctionOperands) (reads : BoardId r → Word) : CompileM r (Family r) := do
  let n := series.trips
  let ticks := series.ticks
  let slices := placed.slices
  let some first := slices.head? | throw "empty periodic output sequence"
  let some bound := first.2.regions[0]? | throw "missing periodic region"
  let lead := bound.lead
  let finish := bound.finish
  -- Place the call inside the common idle prefix and return in the idle
  -- suffix. Leave the logical boundary issue slot available to the caller.
  let mut front := placed.origin + 1
  let mut back := finish - (lead + series.copies*ticks) + ptrJumpCycles
  let mut measured : List ((i : BoardId r) × (sl : Slice r.boards[i].kind) × PeriodicPlacement.Measured sl.fn) := []
  for ⟨i,sl⟩ in slices do
    let m ← liftM (PeriodicPlacement.measure sl.fn)
    measured := ⟨i,sl,m⟩ :: measured
    let (pre,post) := m.boundarySlack finish
    front := min front pre
    back := min back post
  let mut members := []
  let mut common := none
  for ⟨i,sl,m⟩ in measured.reverse do
    let some reg := sl.regions[0]? | throw "missing periodic region"
    let fn ← liftM (PeriodicPlacement.foldPeriods m n ticks lead reg.finish front back)
    checkAmplitude i sl.ampBounds
    let h ← CompileM.defSubroutine i fn
    let some cost := (← h.service).signature.roundtripCycles? | throw "uncertified counted loop"
    unless common.all (· == cost) do throw "counted member durations differ"
    common := some cost
    let edges := (reg.edges.filter fun (t,_) => t < lead+ticks).map fun (t,delay) => (PeriodicCode.firstIssue+t-front,delay)
    let origin := entry i
    members := ⟨h,[],#[{reg with edges}],sl.ampBounds,(origin.device.pdm,origin.device.unknown),
      reads i,cost,requests defn.regions i (some series)⟩ :: members
  if members.isEmpty then throw "empty periodic output sequence"
  let sourceOrigin := (placed.origin : Int) - front
  return ⟨defn.name,0,members,none,sourceOrigin,n*ticks,#[sourceOrigin],n-1,ticks⟩

private def registerWired (defn : RTDefinition r) (periods : Option Series := none) :
    CompileM r (Family r) := do
  let p := defn.regions
  let out := defn.outputs
  let regions := allRegions p
  let events := regions.flatMap RegionRows.selected
  if let some series := periods then
    if events.isEmpty then throw "empty periodic output sequence"
    unless series.ticks > 0 && series.trips > 0 && series.trips < 2^32 &&
        p.endTick ≤ series.ticks && p.branch.isNone && out.isEmpty && defn.arity == 0 do
      throw "expected a positive period and a straight static output loop"
    unless events.all (fun (t,a) => t < series.ticks && a.deps.isEmpty && !a.gpioRead) do
      throw "periodic output must have static operands and issue strictly inside its period"
  specialize defn out events periods fun placed shadow reads => do
  if let some series := periods then
    if series.trips > 2 then return ← registerCounted defn series placed shadow reads
  let mut members : List (Member r) := []
  let mut duration := none
  let mut origins := none
  for ⟨i,slice⟩ in placed.slices do
    checkAmplitude i slice.ampBounds
    let handle ← CompileM.defSubroutine i slice.fn
    let code ← CompileM.registeredCode i handle.id
    let some cost := code.roundtripCycles? | throw "nonisochronous runtime function"
    if duration.any (· != cost) then throw "projected round trips differ"
    duration := some cost
    let starts ← liftM (regionStarts code slice.fn.leaf)
    unless starts == placed.starts && starts.size == slice.regions.size do throw "inconsistent CALL region count"
    let timed := starts.zip slice.regions
    let epochs := timed.map fun row => row.1 + row.2.lead
    if origins.any (· != epochs) then throw "source grid origins differ across members"
    origins := some epochs
    let regions := timed.map fun row =>
      {row.2 with edges := row.2.edges.map (fun (t,delay) => (row.1 + t,delay))}
    members := members ++ [⟨handle,slice.args,regions,slice.ampBounds,((shadow i).device.pdm,(shadow i).device.unknown),reads i,cost,requests p i periods⟩]
  let some epochs := origins | throw "empty projected family"
  unless epochs.size == regions.length do throw "inconsistent source region count"
  let origin := placed.origin
  for ((reg,epoch),base) in (regions.zip epochs.toList).zip placed.anchors.toList do
    unless reg.selected.isEmpty || epoch == origin + base do
      throw "source deadlines straddle branch control"
  let family : Family r := ⟨defn.name,defn.arity,members,p.branch.map BranchRegions.condition,origin,
    periods.elim p.endTick (fun s => s.trips*s.ticks),epochs.map Int.ofNat,0,0⟩
  return family

inductive Target (source : Rig) where
  | wired
  | onBoard {rig : Rig} (board : BoardId rig)

def Target.rig : Target source → Rig
  | .wired => source
  | @Target.onBoard _ rig _ => rig

private def registerPure (defn : RTDefinition source) (i : BoardId r) : CompileM r (Family r) := do
  let out := defn.outputs
  let p := defn.regions
  let regions := allRegions p
  unless regions.all (·.events.isEmpty) do throw "peripheral definition requires a rig"
  let key := FamilyKey.compute defn.name defn.arity out i (regions.map (·.endTick)) (p.branch.map (·.condition))
  if let some family := (← get).families.lookup key then return family
  let slice ← liftM (defn.compilePure r.boards[i].kind)
  let handle ← CompileM.defSubroutine i slice.fn
  let some cost := (← handle.service).signature.roundtripCycles?
    | throw "pure function lacks a rigid call contract"
  let starts ← liftM (regionStarts (← CompileM.registeredCode i handle.id) slice.fn.leaf)
  unless starts.size == slice.regions.size do throw "inconsistent CALL region count"
  let member : Member r := ⟨handle,slice.args,slice.regions,[],(0,0),0,cost,[]⟩
  let family : Family r := ⟨defn.name,defn.arity,[member],p.branch.map BranchRegions.condition,
    CallABI.entry slice.fn.leaf,p.endTick,starts.map Int.ofNat,0,0⟩
  modify fun s => {s with families := (key,family) :: s.families}
  return family

/-- Wiring selects the participants. A pure definition can run on any explicit
    destination, or on the configured master of its inventory. -/
private def register (defn : RTDefinition source) (target : Target source := .wired) :
    CompileM target.rig (Family target.rig) :=
  match target with
  | .onBoard i => registerPure defn i
  | .wired => do
    let p := defn.regions
    let events := (allRegions p).flatMap RegionRows.selected
    if !events.isEmpty then return ← registerWired defn
    if let some i := (← get).master then return ← registerPure defn i
    if h : source.boards.size = 1 then return ← registerPure (r := source) defn ⟨0,by omega⟩
    throw "select an execution board for this pure function"

/-- Obtain projected bodies and input contracts without installing functions in the caller.
    Used by lower-level kernels that transform the body before linking. -/
private def projectedBodies (defn : RTDefinition r) :
    CompileM r (List ((i : BoardId r) × RTFunc r.boards[i].kind × (Word × Word))) := fun s => do
  let (family,projected) ← (defn.register .wired).run s
  let bodies ← family.members.mapM fun m => do
    let i := m.handle.board
    let some body := (projected.env i).functions[m.handle.id]? | throw "missing projected function"
    pure ⟨i,body,(m.readMask,m.entryPdm.1)⟩
  return (bodies,s)

def acceptsPdm (mask expected word unknown : Word) : Bool :=
  (unknown &&& mask) == 0 && ((word ^^^ expected) &&& mask) == 0

private def issueFamily (f : Family r) (input : Source.CallPlan.Projected r)
    (args : List Word := []) : CompileM r Unit := do
  unless args.length == f.arity.val do throw "wrong realtime argument count"
  let some first := f.members.head? | throw "empty realtime family"
  let abi := Source.CallPlan.projected input f
    (f.members.flatMap (·.handle.clobbers)) f.sourceOriginFromCall first.duration
  unless (f.sourceDuration : Int) == input.summary.duration.cycles do
    throw "projected CALL disagrees with source duration"
  -- Check entry obligations on every path, independently of the current
  -- assignment. A concrete predicate is used only for replay observations.
  for m in abi.entry.members do
    let paths := if abi.entry.condition.isSome then [[0,1,3],[0,2,3]] else [[0]]
    for rows in paths do
      let mut sampling : Vector (Option Bool) 2 := .replicate 2 none
      for j in rows do
        let some region := m.regions[j]? | throw "missing source region"
        for (ch,action) in region.gates do
          let active : Bool ← match sampling[ch] with
            | some v => pure v
            | none => do
              let w ← CompileM.wire (.servo m.handle.board ch)
              liftM (Servo.sampling (w.servo.map (·.lane)))
          let next ← liftM ((action.transition active).mapError (fun e => s!"servo {ch}: {e} at CALL"))
          sampling := sampling.set ch (some next)
  let taken ← match abi.entry.condition with
    | none => pure false
    | some e => do
      let some w := e.eval (fun i => args[i]?) | throw "no deterministic rigid branch input"
      pure (w != 0)
  let mut edges := []
  for m in abi.entry.members do
    let rows := if abi.entry.condition.isSome then [0,if taken then 1 else 2,3] else [0]
    for j in rows do
      let some region := m.regions[j]? | throw "missing source region"
      for (t,delay) in region.edges do edges := ⟨m.handle.board,t,delay⟩ :: edges
  let source ← CompileM.currentAnchor
  let anchor := {source with b := source.b - abi.timing.origin}
  let finish := {source with b := source.b + abi.timing.duration}
  let grid : CallGrid r := {
    issue := .fixed 0, duration := abi.timing.completion, members := abi.entry.members.map (fun m => (m.handle.board,m.handle.id))
    events := edges, extraPeriods := abi.entry.extraPeriods, period := abi.entry.period, pdmInput := fun i =>
      (abi.entry.members.find? (·.handle.board == i)).elim (0,0) (fun m => (m.readMask,m.entryPdm.1))}
  modify fun s => {s with grids := (anchor,grid) :: s.grids}
  let actions : List (CompileM r Unit) := (abi.entry.members.map (fun m => do
    let i := m.handle.board
    let (word,unknown) := (← get).pdm i
    unless acceptsPdm m.readMask m.entryPdm.1 word unknown do
      throw "RF gate state changed since registration"
    let ports := (List.finRange 4).filter (fun p => (m.readMask &&& (Source.portMask p)) != 0)
    modify fun s => {s with pdmReads := ports.foldl (fun reads p => reads.insert (.rwgPdm i p) ()) s.pdmReads}
    let calib := r.boards[i].issueDelay 0
    checkAmplitude i m.ampBounds
    modify fun s => {s with cursor := {anchor with b := anchor.b + calib}}
    let values ← m.args.mapM fun n => do
      let some v := args[n.val]? | throw "undefined projected argument"
      pure v
    CompileM.runLocalSubroutine m.handle values (m.readMask,m.entryPdm.1) (some (⟨m,rfl⟩,finish))))
  CompileM.parallelActions actions

end RTDefinition

/-- Explicit location for a typed pure callable. The target is fixed when
constructing the program and never supplied by an input slot. -/
private def callOn (board : BoardId r) (c : Source.Request ⟨#[]⟩ ps ts)
    (site : (Source.Invocation.compute (Γ := Source.arguments []) board c).Checked) :
    CompileM r Unit := do
  let p ← liftM c.callee.project
  let family ← RTDefinition.register p.definition (.onBoard board)
  RTDefinition.issueFamily family (Source.CallPlan.compute site) (← liftM (c.words p.passes))

def Source.Callable.projectedBodies (c : Source.Callable r ps ts) :
    CompileM r (List ((i : BoardId r) × RTFunc r.boards[i].kind × (Word × Word))) := fun s => do
  let prepared ← (CompileM.protectRf (.function c)).run s
  let result ← prepared.1.definition.projectedBodies.run prepared.2
  return (result.1,s)

theorem Source.Callable.extraction_preserves {c : Source.Callable r ps ts}
    {before after : SeqState r} {bodies}
    (ok : c.projectedBodies.run before = .ok (bodies,after)) : after = before := by
  simp only [projectedBodies, StateT.run, bind, Except.bind, pure, Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  rfl

end CatSeq

namespace CatSeq.Source
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template

variable {r : Rig}

private def checkBoard (plan : CallRegions r) (origin : Int) (count : Nat) (m : RTDefinition.Member r) :
    CompileM r (BoardContract r plan origin) := do
  let service ← m.handle.service
  let sig := service.signature
  if inputs : sig.inputs.val = m.args.length then
    if cost : sig.roundtripCycles? = some m.duration then
      if aligned : (RTDefinition.allRegions plan).map (RTDefinition.sourceIssues m.handle.board) =
          m.regions.toList.map (issued origin) then
        let some regs := service.locals | throw "unallocatable local"
        unless sig.outputs.val == count do throw "wrong result ABI"
        return BoardContract.mk (plan := plan) (origin := origin) m sig inputs cost regs aligned
      else throw s!"board {m.handle.board.val}: CALL region does not match calibrated source deadlines"
    else throw "wrong CALL occupancy"
  else throw "wrong projected arity"

/-- Installation sees the full signature and all paths, but no arguments. -/
def Callable.install (c : Callable r ps ts) : CompileM r (Contract r) := do
  let p ← CompileM.protectRf (.function c)
  let plan := p.definition.regions
  let family ← p.definition.register
  let boards ← family.members.mapM (checkBoard plan family.sourceOriginFromCall ts.length)
  let owner ← if ts.isEmpty then pure none else do
    let [m] := family.members | throw "results require one owning board"
    pure (some m.handle.board)
  if logical : family.sourceDuration = plan.endTick then
    return ⟨family,plan,boards,logical,owner,p.passes⟩
  throw "inconsistent logical duration"

def Request.issue (c : Request r ps ts) (site : (Invocation.wired c).Checked) : CompileM r Unit := do
  let contract ← c.callee.install
  let words ← liftM (c.words contract.passes)
  RTDefinition.issueFamily contract.family (CallPlan.wired site) words

/-- Once the installation and closed arguments are fixed, issuing the
call depends only on the family contract. Includes failure, so a rejected
entry cannot be relabeled as a successful invocation. -/
theorem Request.dispatch {c : Request r ps ts} (site : (Invocation.wired c).Checked) {s u : SeqState r} {a args}
    (installed : c.callee.install.run s = .ok (a,u))
    (encoded : c.words a.passes = .ok args) :
    (c.issue site).run s = (RTDefinition.issueFamily a.family (CallPlan.wired site) args).run u := by
  unfold issue
  change (c.callee.install.run s).bind _ = _
  rw [installed]
  change ((liftM (c.words a.passes) : CompileM r (List Word)).run u).bind _ = _
  rw [encoded]
  rfl

theorem Request.contract {c : Request r ps ts} {site : (Invocation.wired c).Checked} {s t : SeqState r}
    (ok : (c.issue site).run s = .ok ((),t)) :
    ∃ a u args, c.callee.install.run s = .ok (a,u) ∧
      c.words a.passes = .ok args ∧ (RTDefinition.issueFamily a.family (CallPlan.wired site) args).run u = .ok ((),t) := by
  cases installed : c.callee.install.run s with
  | error _ =>
    unfold issue at ok
    change (c.callee.install.run s).bind _ = _ at ok
    rw [installed] at ok
    contradiction
  | ok p =>
    cases encoded : c.words p.1.passes with
    | error _ =>
      unfold issue at ok
      change (c.callee.install.run s).bind _ = _ at ok
      rw [installed] at ok
      change ((liftM (c.words p.1.passes) : CompileM r (List Word)).run p.2).bind _ = _ at ok
      rw [encoded] at ok
      contradiction
    | ok args => exact ⟨p.1,p.2,args,rfl,encoded,(dispatch (c := c) site installed encoded).symm.trans ok⟩

namespace MasterPulse
variable (p : MasterPulse r)

/-- Imported sites use the same calibrated physical clock, issue calendar
and endpoint conflict checks as locally projected calls. -/
def issue (site : (Invocation.imported (Γ := arguments []) p).Checked) : CompileM r Unit := do
  let some id := (← get).imports.idxOf? p | throw "unresolved external CALL"
  let s ← get
  let next ← liftM ((EndpointHistory.mk s.rf.wiring s.latest).visit .fixed s.cursor
    {wires := [.output p.board p.pin.val]})
  set {s with rf.wiring := next.wiring, latest := next.latest}
  let delay := r.boards[p.board].issueDelay p.pin.val
  let w := p.window (fun x => x) p.origin p.width 0
  -- CallGrid stores visible deadlines. projectedEdges applies the delay.
  let edges := [(p.origin.toNat,delay),(w.finish.toNat,delay)]
  let handle : CompileM.Subroutine r := {board := p.board,id,clobbers := (CallPlan.pulse p).clobbers}
  let service ← handle.service
  unless p.calibrated && service.imported == some p &&
      service.signature.roundtripCycles? == some w.release.toNat do
    throw "incompatible imported service"
  let member : RTDefinition.Member r :=
    ⟨handle,[],#[{edges}],[],(0,0),0,w.release.toNat,[]⟩
  RTDefinition.issueFamily ⟨p.symbol.toString,0,[member],none,p.timing.origin,
    p.timing.duration,#[p.timing.origin],0,0⟩ (CallPlan.imported site)

end MasterPulse

def Invocation.issue (q : Invocation r) (site : q.Checked) : CompileM r Unit := do
  match ← liftM (Transport.selectFixed .indexed q site) with
  | .imported p h => p.issue h
  | .wired c h => c.issue h
  | .compute i c h => callOn i c h
  | .periods c n dt h => do
    if n != 0 then
      let p ← CompileM.protectRf (.function c)
      RTDefinition.issueFamily (← p.definition.registerWired (some ⟨n,dt.cycles.toNat⟩))
        (CallPlan.periods h)

end CatSeq.Source
