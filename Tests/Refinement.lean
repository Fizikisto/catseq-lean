import RTMQ.Conversion.ScheduleToMachine.Master
import Pipeline.RTMQ.Domain
import RTMQ.Conversion.BoardToSchedule.RwgSparse
import RTMQ.Checker.Device
import Pipeline.RTMQ.Observation

namespace Tests.Refinement
open CatSeq RTMQ.IR RTMQ.Spec RTMQ.Lowering RTProgramCompiler
private abbrev r : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
private def fab : BroadcastPlan r := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
private def gate : TtlOut r := .master 0 rfl 0
private def marker : TtlOut r := .master 0 rfl 1
private def exposure : ProgramM r Unit := do
  stage "exposure" do
    lead 2·us do marker.high
    gate.pulse 10·us
    marker.low
private def entry : ImageReplay.Machine (.master) := {ext.board.ttl := 4}

example : RTMQ.Lowering.Master.Launch entry :=
  ⟨⟨⟨⟨rfl,rfl,rfl,by decide +kernel⟩,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

open CatSeq.Observation ShotHistory

example : ((pinCommands exposure).toOption.map fun (_,xs) =>
    xs.map fun c => (c.time.cycles, c.channel.pin.index, c.high)) =
    some #[(-500,1,true),(0,0,true),(2500,0,false),(2500,1,false)] := by decide +kernel

private def linked := compileWithResult fab exposure
private theorem built : linked.isOk := by decide +kernel
private def getOk (x : Except String α) (ok : x.isOk) := match x with
  | .ok a => a
private theorem getOk_spec (x : Except String α) (ok : x.isOk) : x = .ok (getOk x ok) := by
  cases x with
  | error => contradiction
  | ok => rfl
private def artifact := (getOk linked built).2
private def image := artifact.imagesAt 0 0
private def singleton := CatSeq.compile (.single (0 : BoardId r)) exposure

/-- The physical run in exposure_refines also applies to the domain image.
    Terminal block labels can change without changing a single instruction. -/
theorem singleton_same_image :
    (singleton.toOption.map fun (_,a) => a.primary) = some image := by decide +kernel

private def observed := ImageReplay.history .master image 13 entry
private theorem ran : observed.isSome := by decide +kernel
private def output := observed.get ran
private def expected : List ImageReplay.Event :=
  [⟨2,.ttl 6⟩,⟨502,.ttl 7⟩,⟨3002,.ttl 4⟩]

theorem exposure_refines :
    ∃ (a : PointArtifact r) (s : ImageReplay.Machine .master) (edits : List PinWrite),
      compileWithResult fab exposure = .ok ((),a) ∧
      masterExposure exposure Template.Schema.empty.lowerBinding {} 0 (.shot 0) 4 =
        some ⟨⟨502,3003,3003⟩,expected⟩ ∧
      (masterWrites (r := r) 0 502 exposure).toOption = some (10·us,edits) ∧
      latchTrace 4 edits = some expected ∧
      ImageReplay.Observed .master (a.imagesAt 0 0) 13 entry s expected ∧
      runImage (a.imagesAt 0 0) 13 entry = some s ∧
      s.ext.board.ttl = 4 ∧ s.holdAt = some 3006 ∧ s.stk = entry.stk ∧ s.resumeMisaligned = false := by
  refine ⟨artifact,output.exit,[⟨2,1,true⟩,⟨502,0,true⟩,⟨3002,0,false⟩,⟨3002,1,false⟩],
    ?_,?_,?_,?_,?_,output.observed.run,?_⟩
  · exact getOk_spec linked built
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have eq : output.events = expected := by decide +kernel
    rw [← eq]
    exact output.observed
  · decide +kernel

/-- A concrete inhabitant of the source-to-fetch contract. No shot
certificate or external origin is needed for this fixed witness. -/
theorem exposure_contract :
    ∃ a : PointArtifact r, compileWithResult fab exposure = .ok ((),a) ∧
      RefinesMaster exposure Template.Schema.empty.lowerBinding {} 0 (a.imagesAt 0 0) entry 3 := by
  let reg : Region r := ⟨10·us,[⟨-2·us,marker,true⟩,⟨0,gate,true⟩,
    ⟨10·us,gate,false⟩,⟨10·us,marker,false⟩]⟩
  let levels := masterLevels (r := r) 0 4
  let x : Epoch r := ⟨0,levels,reg,(reg.exit levels).get (by decide +kernel)⟩
  refine ⟨artifact,getOk_spec linked built,(),x,⟨⟨502,3003,3003⟩,expected⟩,13,output.exit,
    ?_,?_,?_,?_,?_⟩
  · rfl'
  · decide +kernel
  · have eq : output.events = expected := by decide +kernel
    exact eq ▸ output.observed
  · intro pin h
    have same : output.exit.ext.board.ttl = 4 := by decide +kernel
    rw [same]
    change (4 : Word).getLsbD pin.val = x.exit (.master 0 rfl pin)
    revert pin
    decide +kernel
  · decide +kernel

private def request {rig : Rig} (a : PointArtifact rig) (entries : BoardStates rig) : ShotRequest a 0 Nat := {
  entries
  initial := ⟨2,0,fun i => observeIsland _ (entries i).ext.board,0⟩
  io := {islandStart := fun t _ => t, finishIsland := Nat.add,
         trigger := fun _ _ => none, barrier := fun _ _ s => some s, call := fun _ _ _ => none}
  inputs := {trigger := fun _ _ _ => none, call := fun _ _ _ => none}}

private def exposureRequest := request artifact fun | ⟨0,_⟩ => entry
private theorem accepted : (checkHistory exposure exposureRequest masterOracle).isSome := by
  decide +kernel

theorem exposure_complete :
    IndexedOrigin fab exposure (fun _ => {}) () ∧
    ∃ c : exposureRequest.Certificate,
      MachineRTProgramRun fab (artifact.imagesAt 0) exposureRequest.entries c.shot.exits ∧
      Records (r := r) 0 (fullPath c) (expected.map Item.effect ++ [.broadcast]) ∧
      (c.shot.exits 0).holdAt.isSome ∧ (c.shot.exits 0).stk = entry.stk := by
  have ok : compileWithResult fab exposure = .ok ((),artifact) := getOk_spec linked built
  obtain ⟨src,_,c,_,_,run,boards⟩ := compilePoint_refined ok accepted
  obtain ⟨_,held,_,stack,_,xs,ref,exactTrace,_⟩ := boards 0
  have value : masterOracle (r := r) exposure exposureRequest.entries 0 =
      some (expected.map Item.effect ++ [.broadcast]) := by decide +kernel
  cases Option.some.inj (ref.symm.trans value)
  exact ⟨src,c,run,exactTrace,held,stack⟩

namespace Calibrated
private abbrev r : Rig := ⟨#[⟨.master,2,fun _ => 3⟩]⟩
private def fab : BroadcastPlan r := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
private def gate : TtlOut r := .master 0 rfl 0
private def late : ProgramM r Unit := do lag 1·us do gate.high
private def advanced : ProgramM r Unit := do
  wait 1·us
  ({gate with lead := ⟨5⟩} : TtlOut r).high

-- The observation times and halt are fixed independently of the compiler.
-- Fetch the actual linked words to pin down the reserved suffix.
private def agrees (p : ProgramM r Unit) (time : Observation.Clock) (tick hold : Nat) : Bool :=
  let events : List ImageReplay.Event := [⟨tick,.ttl 5⟩]
  match compileWithResult fab p with
  | .error _ => false
  | .ok (_,a) =>
    let words := a.imagesAt 0 0
    match ImageReplay.history .master words words.size entry with
    | none => false
    | some x =>
      masterExposure p Template.Schema.empty.lowerBinding {} 0 (.shot 0) 4 == some ⟨time,events⟩ &&
        x.events == events && x.exit.holdAt == some hold && hold == time.finish + 3

example : agrees gate.high ⟨7,3,8⟩ 2 11 := by decide +kernel
example : agrees late ⟨2,248,253⟩ 247 256 := by decide +kernel
example : agrees advanced ⟨2,243,252⟩ 242 255 := by decide +kernel
end Calibrated

namespace RF
private abbrev r : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.rwg .f1S,0,fun _ => 0⟩]⟩
private def fab : BroadcastPlan r := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
private def ch : RfChan r := .onPort 1 .f1S 0
private def entries : BoardStates r
  | ⟨0,_⟩ => {ext := {board := {}}}
  | ⟨1,_⟩ => {ext := {board := {}}}
private def gate : TtlOut r := .master 0 rfl 0
private def program (level : Amp) : ProgramM r Unit := do
  wait 1·us
  gate.high
  ch.set 1·MHz level 0·turn
  wait 1·us
  gate.low
  ch.set 1·MHz (Amp.permille 300) 0·turn
  wait 1·us

-- Independent oracle for two synchronized static settings on one F1-S lane.
-- First capture reloads both first derivatives. The second retains frequency.
private def predict : Oracle r Unit := fun p states i => do
  let (_,src) ← p.run.toOption
  let b ← (Template.Schema.empty.bind []).toOption
  let ref := src.reference b 0 0
  let [(.device (.ttl g (.lit high)),t),(.device (.rf c (.set (.lit f) (.lit a) (.lit φ) false)),u),
       (.device (.ttl g' (.lit low)),t'),(.device (.rf c' (.set (.lit f') (.lit a') (.lit φ') false)),u')]
       := ref.events | none
  guard (decide (g = gate ∧ g' = gate ∧ c = ch ∧ c' = ch ∧ f = f' ∧
    φ = Phase.zero ∧ φ' = Phase.zero ∧ 0 ≤ t.cycles ∧ t = u ∧ t' = u' ∧ t.cycles < t'.cycles ∧ a ≠ a'))
  let t := 2 + t.cycles.toNat
  let t' := 2 + t'.cycles.toNat
  if i == 0 then
    let xs ← latchTrace (states 0).ext.board.ttl [⟨t,0,high⟩,⟨t',0,low⟩]
    return xs.map Item.effect ++ [.broadcast]
  let ft ← f.toFtw?
  let staticReload : Word := 0x31000000
  let capture (tick : Nat) (fte : Word) (amp : Amp) : List Item :=
    [.effect ⟨tick,.strobe 1⟩,.effect ⟨tick,.capture 0
      #[#v[0,fte,ft,0,0,0,staticReload,amp.toAp0.zeroExtend 32,0,0,0]]⟩]
  return capture t staticReload a ++ capture t' 0 a' ++ [.broadcast]

private def first := program (.permille 100)
private def linked := compileWithResult fab first
private theorem built : linked.isOk := by decide +kernel
private def artifact := (getOk linked built).2
private def req := request artifact entries
private theorem accepted : (checkHistory first req predict).isSome := by decide +kernel

theorem two_boards :
    IndexedOrigin fab first (fun _ => {}) () ∧
    ∃ c : req.Certificate, MachineRTProgramRun fab (artifact.imagesAt 0) entries c.shot.exits ∧
      ∀ i, ∃ xs, predict first entries i = some xs ∧ Records i (fullPath c) xs := by
  have ok : compileWithResult fab first = .ok ((),artifact) := getOk_spec linked built
  obtain ⟨src,_,c,_,_,run,boards⟩ := compilePoint_refined ok accepted
  refine ⟨src,c,run,fun i => ?_⟩
  obtain ⟨_,_,_,_,_,xs,hx,recorder,_⟩ := boards i
  exact ⟨xs,hx,recorder⟩

private def sample (level : Amp) : Except String (IslandObservation × List (Nat × Nat)) := do
  let p := program level
  let (_,a) ← compileWithResult fab p
  let q := request a entries
  let some evidence := checkHistory p q predict | throw "missing mixed shot evidence"
  let c := evidence.cert
  let some tr := record (r := r) 1 (fullPath c) | throw "missing RF history"
  let caps := tr.val.filterMap fun
    | .effect ⟨t,.capture 0 lanes⟩ => some (t,lanes[0]![7].toNat)
    | _ => none
  return (observeIsland _ (c.shot.exits 1).ext.board, caps)

def check : Except String Unit := do
  let other : Oracle r Unit := fun _ => predict (program (.permille 200))
  if (checkHistory first req other).isSome then throw "accepted different first capture"
  let (s,x) ← sample (.permille 100)
  let (t,y) ← sample (.permille 200)
  unless decide (s = t) && x == [(252,52429),(502,157286)] && y == [(252,104857),(502,157286)] do
    throw "intermediate capture history lost"

end RF

example : codeCycles (timWait 20) = 20 ∧
    codeCycles ((timWait 20).take 1) + codeCycles ((timWait 20).drop 1) = 3 ∧
    bodyAllowed ((timWait 20).drop 1) = false ∧
    (ProgramCFG.fixed (d := pointDomain) ((timWait 20).drop 2)).isNone := by decide

private def mixed := linearWait 9 ++ timWait 20 ++ [Instr.nop .next]

example : bodyAllowed mixed ∧ codeCycles mixed = 30 ∧
    (auditCallCost (.rwg .f1S) false mixed 30).isSome ∧
    (auditCallCost (.rwg .f1S) false mixed 13).isNone := by decide

namespace Shadow
open IslandScheduler RTMQ.Lowering.Rwg

theorem clobber (b : Booking) (servo : Vector RspLane 2) (stop : CycleExpr) (after : ToneTable) :
    Valid (b.afterCall servo stop).staging after ∧ (b.afterCall servo stop).pdmKnown = false :=
  ⟨empty_valid after,rfl⟩

private def stale : StagingBank :=
  ({} : StagingBank).insert 0 (.replicate 11 (some 0))

example : ¬ Valid stale (.replicate 11 (.replicate 128 1)) := by
  intro v
  have bad := v 0 3 0 (by decide +kernel)
  exact (by decide : (1 : Word) ≠ 0) bad

private def steady : SbgShadow r := {active.axes := ({order := 0,control := 0x30000000},{order := 0})}
private def moving : SbgShadow r := {active.axes := ({order := 1,control := 0x50000000},{order := 2})}

example : steady.covers moving = false ∧ (steady.join moving).covers moving ∧
    (steady.join moving).active.axes.1.control = 0x10000000 ∧ (steady.join moving).active.axes.2.order = 2 := by decide

end Shadow

namespace Device
open ImageReplay
private def code (p : PeripheralPlan) := (p.words.map encode).toArray
private def edge := MasterOp.lower (.ttlWrite 1 1) 19
private def edgeExit := fetchStep (code edge) entry
private theorem took : edgeExit.isSome := by decide +kernel

private theorem highReady (s : Machine .master) :
    ReadyTtl s (.amk ttlAddr (.xp 1 0) (.imm 1) .next) 1 1 := by
  refine ⟨by decide,?_⟩
  have ne : (Instr.amk ttlAddr (.xp 1 0) (.imm 1) .next == .nop .next) = false := by decide
  simp only [CoreDefs.issue,ne,Bool.false_eq_true,ite_false,bind,Option.bind_some]
  rfl

example : Observed .master (code edge) 1 entry (edgeExit.get took) [⟨0,.ttl 5⟩] :=
  (master_fetch (im := code edge) (s := entry) (t := entry) (u := edgeExit.get took)
    1 1 19 .nil rfl (highReady _) (Option.some_get took).symm).1

private def check (k : BoardKind) (p : PeripheralPlan) (s : Machine k) (time : Nat)
    (effects : Array Output) := (checkPlan k (code p) p s time effects).isSome

example : check .master edge entry 0 #[.ttl 5] ∧
    check .master edge entry 1 #[.ttl 5] = false ∧
    check .master edge entry 0 #[.ttl 1] = false ∧
    (checkPlan .master #[encode (.nop .next)] edge entry 0 #[.ttl 5]).isNone := by decide +kernel

private def rwg (op : RwgOp) (owned : Word) (time : Nat) (out : Array Output) :=
  (RwgOp.lower .f1S op 19).any fun p =>
    check (.rwg .f1S) p {ext.board.markOwned := owned} time out

example : rwg (.ttlWrite 1 1) 0 0 #[.ttl 1] ∧
    rwg (.ttlWrite 1 1) 1 0 #[.ttl 1] = false ∧
    rwg (.pdmWrite 0xffff) 0 1 #[.pdm 0x7777] := by decide +kernel

example : rwg (.rwgCommit 1 0 0 0) 0 0 #[.strobe 1,.capture 0 #[.replicate 11 0]] ∧
    rwg (.rwgCommit 1 0 0 0) 0 0 #[.strobe 1] = false := by decide +kernel

example : check .rsp (RspOp.lower (.dacInp 1 17) 19) {ext.board := {}} 2 #[.dac 1 17] ∧
    check .rsp (RspOp.lower (.dacInp 5 17) 19) {ext.board := {}} 2 #[.dac 5 17] ∧
    check .rsp (RspOp.lower (.dacInp 1 17) 19) {ext.board := {}} 2 #[.dac 0 17] = false := by
  decide +kernel

end Device

private abbrev skewRig : Rig := ⟨#[⟨.master,3,fun p => if p == 0 then 5 else 2⟩]⟩
private def skewIsland : RigidIsland skewRig pointDomain :=
  ⟨10,⟨0,20⟩,0,fun _ => [],[],fun _ _ => none⟩

example : IslandScheduler.localIssue skewIsland 0
    ⟨⟨0,0⟩,0,.peripheral (.ttlWrite 1 1)⟩ = some ⟨0,2⟩ ∧
    IslandScheduler.localIssue skewIsland 0
    ⟨⟨0,0⟩,1,.peripheral (.ttlWrite 2 2)⟩ = some ⟨0,5⟩ := by decide

example : (mergeTtlGroup 1 3 [(2,1),(4,7)]).toOption = some (7,5) ∧
    (mergeTtlGroup 1 3 [(2,1),(1,1)]).isOk = false := by decide

private def indexedEdges (high : Bool) : Except String Unit := do
  let b ← Template.Schema.empty.bind []
  let action : CompileM r Unit := CompileM.Core.offset (-2·us)
    (ProgramM.dispatch b (-2·us) [] (.edge gate high))
  let (_,s) ← action.run {cursor := ⟨750⟩}
  let [row] := s.sites 0 | throw "wrong number of indexed edges"
  let .peripheral (.ttlWrite mask value) := row.op | throw "missing TTL command"
  unless row.due == ⟨250⟩ && s.cursor == ⟨750⟩ && mask == 1 && value == (if high then 1 else 0) do
    throw "indexed polarity or offset changed"

private def nested : Except String Unit := do
  let sync : RTProgram r pointDomain := .resyncBarrier .steady .wake
  let loop := RTProgram.repeatUntil 2 (.repeatUntil 2 sync)
  let program := RTProgram.seq (.constBranch (.seq sync sync) loop) (.repeatUntil 0 sync)
  let a ← compileLinked fab (fun _ => {}) program
  let entries : BoardStates r := fun | ⟨0,_⟩ => entry
  let req := request a entries
  let some c := req.certify | throw "nested branch and retry did not certify"
  let some cuts := record (r := r) 0 (fullPath c) | throw "missing retry history"
  unless decide (cuts.val = List.replicate 12 Item.broadcast) do throw "wrong retry path"
  -- Startup, decision and jumps, both arms, terminal barrier and parking.
  unless c.shot.body.blockCount 0 == 20 && (a.plans 0).blocks.length == 24 &&
      c.shot.body.refExit.attempts == 6 do
    throw s!"bad retry extent {c.shot.body.blockCount 0}/{(a.plans 0).blocks.length}/{c.shot.body.refExit.attempts}"
  if (ProgramCFG.link (d := pointDomain) [⟨ProgramCFG.linear 0,.jumpAbs 1⟩]).isSome then
    throw "linked missing branch destination"

private def bounds : Except String Unit := do
  let zero := ProgramCFG.linear (d := pointDomain) 0
  let pad := fun n => ProgramCFG.fixed (d := pointDomain) (List.replicate n (.nop .next))
  let stop : ProgramCFG.Block pointDomain := ⟨zero,.haltHold⟩
  let test : ProgramCFG.Block pointDomain := ⟨zero,.constBranch condReg 2 1⟩
  for n in [123,124] do
    let some p := pad n | throw "invalid padding"
    let forward := [test,⟨p,.fallthrough 2⟩,stop]
    unless (← Reach.solve [true] [forward]) == #[n == 124] do throw "forward reach"
    if (Reach.solve [false] [forward]).isOk then throw "mismatched branch ordinal"
    let some q := pad (n+5) | throw "invalid padding"
    let backward := [⟨q,.branchRel latchReg 0 1⟩,stop]
    unless (← Reach.solve [false] [backward]) == #[n == 124] do throw "backward reach"
    -- An enclosing -128 backedge becomes -130 only after widening +128.
    let nested := [test,⟨p,.fallthrough 2⟩,⟨zero,.branchRel latchReg 0 3⟩,stop]
    unless (← Reach.solve [true,false] [nested]) == #[n == 124,n == 124] do
      throw "nested feedback reach"
  let sym : SymTab := ⟨#[0,6,128],129⟩
  unless (resolveTerm sym 0 (.wideBranch condReg 2 1 true)).isSome do throw "legal wide test"
  for bad in [RelocTerm.wideBranch 28 2 1 true,.wideBranch condReg 3 1 true,
      .wideBranch condReg 2 1 false] do
    if (resolveTerm sym 0 bad).isSome then throw "invalid feedback relocation"

  -- Valid fallthrough addresses isolate signed overflow from adjacency.
  if (resolveTerm ⟨#[0,4,128],129⟩ 0 (.constBranch condReg 2 1)).isSome ||
      (resolveTerm ⟨#[0,130],131⟩ 129 (.branchRel latchReg 0 1)).isSome then
    throw "truncated relative address"

private abbrev pairRig : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.master,0,fun _ => 0⟩]⟩

private def asymmetric (rig : Rig) : RTProgram rig pointDomain :=
  let sync : RTProgram rig pointDomain := .resyncBarrier .steady .wake
  let long := (List.range 9).foldl (fun t _ => RTProgram.seq t sync) sync
  .seq (.constBranch sync long) (.seq (.repeatUntil 2 long) (.constBranch sync sync))

private def widths (f : ProgramCFG.ImageFamily pointDomain) : List Bool :=
  f.blocks.filterMap fun b => match b.term with
    | .wideBranch .. => some true
    | .constBranch .. | .branchRel .. => some false
    | _ => none

private def coherentReach : Except String Unit := do
  let plan : BroadcastPlan pairRig := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
  let a ← compileLinked plan (fun _ => {}) (asymmetric pairRig)
  for i in List.finRange 2 do
    let f := a.plans i
    unless widths f == [true,true,false] do throw s!"bad widths {i} {widths f}"
    for (b,id) in f.blocks.zipIdx do
      if let .wideBranch _ t _ _ := b.term then
        let pc := f.sym.entryPc[id]! + b.body.size
        unless (relative f.sym pc t).isSome == (i.val == 1) do throw s!"wrong span {i} {pc} {f.sym.entryPc[t]!}"
  let entries : BoardStates pairRig := fun | ⟨0,_⟩ | ⟨1,_⟩ => entry
  let some c := (request a entries).certify | throw "wide shot did not certify"
  unless c.shot.body.refExit.attempts == 2 &&
      (c.shot.exits 0).wallClock == (c.shot.exits 1).wallClock do throw "wide retry skew"

private abbrev sparseRig : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,
  ⟨.flex Flex.installed,90000,fun _ => 90000⟩,⟨.master,0,fun _ => 0⟩]⟩

private def sparseLayout : Except String Unit := do
  let f ← SyncFabric.ofRoutes (r := sparseRig) 0 [(2,⟨.rtlink,{},0,0,20,0⟩)] 65535 7 16
  let island : RigidIsland sparseRig pointDomain := {logicalDuration := .fixed 250, sites := fun _ => []}
  let env : RigEnv sparseRig := fun _ => {}
  let plans ← layoutMembers f env (.island island)
  let wide ← layoutMembers f env (asymmetric sparseRig)
  for i in f.members.attach do
    unless widths (wide i) == [true,true,false] do throw "sparse coherent widths"
  let (_,sparse) ← CatSeq.compile f (wait 1·us)
  let active : TtlOut sparseRig := .master 2 rfl 0
  let (_,pair) ← CatSeq.compile f (active.pulse 1·us)
  let .error "program outside synchronization domain" :=
      CatSeq.compile (.single (0 : BoardId sparseRig)) (active.pulse 1·us)
    | throw "inactive output acquired an image"
  for i in f.members.attach do
    unless (plans i).image 0 == sparse.image i do throw "sparse projection drift"
    let trace ← ImageReplay.replay .master (pair.image i) {ext.board := {}} 100
    let expected : Array ImageReplay.Event := if i.val == 2 then #[⟨2,.ttl 1⟩,⟨252,.ttl 0⟩] else #[]
    unless trace.events == expected do throw s!"wrong sparse output {i.val} {repr trace.events}"
  let inputs : IslandChecker.RigInput sparseRig := fun
    | ⟨0,_⟩ | ⟨2,_⟩ => ⟨#[],{ext.board := {}, rsm := 4},0⟩
    | ⟨1,_⟩ => ⟨#[],{ext.board := Flex.initial Flex.installed (fun _ => none) (fun _ _ _ _ => 0), pc := 91, holdAt := some 1},0⟩
  let some scan := IslandChecker.checkPoint .loopFixed3Word island inputs f.participates
    | throw "inactive Flex blocked projection"
  for i in f.members.attach do
    let h := (f.mem_members i.val).mp i.property
    if ((plans i).image 0).isEmpty then throw "missing linked member"
    unless (scan.runAt i.val h).2.exit.wallClock == 250 do throw "inactive skew affected duration"
  let grid : CallGrid sparseRig := ⟨.fixed 0,1,[(1,0)],[],fun _ => (0,0),0,0⟩
  let bad := {island with grids := [grid]}
  if (layoutMembers f env (.constBranch (.island island) (.island bad))).isOk ||
      (IslandChecker.checkPoint .loopFixed3Word bad inputs f.participates).isSome then
    throw "accepted inactive CALL grid"

def check : IO Unit := do
  IO.ofExcept bounds
  IO.ofExcept coherentReach
  IO.ofExcept sparseLayout
  let shifted : Oracle r Unit := fun p entries i =>
    masterOracle p (fun j => {entries j with wallClock := (entries j).wallClock+1}) i
  if (checkHistory exposure exposureRequest shifted).isSome then
    throw (IO.userError "accepted one tick of drift")
  IO.ofExcept nested
  IO.ofExcept (indexedEdges true)
  IO.ofExcept (indexedEdges false)
  IO.ofExcept RF.check
  let same := ((writeWord pdmAddr 0x1111 ++ writeWord pdmAddr 0x1111).map encode).toArray
  let some pdm := ImageReplay.history (.rwg .f1S) same 4 {ext.board := {}}
    | throw (IO.userError "PDM history failed")
  unless pdm.events == [⟨1,.pdm 0x1111⟩,⟨3,.pdm 0x1111⟩] do throw (IO.userError "lost repeated write")
  let dac := ((RspOp.lower (.dacInp 1 17) 19).words.map encode).toArray
  let some rsp := ImageReplay.history .rsp dac dac.size {ext.board := {}}
    | throw (IO.userError "RSP history failed")
  unless rsp.events == [⟨2,.dac 1 17⟩] do throw (IO.userError "RSP bank or timing changed")
  let (_,edits) ← IO.ofExcept (masterWrites (r := r) 0 502 exposure)
  unless latchTrace 4 edits == some output.events do throw (IO.userError "wrong TTL history")
  for changed in [edits.modify 0 (fun w => {w with high := false}),
      edits.modify 1 (fun w => {w with tick := w.tick + 1}),
      edits ++ [⟨3003,1,true⟩], edits.drop 1] do
    if latchTrace 4 changed == some output.events then throw (IO.userError "unexpected TTL equivalence")

end Tests.Refinement
