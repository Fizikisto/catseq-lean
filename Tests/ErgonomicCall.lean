import Tests.MachineFixture
import Pipeline.RTMQ
import Tests.ErgonomicCall.MonadProgramTest
import RTMQ.Replay.ImageReplay

namespace Tests.ErgonomicCall
open CatSeq RTMQ.Spec RTMQ.IR RTMQ.Lowering

private abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
private def fabric : BroadcastPlan rack := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
private def pin (p : Fin 32) : TtlOut rack := .master 0 rfl p

rtdef burst (t : TtlOut r) (width : Duration) := do t.pulse width

rtdef idle : Source.Callable rack [] [] := do wait 1·us

def repeated (n : Nat) : ProgramM rack Unit := do
  for _ in [:n] do
    wait 1·us
    call (burst (pin 8) (400·ns)) ()

private def distinct : ProgramM rack Unit := do
  for (p,w) in [(8,400·ns),(9,400·ns),(8,800·ns)] do
    wait 1·us
    call (burst (pin p) w) ()

private def targets (a : DomainArtifact (.single (0 : BoardId rack))) : Except String (List Nat) := do
  let plan := a.plans ⟨0,by decide⟩
  let mut pcs := []
  for b in plan.blocks do
    if let .call sym _ := b.term then
      let some pc := targetPc plan.sym sym | throw "unlinked CALL"
      pcs := pc :: pcs
  return pcs.reverse

-- Registration is the only phase with access to the function library.
-- Exercise call analysis with only the extracted service, then check the
-- aligned loop cache on two counts sharing the same four sampled periods.
private def catalogOnly : Except String Unit := do
  let (contract,provider) ← ((burst (pin 8) (400·ns)).install).run {}
  let [member] := contract.family.members | throw "missing burst"
  let callSite := CompileM.runLocalSubroutine member.handle
  let (_,client) ← callSite.run {services := provider.services}
  let [site] := client.sites 0 | throw "missing call site"
  unless (client.env 0).functions.isEmpty && site.occupancy == member.duration &&
      client.cursor.b == member.duration && (callSite.run {} matches .error "unregistered subroutine") do
    throw "unregistered call or dependence on provider library"
  let loop (n : Nat) : ProgramM rack Unit := do
    wait 1·us
    forRT n (call (burst (pin 8) (400·ns)) ()) (some 2·us)
    wait 1·us
  for n in [1,2,3] do
    let empty : ProgramM rack Unit := forRT n (call idle ()) (some 2·us)
    let .error "empty periodic output sequence" := (ProgramM.lower empty).run {}
      | throw "eventless series bypassed provider admission"
  let (_,program) ← (ProgramM.lower (do loop 7; loop 7; loop 8)).run {}
  unless (program.env 0).functions.size == 2 && program.cursor.b == (50·us).cycles do
    throw "period count missing from service specialization or duplicate registration"

private def comparePlacement : IO Unit := do
  -- A second specialization changes the library after the first island.
  -- Two nested retries also change the caller frame used at final layout.
  let p : CompileM rack Unit := do
    ProgramM.lower (repeated 1)
    CompileM.waitForCut (.message ⟨0,7⟩)
    CompileM.repeatUntil 2 (CompileM.repeatUntil 2 (ProgramM.lower distinct))
  for body in [ProgramM.lower distinct, p] do
    let (_,k,env) ← IO.ofExcept (body.runRTProgram (master := some fabric.master))
    let direct ← IO.ofExcept (compileLinked fabric env k)
    let cached ← IO.ofExcept (Tests.MachineFixture.image fabric body)
    unless direct.imagesAt 0 0 == cached.imagesAt 0 0 && (cached.env 0).functions.size == 3 do
      throw (IO.userError "cached library changed the linked image")

-- An independently supplied public record, with no callable or compiler environment.
private def imported : Source.MasterPulse rack := ⟨`Lab.burst,0,rfl,8,10,100,124⟩

private theorem imported_agrees :
    (Source.Invocation.imported (Γ := Source.arguments []) imported).summary =
    (Source.Invocation.wired (Source.request (burst (pin 8) (400·ns)) ())).summary := rfl

private theorem sameProfile (c : Syscall.WidthCall rack s)
    (valid : c.profile = imported) (b : Template.Binding s)
    (same : (c.width.eval b).cycles = 100) :
    (c.abi b).timing = imported.timing ∧ (c.abi b).ready = 124 + c.reentry := by
  have agree := c.installed b (by rw [valid]; decide +kernel) (by rw [valid]; exact same)
  rw [valid] at agree
  exact ⟨agree.1,agree.2.2.2.trans (by simp [Scheduling.CallTiming.rearm,Source.CallPlan.pulse,imported])⟩

private def client (records : List String) (id : String) : Except String Unit := do
  let p ← Source.MasterPulse.resolve rack records `Lab.burst id
  let prog : ProgramM rack Unit := call p ()
  let (_, .emit (.external (.invoke (.imported q) _) dt seen)) ← prog.run
    | throw "expected a detached invocation"
  unless q == imported && dt == 400·ns && seen == imported.use do throw "wrong caller contract"

private abbrev delayed : Rig := ⟨#[⟨.master,4,fun _ => 7⟩]⟩

private def calibratedImport : Except String Unit := do
  let line : TtlOut delayed := .master 0 rfl 8
  let fn := burst line (400·ns)
  let provider ← Source.MasterPulse.extract `Lab fn
  let p := provider.abi
  let service ← CompileM.LocalService.importPulse p
  let caller (q : Source.MasterPulse delayed) : ProgramM delayed Unit := do
    wait 1·us
    call q ()
    wait 1·us
  let project (q : Source.MasterPulse delayed) :=
    (ProgramM.lower (caller q)).run {imports := [q], services := fun _ _ => some service}
  let (_,s) ← project p
  let [(_,grid)] := s.grids | throw "missing calibrated grid"
  let (_,localState) ← (ProgramM.lower (r := delayed) (do wait 1·us; call fn (); wait 1·us)).run {}
  let [(_,direct)] := localState.grids | throw "missing calibrated private grid"
  let events (g : CallGrid delayed) := g.events.map fun e => (e.cycle,e.delay)
  unless p.origin == 21 && p.first == 10 && events grid == events direct &&
      IslandChecker.projectedEdges grid 0 0 == IslandChecker.orderCycles [10,110] do
    throw "applied call calibration twice"
  for q in [{p with completion := p.completion+1},{p with pin := 9},{p with origin := 10}] do
    if (project q).isOk then throw "accepted mismatched imported profile"
  let obj ← Experiment.compile (caller p) 0
  let bindings := [Experiment.Binding.mk 32 provider]
  let image ← obj.link bindings
  let padded := (Experiment.Binding.mk 32 provider).words
  discard (p.verifyImplementation padded)
  let some pause := padded.idxOf? (encode (.nop .pause)) | throw "missing calibration padding"
  let hidden := encode (.amk ttlAddr (.xp 1 0) (.xp 0 0) .pause)
  if (p.verifyImplementation (padded.set! pause hidden)).isOk then
    throw "masked write accepted as calibration padding"
  let out ← obj.diagnose bindings image {rsm := 4,ext.board.ttl := 0}
  unless out.ext.board.trace.map (·.cycle) == [339,239] do
    throw s!"wrong calibrated physical edges {out.ext.board.trace.map (·.cycle)}"

private def checkInterface : Except String Unit := do
  let line := "IC1|master-pulse()|Lab.burst|0|8|100|10|124|0|0"
  let id := imported.contractId
  client [line] id
  for rows in [[], [line,line], [line,{imported with completion := 125}.record],
      [line.replace "IC1" "IC2"], [line.replace "()" "(word)"],
      [line.replace "Lab.burst" "burst"], [line.replace "Lab." "Other."],
      [{imported with width := 101}.record]] do
    if (Source.MasterPulse.resolve rack rows `Lab.burst id).isOk then throw "invalid interface"
  for bad in [line.replace "|8|" "|40|", line.replace "|124|" "|110|", line ++ "|x",
      line.replace "|0|0" "|1|0"] do
    if (Source.MasterPulse.decode rack bad).isOk then throw "invalid profile"
  if (Source.MasterPulse.resolve rack [line] `Lab.burst "expired").isOk then throw "stale ID"

private def checkProvider : Except String Unit := do
  let c ← Source.MasterPulse.extract `Lab (burst (pin 8) (400·ns))
  let a := c.abi
  unless a.symbol == `Lab.burst && a.first == 10 && a.timing.duration == 100 &&
      a.timing.completion == 124 && a.timing.tail == 14 && a.mask == 256 &&
      a.occupied.lastRelease == some 124 && a.use == (← (burst (pin 8) (400·ns)).execution) do
    throw "incorrect public TTL contract"
  let entry : NodeState MasterExt := {rsm := 4, ext.board.ttl := ~~~a.mask}
  let some replay := checkIsoCall entry 1 c.body 0 (a.observes entry) | throw "pulse replay failed"
  let out := replay.exit
  unless out.ext.board.trace.map (·.cycle) == [110,10] && out.ext.board.ttl == ~~~a.mask &&
      !a.acceptsEntry {entry with ext.board.dio := .replicate 4 (-1)} 0 &&
      !a.acceptsEntry entry tcsCapacity do throw "incorrect leaf boundary"
  let prior := {entry with
    wallClock := 20, fetchAt := 20
    ext.board.trace := [⟨19,ttlAddr,1,1,none⟩], ext.board.dio := .replicate 4 (~~~a.mask)}
  let collision := {prior with ext.board.trace := [⟨20+a.first,ttlAddr,1,1,none⟩]}
  let late := {prior with csrReady := prior.csrReady.set! lnkAddr.toNat 500}
  unless a.acceptsEntry prior 0 && !a.acceptsEntry collision 0 && !a.acceptsEntry late 0 do
    throw "future trace or unreadable return link"
  let other ← Source.MasterPulse.extract `Lab (burst (pin 9) (800·ns))
  client [a.record,other.abi.record] a.contractId
  unless other.abi != a && other.abi.mask == 512 && other.abi.timing.duration == 200 do
    throw "lost static specialization"
  let extra : Source.Callable rack [] [] := Source.define "extra" [] do
    (pin 8).pulse 400·ns
    (pin 9).high
  if (Source.MasterPulse.extract `Lab extra).isOk ||
      (Source.MasterPulse.extract .anonymous (burst (pin 8) (400·ns))).isOk then
    throw "invalid provider accepted"

private def malformedCalls : Except String Unit := do
  let range : Template.Field := ⟨"width",.duration ⟨1⟩,.duration ⟨200⟩⟩
  let check (bad : Source.MasterPulse rack) := do
    if (Source.MasterPulse.decode rack bad.record).isOk ||
        (CompileM.LocalService.importPulse bad).isOk then throw "accepted malformed fixed profile"
    let width : Template.Time Template.Schema.empty := .fixed ⟨bad.width⟩
    unless (Syscall.WidthCall.ofTime bad range width (.fixed 1·us) 0 matches
        .error "invalid pulse identity or calibration") do throw "accepted malformed variable profile"
  for name in ["a|b","a b","a\nb","a\tb","a\x01"] do
    check {imported with symbol := Lean.Name.str `Lab name}
  check {imported with width := 10, origin := 0, completion := 11}
  check {imported with origin := 9}
  check {imported with completion := 120}
  let negative : Source.CommandImport rack := ⟨`Lab.step,0,2,⟨-5⟩,{},"v1"⟩
  let inv := Source.Invocation.command (Γ := Source.arguments []) negative
  unless (inv.bindContract matches .error "negative operation duration") do
    throw "bound a negative command"
  let q := Source.Invocation.imported (Γ := Source.arguments []) imported
  let forged : ProgramM.PointEvent rack := .external (.invoke q (← q.bindContract)) 400·ns {}
  let b ← Template.Schema.empty.bind []
  unless ((ProgramM.dispatch b 0 [] forged).run {} matches .error "inconsistent operation usage") do
    throw "unchecked CALL usage in indexed dispatch"

private def symbolic : Except String Unit := do
  let s ← Template.Schema.create [⟨"w",.duration 400·ns,.duration 800·ns⟩]
  let w ← Source.Expr.parameter {schema := s} "w" .duration
  let range : Template.Field := ⟨"width",.duration 400·ns,.duration 1·us⟩
  let x := Source.Expr.binary .addTime w (.lit 200·ns)
  let malformed := {imported with symbol := Lean.Name.str `Lab "invalid|name"}
  unless (Syscall.WidthCall.prepare malformed range x (.fixed 1·us) 3 matches
      .error "invalid pulse identity or calibration") do throw "accepted noncanonical width symbol"
  let c ← Syscall.WidthCall.prepare imported range x (.fixed 1·us) 3
  let suffix := c.finish + Template.Time.fixed ⟨17⟩
  discard (c.requireReady suffix)
  let joined ← c.join (.fixed 1·us)
  for width in [400·ns,600·ns,800·ns] do
    let b ← s.bind [("w",.duration width)]
    unless c.width.eval b == width+200·ns && c.issue.eval b == 960·ns &&
        (c.occupied b).lastRelease == some (width.cycles.toNat+77) && c.risingIssue.eval b == 1·us &&
        joined.eval b == width+1.2·us && c.fallingIssue.eval b == width+1.2·us &&
        c.completion.eval b == width+1.256·us && suffix.eval b == width+1.268·us do
      throw "wrong symbolic substitution"
  if (c.join (.fixed 1.8·us)).isOk || (c.requireReady (suffix - Template.Time.fixed ⟨1⟩)).isOk ||
      (Syscall.duration range (.binary .addTime x (.lit 4·ns))).isOk ||
      (Syscall.duration range (.binary .subTime w (.lit 4·ns))).isOk ||
      (Syscall.duration {range with lower := .frequency 0·MHz} w).isOk then
    throw "invalid join, rearm or input range"

private def detached (p : Source.MasterPulse rack) : ProgramM rack Unit := do
  wait 1·us
  call p ()
  wait 1·us
  (pin 9).pulse 400·ns

private def checkLink : Except String Unit := do
  let o ← Experiment.compile (detached imported) 0
  let c ← Source.MasterPulse.extract `Lab (burst (pin 8) (400·ns))
  let other ← Source.MasterPulse.extract `Lab (burst (pin 9) (400·ns))
  unless o.imports == #[imported] && o.client.size == 3 do throw "unexpected relocations"
  for pc in [32,80] do
    let im ← o.link [⟨pc,c⟩]
    let tr ← ImageReplay.replay .master im {rsm := 4,ext.board := {}} 200
    let events := tr.events.toList.filterMap fun e => match e.output with
      | .ttl v => some (e.cycle,v.toNat)
      | _ => none
    unless events == [(250,256),(350,0),(600,512),(700,0)] do throw s!"relocation changed {events}"
  for bs in [[],[⟨0,c⟩],[⟨ichCapacity-1,c⟩],[⟨32,other⟩],[⟨32,c⟩,⟨80,c⟩]] do
    if (o.link bs).isOk then throw "invalid binding accepted"
  let changed := {imported with completion := imported.completion + 1}
  let stale ← Experiment.compile (detached changed) 0
  if (stale.link [⟨32,c⟩]).isOk then throw "changed completion accepted"
  let clash : ProgramM rack Unit := do
    call imported ()
    (pin 9).high
  let overlap : ProgramM rack Unit := do
    par
      | call imported ()
      | (pin 8).low
  if (o.link [⟨32,c⟩] 0 tcsCapacity).isOk || (Experiment.compile clash 0).isOk ||
      (Experiment.compile overlap 0).isOk then throw "stack, timing or resource violation"

private def checkSubstitution : Except String String := do
  let o ← Experiment.compile (detached imported) 0
  let id ← o.digest
  let a ← Source.MasterPulse.extract `Lab (burst (pin 8) (400·ns))
  let [hi,_,_,_,lo,n,_,_] := a.body.words | throw "unexpected reference leaf"
  let ret := a.body.retWord
  let encodeAll (xs : List Instr) := xs.toArray.map encode
  -- Replace the entire timer with single-cycle padding. Different code
  -- size and fetch count, identical public observations and exact return.
  let alt := encodeAll ([hi] ++ List.replicate 99 n ++ [lo,n,n,n,ret])
  let b ← imported.verifyImplementation alt
  let left : Experiment.Binding rack := ⟨32,a⟩
  let right : Experiment.Binding rack := ⟨32,b⟩
  let x ← o.link [left]
  let y ← o.link [right]
  let relocated : Experiment.Binding rack := ⟨80,b⟩
  let z ← o.link [relocated]
  let start : NodeState MasterExt := {rsm := 4,ext.board := {}}
  let u ← o.diagnose [left] x start 4
  let v ← o.diagnose [relocated] z start 4
  unless x[32]? != z[32]? && u.ext.board.trace == v.ext.board.trace &&
      u.wallClock == v.wallClock do throw "relocated substitution changed continuation"
  if (o.checkImage [left] y 0 4).isOk || (o.checkImage [relocated] y 0 4).isOk ||
      (({imported with symbol := `Lab ++ Lean.Name.mkSimple "a|b"}).verifyImplementation alt).isOk then
    throw "readback identity or symbol spelling"
  unless left.words != right.words && left.provider.abi.contractId == right.provider.abi.contractId &&
      x.extract 0 32 == y.extract 0 32 do throw "expected stable client and distinct code"
  for ttl in [0,0xFFFF,0xFFFFFFFF] do
    let s : NodeState MasterExt := {rsm := 4, ext.board.ttl := ttl}
    let u ← o.diagnose [left] x s 4
    let v ← o.diagnose [right] y s 4
    unless u.ext.board.trace == v.ext.board.trace && u.wallClock == v.wallClock &&
        u.ext.board.ttl == v.ext.board.ttl do throw "changed continuation"
    ImageReplay.compare .master x y s 300
  let other ← Source.MasterPulse.extract `Lab (burst (pin 9) (400·ns))
  let some extra := other.body.words.head? | throw "missing second pin"
  for bad in [alt.set! 100 (encode n) |>.set! 101 (encode lo),
      alt.set! 15 (encode extra), alt.set! 15 (encode lo) |>.set! 16 (encode hi),
      alt.set! 104 (encode n), alt.set! 30 (encode (adjust 1)),
      alt.set! 30 (encode (.glo 32 7)), alt.set! 12 (encode (.glo 28 0)),
      alt.set! 15 (encode (.amk ttlAddr (.xp 0 0) (.reg 2) .next))] do
    if (imported.verifyImplementation bad).isOk then throw "invalid replacement"
  if (o.diagnose [left] y start).isOk || (o.diagnose [left] (x.set! 32 (encode n)) start).isOk ||
      (o.diagnose [left] x {start with ext.board.dio := .replicate 4 (-1)}).isOk then
    throw "unverified image or entry"
  return id

private def other := {imported with pin := 9}

private def orderedCalls : ProgramM rack Unit := do
  wait 1·us
  par
    | do wait 2·us; call imported ()
    | call other ()
  wait 1·us
  call imported ()
  wait 1·us

namespace Order
open Experiment

private def region := (orderedCalls.run.toOption.get (by decide +kernel)).2
private def lexical := (region.reference Template.Schema.empty.lowerBinding 0 0).events
private def rows := (lexical.take 2).reverse ++ lexical.drop 2
private def edits : List Observation.PinWrite :=
  [⟨250,9,true⟩,⟨350,9,false⟩,⟨750,8,true⟩,⟨850,8,false⟩,⟨1100,8,true⟩,⟨1200,8,false⟩]

private theorem order : lexical.Perm rows := by
  have h := (List.reverse_perm (l := lexical.take 2)).symm.append_right (lexical.drop 2)
  rw [List.take_append_drop] at h
  exact h

local instance : DecidableEq LinkBlock := fun a b =>
  decidable_of_iff (a.body = b.body ∧ a.term = b.term) (by cases a; cases b; simp)

private def timed := (Source.ControlIR.timed region).toOption.get (by decide +kernel)

-- Record spelling runs outside kernel reduction. Invert successful admission,
-- then reduce only the actual compiler and its relocation projections.
private theorem layout {obj : Object rack} (ok : Experiment.compile orderedCalls 0 = .ok obj) :
    Placed obj 0 1450 0 0 rows edits ∧ (buildSymTab obj.client).entryPc[0]? = some 0 := by
  unfold Experiment.compile at ok
  rw [show orderedCalls.planned = .ok ((),region) from rfl] at ok
  obtain ⟨_,a,ok⟩ := Source.Block.bind_ok ok
  cases a
  obtain ⟨t,b,ok⟩ := Source.Block.bind_ok ok
  have fixed : t = timed := (Except.ok.inj b).symm
  subst t
  obtain ⟨table,h,ok⟩ := Source.Block.bind_ok ok
  have slots : table = #[imported,other] := by
    rw [importsFor_slots h]
    decide +kernel
  subst table
  dsimp only at ok
  simp only [show (#[imported,other]).isEmpty = false from rfl,Bool.false_eq_true,↓reduceDIte] at ok
  obtain ⟨catalog,services,ok⟩ := Source.Block.bind_ok ok
  rw [Array.mapM_eq_mapM_toList] at services
  change (List.toArray <$> [imported,other].mapM CompileM.LocalService.importPulse) = _ at services
  simp only [List.mapM_cons,List.mapM_nil] at services
  cases first : CompileM.LocalService.importPulse imported <;> rw [first] at services
  · contradiction
  cases second : CompileM.LocalService.importPulse other <;> rw [second] at services
  · contradiction
  cases services
  unfold CompileM.LocalService.importPulse at first second
  split at first <;> try contradiction
  split at second <;> try contradiction
  cases first
  cases second
  have client := congrArg (fun x : Except String (Object rack) => x.toOption.map (·.client)) ok
  have imports := congrArg (fun x : Except String (Object rack) => x.toOption.map (·.imports)) ok
  have table : obj.imports = #[imported,other] := by
    apply Option.some.inj
    refine imports.symm.trans ?_
    decide +kernel
  let blocks : Array LinkBlock := #[⟨Gap.emit .fixed 240,.call 6 1⟩,⟨Gap.emit .fixed 376,.call 5 2⟩,
    ⟨Gap.emit .fixed 226,.call 5 3⟩,⟨Gap.emit .fixed 236,.fallthrough 4⟩,⟨[],.haltHold⟩]
  have shape : obj.client = blocks := by
    apply Option.some.inj
    refine client.symm.trans ?_
    decide +kernel

  have sz : obj.client.size = 5 := by rw [shape];rfl
  refine ⟨?_,by rw [shape];rfl⟩
  refine .call other 1 240 rfl (by rw [table];rfl) (by decide) (by rw [shape];rfl) (by rw [sz];decide) rfl ?_
  refine .call imported 0 376 rfl (by rw [table];rfl) (by decide) (by rw [shape];rfl) (by rw [sz];decide) rfl ?_
  refine .call imported 0 226 rfl (by rw [table];rfl) (by decide) (by rw [shape];rfl) (by rw [sz];decide) rfl ?_
  exact .done 236 (by decide) (by rw [shape];rfl) (by rw [shape];rfl) sz rfl

private def start : Master.State := {rsm := 4,ext.board.ttl := 512}

private def expected : List ImageReplay.Event :=
  [⟨250,.ttl 512⟩,⟨350,.ttl 0⟩,⟨750,.ttl 256⟩,⟨850,.ttl 0⟩,⟨1100,.ttl 256⟩,⟨1200,.ttl 0⟩]

/-- No layout, entry, execution or provider-code hypothesis. The first
pin starts high. Even its repeated high must appear in the log. -/
theorem closed {obj : Object rack} {bindings im}
    (ok : Experiment.compile orderedCalls 0 = .ok obj) (link : obj.link bindings = .ok im) :
    ∃ n v, runImage im n start = some v ∧ Straight.Suspended v 4 ∧ v.wallClock = 1451 ∧
      Pipeline.RTMQ.Host.observed (Master.view v) = expected := by
  obtain ⟨plan,pc⟩ := layout ok
  have live : Live start 0 :=
    ⟨⟨⟨⟨⟨rfl,rfl,rfl,by decide +kernel⟩,rfl⟩,rfl,rfl,rfl⟩,
      by unfold linkReadable; decide +kernel⟩,rfl,rfl,rfl,by simp [start]⟩
  obtain ⟨_,_,_,_,n,v,run,stop,clock,trace⟩ :=
    Experiment.detached ok (region := region) rfl (by repeat constructor) order plan link live pc rfl
  have reference : Observation.latchTrace start.ext.board.ttl edits = some expected := by decide +kernel
  exact ⟨n,v,run,stop,clock,Option.some.inj (trace.symm.trans reference)⟩

end Order

private def callOrder : Except String Unit := do
  let obj ← Experiment.compile orderedCalls 0
  let a ← Source.MasterPulse.extract `Lab (burst (pin 8) (400·ns))
  let b ← Source.MasterPulse.extract `Lab (burst (pin 9) (400·ns))
  let im ← obj.link [⟨96,b⟩,⟨64,a⟩]
  let repeated ← ImageReplay.replay .master im Order.start 500
  unless repeated.events.toList == Order.expected && repeated.parkedAt == 1452 do
    throw s!"repeated pulse trace {repr repeated}"
  let tr ← ImageReplay.replay .master im {rsm := 4,ext.board := {}} 500
  let events := tr.events.toList.filterMap fun e => match e.output with
    | .ttl v => some (e.cycle,v.toNat)
    | _ => none
  unless obj.imports == #[imported,other] &&
      events == [(250,512),(350,0),(750,256),(850,0),(1100,256),(1200,0)] do
    throw s!"order {events}"
  let reject (why : String) (x : ProgramM rack Unit) := do
    match Experiment.compile x 0 with
    | .ok _ => throw s!"expected {why}"
    | .error msg => unless msg.contains why do throw s!"{why} got {msg}"
  reject "conflicting external references" (do
    call imported ()
    call {imported with completion := 125} ())
  reject "mixed local and imported code" (do
    par
      | call (burst (pin 9) (400·ns)) ()
      | call imported ())
  reject "imported width service requires a template caller" (do
    call imported ()
    imported.callFor ⟨"w",.duration 400·ns,.duration 2·us⟩ (.lit 400·ns))
  reject "expected one rigid island" (do
    call imported ()
    Source.EventSource.await (.message ⟨0,7⟩))
  reject "invalid timing" (call {imported with origin := 400} ())
  reject "register CALL requires a local entry" (do
    call imported ()
    callInto (burst (pin 9) (400·ns)) () ())
  let remote : Source.CommandImport rack := ⟨`Lab.step,0,2,1·us,{},"v1"⟩
  reject "command requires a deployment" (do call imported (); call remote ())
  reject "unsupported detached operation" (do call imported (); discard (wordVar 0 "local"))
  let dual : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.master,0,fun _ => 0⟩]⟩
  let first : Source.MasterPulse dual := ⟨`Lab.burst,0,rfl,8,10,100,124⟩
  let foreign : ProgramM dual Unit := do
    wait 1·us
    call first ()
    wait 1·us
    (TtlOut.master (r := dual) 1 (p := 10)).high
  unless (Experiment.compile foreign 0 matches .error "foreign board in single-board program") do
    throw "detached caller discarded foreign writes"
  unless (Experiment.compile foreign 1 matches .error "incompatible external signature") do
    throw "detached import owned by another board"
  let mixed : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.rwg .full,0,fun _ => 0⟩]⟩
  let localPin : Source.MasterPulse mixed := ⟨`Lab.burst,0,rfl,8,10,100,124⟩
  let rf : RfChan mixed := .onPort 1 .full 0
  let compound : ProgramM mixed Unit := do call localPin (); rf.reset
  unless (Experiment.compile compound 0 matches .error "RF compound requires an RWG board") do
    throw "detached RF compound reached scheduling"
  reject "no imported CALL" (wait 1·us)

def check : IO Unit := do
  IO.println s!"IC substitution client SHA-256={← IO.ofExcept checkSubstitution}"
  IO.ofExcept catalogOnly
  IO.ofExcept malformedCalls
  IO.ofExcept symbolic
  IO.ofExcept checkLink
  IO.ofExcept callOrder
  IO.ofExcept calibratedImport
  IO.ofExcept checkInterface
  IO.ofExcept checkProvider
  comparePlacement
  MonadProgramTest.check
  -- Replacing the 3 and 101 fused holds with NOP H recovers the v3.1.0 digests.
  for (n,expected) in [(2,"4607b516aa4f7543889c52678e5b7fbfaee68699c7618fa6f8d9fa11d29af37f"),
      (100,"8ea0e8af2ca654cff276940a1a9a40c2537129cf154fccb4b9f92a2ae59afc84")] do
    let (_,a) ← IO.ofExcept (CatSeq.compile (.single (0 : BoardId rack)) (repeated n))
    let .scheduled env _ := a.info | throw (IO.userError "expected scheduled CALLs")
    let pcs ← IO.ofExcept (targets a)
    let im := a.primary
    let hash := Artifact.sha256Hex im
    unless (env 0).functions.size == 1 && pcs.length == n && pcs.eraseDups.length == 1 &&
        hash == expected do throw (IO.userError s!"N={n} entries={pcs} digest={hash}")
    IO.println s!"E34-02 N={n} bodies=1 CALLs={pcs.length} PCs={pcs.eraseDups} words={im.size} SHA-256={hash}"
  let (_,a) ← IO.ofExcept (CatSeq.compile (.single (0 : BoardId rack)) distinct)
  let .scheduled env _ := a.info | throw (IO.userError "expected scheduled CALLs")
  let pcs ← IO.ofExcept (targets a)
  let tr ← IO.ofExcept (ImageReplay.replay .master (a.primary) {rsm := 4,ext.board := {}} 500)
  let edges := tr.events.toList.filterMap fun event => match event.output with
    | .ttl word => some (event.cycle,word.toNat)
    | _ => none
  let [(a0,256),(b0,0),(a1,512),(b1,0),(a2,256),(b2,0)] := edges
    | throw (IO.userError s!"wrong TTL effects {edges}")
  unless pcs.eraseDups.length == 3 && (env 0).functions.size == 3 &&
      [b0-a0,b1-a1,b2-a2] == [100,100,200] do throw (IO.userError s!"wrong specialization {pcs} {edges}")
  IO.println s!"E34-02 distinct PCs={pcs} L0 TTL events={edges} widths=[100, 100, 200]"

end Tests.ErgonomicCall
