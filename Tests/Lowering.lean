import Tests.MachineFixture
import Tests.Host
import CatSeq.DSL.RTDef

/-! ADR 27. Compare public admission and actual captured words. Only
execution-contract differences have separate expected outcomes. -/
namespace Tests.Lowering
open CatSeq CatSeq.Template RTMQ.IR RTMQ.Spec RTMQ.Lowering Host
open Pipeline.RTMQ.Onboard RTMQ.Controller.Onboard

private def addr : AddressMap rack := ⟨fun i => ⟨0,if i.val == 0 then 0 else 2⟩,by decide⟩
private def c : RfChan rack := .onPort 1 .full 0
private def sib : RfChan rack := .onPort 1 .full 0 1
private def gate : TtlOut rack := .rwg 1 .full rfl 0
private def pin : TtlOut rack := .master 0 rfl 8
private def trig : TrigIn rack := {board := 0, source := .trg1}
private abbrev B := Source.Builder rack {schema := Schema.empty} Unit

private def admission (label : String) (p : ProgramM rack Unit) (t : B)
    (failure : Option String) : Except String Unit := do
  let fab ← SyncFabric.ofRoutes fabric.master (Barrier.receivers fabric) ⟨65535,by decide⟩
    fabric.tag fabric.pulsePin
  let b ← Schema.empty.bind []
  let test {α} (name : String) (expected : Option String) (result : Except String α) := do
    match result,expected with
    | .ok _,none => pure ()
    | .ok _,some _ => throw s!"{label}: {name} unexpectedly accepted"
    | .error e,some cause => unless e.contains cause do throw s!"{label}: {name}: {e}"
    | .error e,none => throw s!"{label}: {name}: {e}"
  test "point" failure (CatSeq.compile fab p)
  test "Host" failure (Pipeline.RTMQ.Host.compileTemplate fabric t b)
  test "Onboard" failure (compileTemplate 37 fabric addr t)

private def compareAdmission (label : String) (p : Sequence rack) (failure : Option String := none) :=
  admission label p p failure

private def siblingGates : Except String Unit := do
  let other : RfChan rack := .onPort 1 .full 1
  let delayed : RfChan rack := .onPort {board := 1,pdmDelay := 3500·ns} .full 1
  let ramp (target : RfChan rack) : Sequence rack := do
    wait 1·us
    target.set 1·MHz 0.25·FS
    wait 1·us
    target.rampFreq 4·MHz 2·us
    wait 1·us
  for (a,b) in [(c,other),(other,c)] do
    compareAdmission "sibling mute" (do wait 1·us; b.on; ramp a) (some "port")
    compareAdmission "open after sibling" (do wait 1·us; b.on; wait 400·ns; a.on; ramp a)
  compareAdmission "calibrated sibling" (do wait 1·us; ramp c; delayed.on) (some "port")

private def cuts : Except String Unit := do
  let check (before after : Sequence rack) (failure : Option String) : Except String Unit :=
    admission "trigger" (do before; waitTrigger trig; after)
      (do before; waitTrigger trig; after) failure
  let closed : Sequence rack := do c.off; wait 1·us
  let start : Sequence rack := do c.set 10·MHz 0.25·FS; wait 1·us
  let ramp : Sequence rack := do c.rampFreq 12·MHz 5·us; wait 1·us
  -- The clock restarts at a cut. Device state persists.
  let sibling : RfChan rack := .onPort 1 .full 1
  check (do sibling.on; wait 1·us) (do start; ramp) (some "port")
  check closed (do start; ramp) (some "port")
  check closed (do c.on; wait 1·us; start; ramp) none
  check start ramp none
  check (do c.on; wait 1·us) (do wait 1·us; c.off) none

private def captures (events : Array ImageReplay.Event) := events.toList.filterMap fun e => do
  let .capture _ lanes := e.output | none
  let row ← lanes[0]?
  return (e.cycle, row[1], row[2])

private def aliasCase : Sequence rack := do
  c.set 10·MHz 0.25·FS
  wait 1·us
  c.set 10.000000001·MHz 0.25·FS
  wait 1·us
  c.set 0·MHz 0·FS
  wait 1·us

private abbrev calibrated (delay : Nat → Nat) (caps : RwgCaps := .full) : Rig :=
  ⟨#[⟨.master,1,fun _ => 2⟩,⟨.rwg caps,4,delay⟩]⟩

private def pointEvents {delay : Nat → Nat} {caps : RwgCaps} (p : ProgramM (calibrated delay caps) Unit)
    (passes : Nat := 1) : Except String (Array ImageReplay.Event × Nat) := do
  let (_, .island m,env) ← (ProgramM.lower p).runRTProgram (master := some 0)
    | throw "expected a single island"
  let u : ImageReplay.Machine (.rwg caps) := {ext.board.markOwned := 0, rsm := 4}
  let plan ← (IslandScheduler.prepareDetailed .loopFixed3Word m 1 (env 1).functions 0 0).mapError (·.render)
  let some ⟨ref,_⟩ := IslandChecker.check plan 0 u | throw "point plan failed"
  let point ← ImageReplay.replay _ ref u (passes * ref.size)
  return (point.events,point.parkedAt)

private def boundEvents {delay : Nat → Nat} {caps : RwgCaps} {schema : Schema}
    (t : Source.Builder (calibrated delay caps) {schema} Unit)
    (initial : List (String × Template.Value)) (park : Nat)
    (change : Option (List (String × Template.Value) × Array ImageReplay.Event × Nat) := none)
    (folded := true) : Except String (Array ImageReplay.Event) := do
  let fabric : BroadcastPlan (calibrated delay caps) :=
    ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
  let addr : AddressMap (calibrated delay caps) := ⟨fun i => ⟨0,if i.val == 0 then 0 else 2⟩,by exact addr.2⟩
  let u : ImageReplay.Machine (.rwg caps) := {ext.board.markOwned := 0, rsm := 4}
  let (_,s) ← Source.Builder.prepare t 0 rfl
  let host ← Pipeline.RTMQ.Host.compile s schema.lowerBinding
  let program ← compile 37 fabric addr s
  unless (← program.image 1).plan.inputs.isEmpty == folded do throw "incorrect dynamic operand footprint"
  let key : Session := ⟨37,9⟩
  let entry : Replay.Fleet (calibrated delay caps) := fun
    | ⟨0,_⟩ => {ext.board := {}}
    | ⟨1,_⟩ => {ext.board.markOwned := 0}
  let idle : IdleInvariant (calibrated delay caps) := {board := fun _ => {pins := ⟨-1,0⟩}}
  let rt ← Replay.install program key idle entry
  let submit (host : Pipeline.RTMQ.Host.Shot (calibrated delay caps) schema) (rt : Replay.Runtime program)
      (epoch : Nat) (args : List (String × Template.Value)) (park : Nat) := do
    let host := (host.bind (← schema.bind args)).materialize
    let im := host.boards[1].2.data
    let h ← ImageReplay.replay _ im u im.size
    unless park == h.parkedAt do throw "point/Host duration drift"
    let (next,reply) := Replay.submit rt {session := key, run := 42, epoch, count := 1} args
    let (_,#[#[_,obs]]) ← reply | throw "no reply"
    unless obs.events == h.events && obs.elapsed+2 == h.parkedAt do throw "Host/Onboard drift"
    return (host,next,h.events)
  let (first,live,events) ← submit host rt 1 initial park
  if let some (args,expected,duration) := change then
    -- One live session. Restoring the original binding must undo the patch.
    let (patched,changed,actual) ← submit first live 2 args duration
    unless actual == expected do throw "patched point/Host event drift"
    let (restored,_,again) ← submit patched changed 3 initial park
    unless again == events && restored.boards[1].2.data == first.boards[1].2.data do
      throw "restored binding retained a stale patch"
  return events

private def images {delay : Nat → Nat} (p : Sequence (calibrated delay)) :
    Except String (Array ImageReplay.Event × Array ImageReplay.Event) := do
  let (events,park) ← pointEvents p
  let actual ← boundEvents (p : Source.Builder (calibrated delay) {schema := Schema.empty} Unit) [] park
  return (events,actual)

private def sibling (f : Freq) : Sequence rack := do
  c.on
  wait 1·us
  c.set 10·MHz 0.25·FS
  wait 1·us
  par
  | c.rampFreq f 5·us
  | do wait 2·us; sib.set 12·MHz 0.25·FS

private def rf : Except String Unit := do
  -- Same FTW despite different physical endpoints. Include the following write.
  let (a,b) ← images aliasCase
  let f : Word := 0x0a3d70a4
  unless a == b &&
      captures b == [(22,0xf1000000,f),(272,0,f),(522,0x11000000,0)] do
    throw "unexpected alias capture"
  let some cold := b.toList.findSome? fun e => do
    let .capture 0 lanes := e.output | none
    lanes[0]?
    | throw "missing cold capture"
  unless cold[6] == 0xf1000000 && cold[7] == 0x20000 &&
      [3,4,5,8,9,10].all (fun i => cold[i]! == 0) do
    throw "cold capture did not reload both axes and clear every derivative"
  compareAdmission "flat sibling" (sibling 10·MHz)
  compareAdmission "live sibling" (sibling 11·MHz) (some "sibling SBG")
  for hi in [10·MHz,11·MHz] do
    let s ← Schema.create [⟨"f", .frequency 10·MHz, .frequency hi⟩]
    let f ← Source.Expr.parameter {schema := s} "f" .frequency
    let p : Source.Builder rack {schema := s} Unit := do
      c.on
      wait 1·us
      c.set 10·MHz 0.25·FS
      wait 1·us
      par
      | c.rampFreqFor f (.lit 5·us)
      | do wait 2·us; sib.set 12·MHz 0.25·FS
    match Source.Builder.prepare p 0 rfl with
    | .error e => unless hi != 10·MHz && e.contains "live sibling" do throw e
    | .ok _ => unless hi == 10·MHz do throw "missed potential sibling conflict"

private def dense (n : Nat) : Sequence rack := do
  c.set 10·MHz 0.25·FS
  wait ⟨n⟩
  c.set 10·MHz 0.25·FS
  wait 1·us
  c.set 0·MHz 0·FS
  wait 1·us

private def interleaved (n : Nat) : Sequence rack := do
  gate.high
  wait ⟨n⟩
  c.set 10·MHz 0.25·FS
  wait 1·us
  c.set 0·MHz 0·FS
  wait 1·us
  gate.low
  wait 1·us

private def placement : Except String Unit := do
  let accepted (label : String) (p : Sequence rack) : Except String Unit := do
    compareAdmission label p
    let (a,b) ← images p
    unless a == b do throw s!"{label}: placement drift"
  compareAdmission "dense 18" (dense 18)
    (some "sourceTick=18 calibratedIssueCycle=45 blocker=preload bandwidth availableCycles=4 requiredCycles=5")
  for n in [19,35,36] do accepted s!"dense {n}" (dense n)
  for n in [1,23] do accepted s!"interleaved {n}" (interleaved n)

private def timers : Except String Unit := do
  for n in [10,11,12] do
    let s ← Schema.create [⟨"w", .duration ⟨n⟩, .duration ⟨n+2⟩⟩]
    let w ← Source.Expr.parameter {schema := s} "w" .duration
    let t : Source.Builder rack {schema := s} Unit := do
      wait 1·us
      pin.pulseFor w
      wait 1·us
    let b ← s.bind [("w", .duration ⟨n⟩)]
    let host := Pipeline.RTMQ.Host.compileTemplate fabric t b
    let onboard := compileTemplate 37 fabric addr t
    -- Pulse width includes one issue slot. The two arm forms differ by a tick.
    unless host.isOk == decide (n ≥ 12) && onboard.isOk == decide (n ≥ 11) do
      throw "variable TIM boundary"

-- ADR 28. These checks reproduce known divergences on 654099b.
-- Replace the affected expectations as each decision is migrated.
namespace Baseline

private def rejected {α} (why : String) (x : Except String α) : Except String Unit := do
  match x with
  | .error msg => unless msg.contains why do throw s!"expected {why}, got {msg}"
  | .ok _ => throw s!"expected rejection: {why}"

private abbrev f1Rack := calibrated (fun _ => 3) .f1
private def f1Lane : RfChan f1Rack := .onPort 1 .f1 0 (ampRampCapable := false)

private def f1Sweep (f : Freq) : Sequence f1Rack := do
  f1Lane.on
  wait 1·us
  f1Lane.set 10·MHz 0.25·FS
  wait 1·us
  f1Lane.ramp f 0.25·FS 2·us
  wait 1·us
  f1Lane.set 0·MHz 0·FS
  wait 1·us
  f1Lane.off

rtdef f1Call (f : Freq) : Source.Callable f1Rack [] [] := do f1Sweep f

private def checkOrders : Except String Unit := do
  let point : Sequence f1Rack := do wait 1·us; f1Sweep 10·MHz; wait 1·us
  let (ref,park) ← pointEvents (caps := .f1) point
  let (called,_) ← pointEvents (delay := fun _ => 3) (caps := .f1)
    (do wait 1·us; call (f1Call 10·MHz) (); wait 1·us)
  let bound ← boundEvents (caps := .f1)
    (point : Source.Builder f1Rack {schema := Schema.empty} Unit) [] park
  let rows (events : Array ImageReplay.Event) := events.toList.filterMap fun e => do
    let .capture _ lanes := e.output | none
    return (e.cycle,lanes)
  unless ref == bound && rows ref == rows called do throw "F1 flat capture drift"
  let controls := (rows bound).filterMap fun (t,xs) => do
    let x ← xs[0]?
    return (t,x[1],x[6])
  unless controls == [(493,0x11000000,0x11000000),(743,0,0),(1243,0,0),
      (1493,0x11000000,0x11000000)] do throw s!"flat F1 lost an edge {controls}"
  rejected "tone exceeds RWG ramp capability"
    (pointEvents (caps := .f1) (f1Sweep 11·MHz))
  rejected "tone exceeds RWG ramp capability"
    (pointEvents (delay := fun _ => 3) (caps := .f1) (do wait 1·us; call (f1Call 11·MHz) ()))
  let dynamic (s : Schema) : Except String (Source.Builder f1Rack {schema := s} Unit) := do
    let f ← Source.Expr.parameter {schema:=s} "f" .frequency
    let a ← Source.Expr.parameter {schema:=s} "a" .amplitude
    return do
      wait 1·us
      f1Lane.on
      wait 1·us
      f1Lane.set 10·MHz 0.25·FS
      wait 1·us
      f1Lane.ramp f a 2·us
      wait 1·us
      f1Lane.set 0·MHz 0·FS
      wait 1·us
      f1Lane.off
      wait 1·us
  let schema (f : Freq) (a : Amp) := Schema.create
    [⟨"f",.frequency 10·MHz,.frequency f⟩,⟨"a",.amplitude 0.25·FS,.amplitude a⟩]
  let singleton ← dynamic (← schema 10·MHz 0.25·FS)
  let args := [("f",Template.Value.frequency 10·MHz),("a",.amplitude 0.25·FS)]
  let test ← boundEvents (caps := .f1) singleton args park
  unless test == ref do throw "singleton flat F1 drift"
  let varyingF ← dynamic (← schema 11·MHz 0.25·FS)
  -- The 1 mHz difference aliases to one FTW, but still requests
  -- a physical slope. No binding is sampled to decide capability.
  let close ← dynamic (← schema 10.000000001·MHz 0.25·FS)
  let varyingA ← dynamic (← schema 10·MHz 0.5·FS)
  rejected "tone exceeds RWG ramp capability" (← close.run).2.compile
  rejected "tone exceeds RWG ramp capability" (← varyingF.run).2.compile
  rejected "amplitude ramps unsupported" (← varyingA.run).2.compile
  let limited := {c with ampRampCapable := false}
  let freqOnly (s : Schema) : Except String Unit := do
    let a ← Source.Expr.parameter {schema:=s} "a" .amplitude
    let seq : Source.Builder rack {schema:=s} Unit := do
      limited.on
      wait 1·us
      limited.set 10·MHz 0.25·FS
      wait 1·us
      limited.ramp 11·MHz a 2·us
      wait 1·us
    discard (← seq.run).2.compile
  freqOnly (← schema 11·MHz 0.25·FS)
  rejected "amplitude ramps unsupported" (freqOnly (← schema 11·MHz 0.5·FS))

private def domain (bus : BroadcastPlan r) :=
  SyncFabric.ofRoutes bus.master (Barrier.receivers bus) ⟨65535,by decide⟩ bus.tag bus.pulsePin

private def probe (same : Bool) : Sequence rack := do
  c.set 10·MHz 0.25·FS
  wait 1·us
  let other : RfChan rack := .onPort 1 .full 0 (passFactor := 2)
  if same then other.update { freq? := some 10·MHz }
  else other.rampFreq 11·MHz 5·us
  wait 1·us
  c.set 0·MHz 0·FS
  wait 1·us


private def inspectRebind (master worker : Array Word) : Except String Unit := do
  let mut m : ImageReplay.Machine .master := {ext.board := {}}
  for _ in [:master.size] do
    if m.holdAt.isSome then
      let some next := triggerGpioWakeup m 5000 1 | throw "trigger failed"
      m := next
    let some next := fetchStep master m | throw "master failed"
    m := next
  let frames := m.ext.sent.reverse
  let mut w : ImageReplay.Machine (.rwg .full) := {ext.board.markOwned := 0}
  let mut received := 0
  for _ in [:worker.size] do
    if w.holdAt.isSome then
      let some frame := frames[received]? | throw "missing barrier"
      let some next := ProgramCFG.deliverFrame fabric.tag fabric.destination (fabric.route 1 (by decide)) frame w
        | throw "barrier delivery failed"
      w := next
      received := received + 1
    let some next := fetchStep worker w | throw "RWG failed"
    w := next
  let some (some row) := w.ext.board.captured[0]? | throw "missing capture"
  unless received == 2 && row[1] == 0xf1000000 && row[2] == 0x147ae148 && row[6] == 0xf1000000 do
    throw "rebind did not reload both axes and the doubled FTW"

private def boundRebind (hi : Amp) : Except String Unit := do
  let s ← Schema.create [⟨"a",.amplitude 0·FS,.amplitude hi⟩]
  let a ← Source.Expr.parameter {schema := s} "a" .amplitude
  let other : RfChan rack := .onPort 1 .full 0 (passFactor := 2)
  let t : Source.Builder rack {schema := s} Unit := do
    c.set 0·MHz a
    wait 1·us
    c.off
    wait 1·us
    waitTrigger trig
    other.set 10·MHz 0.2·FS
    wait 1·us
    other.on
    wait 1·us
  let (_,host) ← Pipeline.RTMQ.Host.compileTemplate fabric t s.lowerBinding
  inspectRebind host.boards[0].2.data host.boards[1].2.data

private def aliases : Except String Unit := do
  for patch in [true,false] do
    let p : Sequence rack := probe patch
    compareAdmission "CE1" p (some "inconsistent physical calibration")
  let other : RfChan rack := .onPort 1 .full 0 (passFactor := 2)
  let cross : ProgramM rack Unit := do
    c.set 10·MHz 0.25·FS
    wait 1·us
    waitTrigger trig
    other.set 11·MHz 0.2·FS
  rejected "inconsistent physical calibration" (CatSeq.compile (← domain fabric) cross)
  let crossT : B := do
    c.set 10·MHz 0.25·FS
    wait 1·us
    waitTrigger trig
    other.set 11·MHz 0.2·FS
  rejected "inconsistent physical calibration"
    (Pipeline.RTMQ.Host.compileTemplate fabric crossT (← Schema.empty.bind []))

  let park : Sequence rack := do
    c.set 0·MHz 0·FS
    wait 1·us
    c.off
    wait 1·us
  let rebind : Sequence rack := do
    other.set 10·MHz 0.2·FS
    wait 1·us
    other.on
    wait 1·us
  compareAdmission "no rebind inside the epoch" (do park; rebind)
    (some "inconsistent physical calibration")
  admission "park and rebind" (do park; waitTrigger trig; rebind)
    (do park; waitTrigger trig; rebind) none
  let point ← compileSeqLinked fabric (do park; waitTrigger trig; rebind)
  let (_,host) ← Pipeline.RTMQ.Host.compileTemplate fabric
    (show B from do park; waitTrigger trig; rebind) (← Schema.empty.bind [])
  inspectRebind (point.imagesAt 0 0) (point.imagesAt 0 1)
  inspectRebind host.boards[0].2.data host.boards[1].2.data
  let bad := "inconsistent physical calibration"
  let across (prior next : Sequence rack) (why : String) :=
    admission "invalid rebind" (do prior; waitTrigger trig; next)
      (do prior; waitTrigger trig; next) (some why)
  across (do c.set 0·MHz 0.2·FS; wait 1·us; c.off; wait 1·us) rebind bad
  across (do c.on; wait 1·us; c.set 0·MHz 0·FS; wait 1·us) rebind bad
  across (do c.set 0·MHz 0·FS (phaseReset := true); wait 1·us; c.off; wait 1·us) rebind bad
  boundRebind 0·FS
  rejected bad (boundRebind 0.1·FS)
  across park (do other.set 10·MHz 0.25·FS; other.rampFreq 11·MHz 1·us)
    "a parked rebind requires a physical capture"
  across park (do other.update {freq? := some 11·MHz}) bad
  across park (do
    wait 1·us
    other.set 10·MHz 0.2·FS
    lead 1·us do sib.on
    wait 1·us) "physically parked"
  let branch : CompileM rack Unit := do
    ProgramM.lower park
    CompileM.constBranch (ProgramM.lower rebind) (pure ())
  rejected bad (branch.runRTProgram (master := some 0))
  for alias in [{c with pdmDelay := 40·ns},{c with ampRampCapable := false},
      {c with markPin := some 1},{c with idleTone := ⟨1·MHz,0·FS,.zero,false⟩},
      {c with safety := .keepNominal (0.1·FS)}] do
    compareAdmission "handle mismatch" (do
      c.set 10·MHz 0.25·FS
      wait 1·us
      alias.update {freq? := some 10·MHz}) (some bad)
  let bank : RfBank rack 2 := .onPort 1 .full 0
  let alias := {sib with passFactor := 2,passPositive := by decide}
  compareAdmission "bank identity" (do bank.on; wait 1·us; alias.set 10·MHz 0.25·FS) (some bad)
  compareAdmission "late ramp gate" (do
    c.off
    wait 1·us
    c.set 10·MHz 0.25·FS
    wait 1·us
    lag 10·us do c.on
    c.rampFreq 12·MHz 5·us
    wait 10·us) (some "out-of-order endpoint access")
  let width : Source.MasterPulse rack := ⟨`Lab.gate,0,rfl,8,13,100,124⟩
  let pulsePin : TtlOut rack := {pin with lead := 20·ns}
  let called : ProgramM rack Unit := do
    pulsePin.high
    wait 1·us
    call width ()
    wait 1·us
  rejected bad (Experiment.compile called 0)
  let reversedImport : ProgramM rack Unit := do
    wait 2·us
    pin.high
    lead 1·us do call width ()
    wait 1·us
  rejected "out-of-order endpoint access" (Experiment.compile reversedImport 0)
  let templ : B := do
    pulsePin.high
    wait 1·us
    width.callFor ⟨"w",.duration 400·ns,.duration 2·us⟩ (.lit 400·ns)
    wait 1·us
  rejected bad (Source.Builder.prepare templ 0 rfl)
  let t := {gate with lead := 200·ns}
  compareAdmission "TTL inversion" (do gate.high; wait 40·ns; t.low; wait 1·us)
    (some "inconsistent physical calibration")

private def fast : RfChan rack := .onPort ⟨1,0,0⟩ .full 0
private def slow : RfChan rack := .onPort ⟨1,100·ns,0⟩ .full 0
private def delayed : RfChan rack := .onPort ⟨1,0,200·ns⟩ .full 0
private def reorderGate : Sequence rack := do
  fast.on
  wait 40·ns
  slow.off
  wait 1·us

private def reorderCapture : Sequence rack := do
  fast.on
  wait 1·us
  fast.set 10·MHz 0.25·FS
  wait 40·ns
  delayed.set 10·MHz 0.25·FS
  wait 1·us

private def parked : Sequence rack := do
  reorderCapture
  fast.set 0·MHz 0·FS
  wait 1·us
  fast.off
  wait 1·us

private def delayedSibling : RfChan rack := .onPort {board := 1,pdmDelay := 100·ns} .full 0 1
private def bankPair : RfBank rack 2 := .onPort 1 .full 0
private def twice : RfChan rack := .onPort 1 .full 0 1 (passFactor := 2)
private def gateMix : Sequence rack := do
  c.on
  wait 1·us
  delayedSibling.off
  wait 1·us

private def bankMix (lane : RfChan rack) : Sequence rack := do
  bankPair.on
  wait 1·us
  lane.set 10·MHz 0.25·FS
  wait 1·us

rtdef gateConflict : Source.Callable rack [] [] := do gateMix
rtdef bankConflict : Source.Callable rack [] [] := do bankMix twice
rtdef bankOk : Source.Callable rack [] [] := do bankMix sib
rtdef closeLate := do delayedSibling.off
rtdef splitPorts := fun (flag : .bit) => do
  Source.Builder.choose (.flag flag) (do c.on; wait 1·us) (do delayedSibling.off; wait 1·us)

rtdef chooseSafety (a b : RfChan r) := fun (flag : .bit) => do
  Source.Builder.choose (.flag flag)
    (do a.set 10·MHz 0.3·FS; wait 1·us)
    (do b.set 10·MHz 0.3·FS; wait 1·us)

rtdef delayedPulse := do
  delayedSibling.on
  wait 1·us
  delayedSibling.off
  wait 1·us

rtdef setLevel (ch : RfChan r) (level : Amp) := do
  ch.set 10·MHz level
  wait 1·us

rtdef echo : Source.Callable rack [("x",.bit)] [.bit] :=
  fun (x : .bit) => do return x

private def secondOwner : Sequence rack := do
  let bank := {bankPair with safety := .keepNominal (0.1·FS)}
  sib.on
  wait 1·us
  sib.set 10·MHz 0·FS
  wait 1·us
  bank.on
  wait 1·us

rtdef bankOwner : Source.Callable rack [] [] := do secondOwner

private def residentBase := {c with safety := .keepNominal 0.2·FS}

private def inheritCarrier (ch : RfChan rack) (ramp : Bool) : Sequence rack := do
  residentBase.on
  wait 1·us
  residentBase.set 10·MHz 0.25·FS
  wait 1·us
  if ramp then ch.rampFreq 11·MHz 2·us
  else ch.update {}
  wait 1·us

rtdef inheritCall (ch : RfChan rack) (ramp : Bool) : Source.Callable rack [] [] := do
  inheritCarrier ch ramp

-- Adapter-level witness. Surface rtdef currently supplies only commit
-- rows with a natural desired time.
private def packetOrder : Except String Unit := do
  let stage (j : Fin 128) (label : String) :
      Device.Row Int (RTDefinition.Material (.rwg .full)) (.rwg .full) :=
    {timed := TimedOp.project rack.boards[c.board] 0 107 (.prepare j)
        (.peripheral (.rwgStage j {}))
     label, attachments := [([.constant (.arg 0) 11,.constant (.arg 1) 12],.arg 0)]
     present := by simp, stages := [(j,⟨false,false⟩)]}
  let commit (t : Int) : Device.Row Int (RTDefinition.Material (.rwg .full)) (.rwg .full) :=
    {timed := TimedOp.project rack.boards[c.board] 0 t .commit (.peripheral (.rwgCommit 1 0 0 0))
     label := "commit", attachments := [([],.arg 0)],present := by simp, authorized := fun _ => true}
  let reg (t : Nat) (label : String) : RTMQ.Placement.Packet (.rwg .full) :=
    ⟨t,0,label,0,[],.constant (.arg 0) 1,0⟩
  let (jobs,_) ← (RTDefinition.resolvePackets c.board {}
    [commit 107,stage 0 "first",stage 1 "second"] [reg 101 "late",reg 99 "early"]).run {}
  unless jobs.map (fun p => (RTDefinition.atIssue p,p.label)) ==
      [(99,"early"),(100,"first"),(100,"second"),(100,"commit"),(101,"late")] do
    throw s!"lost preparation order {jobs.map (·.label)}"
  let prep := jobs.flatMap fun p => p.before.filterMap fun
    | .constant _ v => some v
    | _ => none
  unless prep == [11,12,11,12] do throw "lost preparation statements"
  let (early,_) ← (RTDefinition.resolvePackets c.board {} [commit 0] []).run {}
  unless early.map RTDefinition.atIssue == [-7] do throw "lost calibrated lead"
  match (RTDefinition.resolvePackets c.board {} [commit (-1)] []).run {} with
  | .error "negative peripheral target time" => pure ()
  | _ => throw "accepted negative target time"

private def carrierReads : Except String Unit := do
  let fab ← domain fabric
  let changed := {c with safety := .keepNominal 0.2·FS (some 1·us)}
  let stronger := {c with safety := .keepNominal 0.23·FS}
  for ramp in [false,true] do
    let linked (x : RfChan rack) := CatSeq.compile fab (do
      wait 1·us
      call (inheritCall x ramp) ()
      wait 1·us)
    for ch in [changed,c] do
      rejected "RF tone shadow is unknown" (CatSeq.compile fab (inheritCarrier ch ramp))
      rejected "unknown RF tone" (inheritCall ch ramp).project
      rejected "unknown RF tone" (linked ch)
    discard (CatSeq.compile fab (inheritCarrier stronger ramp))
    discard (inheritCall stronger ramp).project
    discard (linked stronger)
  let t : StaticTone := {freq := 10·MHz,amp := 0.25·FS}
  let (_,entry) ← (ProgramM.lower do residentBase.on; wait 1·us).run {}
  let write (x : RfChan rack) := CompileM.writeTone x t *> CompileM.Core.wait 1·us
  let both := CompileM.constBranch (write residentBase) (write changed)
  rejected "RF tone shadow is unknown" ((both *> CompileM.updateTone residentBase {}).run entry)
  let (_,common) ← (CompileM.constBranch (write residentBase) (write stronger)).run entry
  discard ((CompileM.updateTone residentBase {}).run common)
  rejected "uncommitted RF tone" ((CompileM.stageStatic changed t *> CompileM.updateTone residentBase {}).run common)
  rejected "protected tone amplitude" ((CompileM.updateTone {c with safety := .keepNominal 0.3·FS} {}).run common)
  let (_,pending) ← (CompileM.stageStatic changed t).run common
  let (_,done) ← (CompileM.commitPort changed).run pending
  rejected "RF tone shadow is unknown" ((CompileM.updateTone residentBase {}).run done)
  discard ((CompileM.updateTone changed {}).run done)

private def residentClaims : Except String Unit := do
  carrierReads
  packetOrder
  let bad := "inconsistent physical calibration"
  let noEntry := "requires a resident port entry contract"
  let res := {c with safety := .keepNominal (0.1·FS)}
  let high := {c with safety := .keepNominal (0.25·FS)}
  let key := WireEndpoint.generator c.board c.sbg
  let entry : RfClaims rack := {resident := EndpointMap.insert {} (.rwgPdm c.board c.port) ()}
  for (a,b) in [(c,res),(res,c)] do
    rejected bad (chooseSafety a b).project
    discard ((chooseSafety a b).project entry)
  for (a,b) in [(high,res),(res,high)] do
    let p ← (chooseSafety a b).project
    unless p.claims.floors.lookup key == some (0.25·FS : Amp).toAp0.toNat do
      throw "lost the stronger branch floor"
  rejected noEntry (Source.BoardSelection.claim {} {} (.fixed 1·us : Time Schema.empty)
    (.rf res (.update {})))
  for (ch,amp) in [(res,0.25·FS),(c,0·FS)] do
    let t : B := do
      res.set 10·MHz 0.25·FS
      wait 1·us
      ch.set 10·MHz amp
      wait 1·us
    rejected noEntry (Source.Builder.prepare t 0 rfl)
  compareAdmission "unprotected bank sibling" secondOwner (some bad)
  rejected bad bankOwner.project
  let low := setLevel res 0.2·FS
  let raise := setLevel high 0.3·FS
  let (_,prior) ← (ProgramM.lower do call low (); call low ()).run {}
  unless prior.families.length == 1 do throw "expected one reusable resident family"
  let (_,next) ← (ProgramM.lower do call raise ()).run prior
  unless next.families.length == 2 do throw "missing stronger resident family"
  rejected "protected tone amplitude" ((ProgramM.lower do call low ()).run next)

private def siblingGate : RfChan rack := .onPort 1 .full 1

rtdef splitSibling := do
  Source.Builder.choose (.flag (.lit true))
    (do siblingGate.on; wait 1·us)
    (do siblingGate.off; wait 1·us)

private def opaqueWrite : CompileM rack Unit := do
  let h ← Tests.MachineFixture.subroutine 1 0 (do SubM.ret []) [.generator 1 0]
  CompileM.runIsoSubroutine h
  CompileM.Core.wait 1·us

private def cancellations (weak strong : CompileM rack Unit) : Except String Unit := do
  let (_,pre) ← weak.run {}
  let keep := fun (_ : Unit) => (none : Option Unit)
  let cancel := fun (_ : Unit) => some ()
  for (left,right) in [(cancel,keep),(keep,cancel)] do
    let (_,exit) ← (CompileM.parWith strong strong left right).run pre
    let key := WireEndpoint.generator c.board c.sbg
    unless exit.rf.uses.lanes.lookup key == some (some (0.2·FS : Amp).toAp0.toNat) &&
        exit.rf.floors.lookup key == some (0.1·FS : Amp).toAp0.toNat do
      throw "cancellation leaked or lost RF observations"

private def branchClaims : Except String Unit := do
  let weak := {c with safety := .keepNominal (0.1·FS)}
  let high := {c with safety := .keepNominal (0.25·FS)}
  let step (ch : RfChan rack) (amp : Amp) : Sequence rack := do
    wait 1·us
    ch.set 10·MHz amp
    wait 1·us
  let right := ProgramM.lower (step high 0.3·FS)
  let both (left : CompileM rack Unit) (why : String) : Except String Unit := do
    rejected why ((CompileM.constBranch left right).run {})
    rejected why ((CompileM.constBranch right left).run {})
  both (ProgramM.lower (step c 0.2·FS)) "inconsistent physical calibration"
  let violation := "branch violates protected tone amplitude or port"
  both (ProgramM.lower (step weak 0.2·FS)) violation
  both (ProgramM.lower do step weak 0.2·FS; step weak 0.3·FS) violation
  both (ProgramM.lower do step weak 0.3·FS; weak.set 10·MHz 0.3·FS (phaseReset := true)) "phase reset"
  both (ProgramM.lower do wait 1·us; call (setLevel weak 0.2·FS) (); wait 1·us) violation
  both (ProgramM.lower do sib.off; wait 1·us; sib.on; wait 1·us) violation
  -- The other selector is implicitly closed by the full PDM word.
  both (ProgramM.lower do siblingGate.on; wait 1·us) violation
  discard ((CompileM.constBranch (pure ()) right *> ProgramM.lower
    (do wait 1·us; call (setLevel high 0.3·FS) ())).run {})
  let fork : ProgramM rack Unit := do
    par
    | do step weak 0.2·FS; step weak 0.3·FS
    | do pin.high; wait 1·us
  both (ProgramM.lower fork) violation
  let poly : ProgramM rack Unit := do
    step weak 0.3·FS
    weak.rampAmp 0.2·FS 4·us
    wait 1·us
    step weak 0.3·FS
  both (ProgramM.lower poly) violation
  let safe := ProgramM.lower (step weak 0.3·FS)
  let declare : CompileM rack Unit := Bundle.protect high
  let below := ProgramM.lower (step weak 0.2·FS)
  cancellations below right
  -- The missing diamond boundary must be rejected before reading offsets.
  let split := ProgramM.lower (r := rack) do wait 1·us; call splitSibling (); wait 1·us
  both split "nonisochronous runtime function"
  let entry := ProgramM.lower (do c.on; wait 1·us; step c 0.3·FS)
  let conflict := "inconsistent physical calibration"
  rejected conflict ((entry *> right).run {})
  rejected conflict ((entry *> CompileM.par right (pure ())).run {})
  rejected conflict ((entry *> CompileM.constBranch right (pure ())).run {})
  for act in [opaqueWrite,safe *> opaqueWrite,opaqueWrite *> safe] do
    discard (act.run {})
    both act violation
    rejected violation ((CompileM.par act declare).run {})
    rejected violation ((CompileM.par declare act).run {})
  let callLow := ProgramM.lower do wait 1·us; call (setLevel weak 0.2·FS) (); wait 1·us
  let (_,cached) ← callLow.run {}
  rejected violation ((CompileM.constBranch callLow right).run cached)
  let retry := "retry violates protected tone amplitude or port"
  rejected retry ((CompileM.repeatUntil 3 (below *> right)).run {})
  let close := ProgramM.lower do sib.off; wait 1·us; sib.on; wait 1·us
  rejected retry ((CompileM.repeatUntil 3 (close *> right)).run {})
  discard ((CompileM.repeatUntil 0 (below *> right)).run {})
  discard ((CompileM.repeatUntil 3 (safe *> right)).run {})
  let openOnly := CompileM.protectPort c.board c.port (.keepNominal .zero none)
  let reset := ProgramM.lower do c.set 10·MHz 0.3·FS (phaseReset := true); wait 1·us
  rejected violation ((openOnly *> CompileM.constBranch reset right).run {})
  -- Endpoints are 0.3 FS. Both interior ordinates are near 0.2 FS.
  let a : Amp := 0.3·FS
  let dip : Int := 3 * ((a.toAp0.toNat : Int) - (0.2·FS : Amp).toAp0.toNat)
  let bend : PolySegment := ⟨4·us,.const 10·MHz,⟨a,-dip,dip,0,a⟩,.zero⟩
  let curve := ProgramM.lower do step weak a; weak.piecewise [bend]; wait 1·us
  discard (curve.run {})
  both curve violation
  for (x,y) in [(declare,safe),(safe,declare)] do
    discard ((CompileM.par x y).run {})
  for (x,y) in [(declare,below),(below,declare)] do
    rejected violation ((CompileM.par x y).run {})
  for action in [CompileM.constBranch safe right,CompileM.constBranch right safe] do
    let (_,exit) ← action.run {}
    unless exit.rf.floors.lookup (.generator c.board c.sbg) == some (0.25·FS : Amp).toAp0.toNat do
      throw "missing floor after branch"
    rejected "protected tone amplitude" ((ProgramM.lower (step c 0.2·FS)).run exit)
  let other : RfChan rack := .onPort 1 .full 0 (passFactor := 2)
  let park : Sequence rack := do
    c.set 0·MHz 0·FS
    wait 1·us
    c.off
    wait 1·us
  let unrelated : Sequence rack := do pin.high; wait 1·us
  let change := step other 0.2·FS
  for (a,b) in [(change,unrelated),(unrelated,change)] do
    let p : ProgramM rack Unit := do
      park
      waitTrigger trig
      par
      | do a
      | do b
      other.on
      wait 1·us
    discard (CatSeq.compile (← domain fabric) p)
    rejected "inconsistent physical calibration" ((ProgramM.lower do p; step c 0.3·FS).run {master := some 0})

private def rfClaims : Except String Unit := do
  let bad := "inconsistent physical calibration"
  let one := SyncFabric.single (1 : BoardId rack)
  compareAdmission "shared port delay" gateMix (some bad)
  compareAdmission "second bank member" (bankMix twice) (some bad)
  for fn in [gateConflict,bankConflict] do
    rejected bad fn.project
    rejected bad (fn.projectedBodies.run {})
    rejected bad (CatSeq.compile one (do wait 1·us; call fn (); wait 1·us))
    rejected bad (CatSeq.compile one (do wait 1·us; forRT 4 (call fn ()) (some 4·us); wait 1·us))
  residentClaims
  rejected bad splitPorts.project
  let cont := echo.thenDo fun _ => gateMix
  rejected bad (cont.library 1)
  let (_,prior) ← (ProgramM.lower do c.on; wait 1·us).run {}
  rejected bad (closeLate.projectedBodies.run prior)
  let (bodies,after) ← bankOk.projectedBodies.run prior
  unless bodies.length == 1 && !after.rf.wiring.contains (.generator sib.board sib.sbg) &&
      after.families.isEmpty do throw "body extraction changed the caller"
  let counted : ProgramM rack Unit := do forRT 4 (call delayedPulse ()) (some 4·us)
  rejected bad (CatSeq.compile one (do c.on; wait 1·us; counted; wait 1·us))
  rejected bad (CatSeq.compile one (do wait 1·us; counted; wait 1·us; c.on; wait 1·us))
  rejected bad (CatSeq.compile one (do c.on; wait 1·us; call closeLate (); wait 1·us))
  rejected bad (CatSeq.compile one (do
    wait 1·us
    call closeLate ()
    wait 1·us
    c.on
    wait 1·us))
  discard (CatSeq.compile one (do
    wait 1·us
    forRT 0 (call gateConflict ()) (some 4·us)
    call bankOk ()
    wait 1·us
    call bankOk ()
    wait 1·us))

private def order : Except String Unit := do
  compareAdmission "CE5" reorderGate (some "inconsistent physical calibration")
  compareAdmission "CE6" parked (some "inconsistent physical calibration")

abbrev solo : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
def pin8 : TtlOut solo := .master 0 rfl 8
def pin9 : TtlOut solo := .master 0 rfl 9
rtdef blink := do pin8.pulse 1·us
def outline (localVar : Bool) : ProgramM solo Unit := do
  if localVar then
    let _ ← wordVar 0 "k" 0
    pure ()
  wait 1·us
  pin9.high
  wait 1·us
  call blink ()
  wait 1·us
  pin9.low
  wait 1·us
private def replayAt (i : BoardId r) (p : ProgramM r Unit) :
    Except String (List (Nat × Nat)) := do
  let (_,a) ← CatSeq.compile (.single i) p
  let mut u : NodeState MasterExt := {ext.board := {}}
  for _ in [:4000] do
    if u.holdAt.isSome then return u.ext.board.trace.reverse.map (fun x => (x.cycle,x.value.toNat))
    let some v := fetchStep a.primary u | throw s!"fail pc={u.pc} clk={u.wallClock}"
    u := v
  throw "no halt"
private def bench := replayAt (0 : BoardId solo)

private abbrev skew : Rig := ⟨#[⟨.master,3,fun _ => 8⟩]⟩
private def trigger8 : TtlOut skew := .master 0 rfl 8
private def trigger9 : TtlOut skew := .master 0 rfl 9
rtdef skewBlink := do trigger8.pulse 1·us
rtdef skewWord : Source.Callable skew [("x",.index)] [.index] := fun (x : .index) => do
  trigger8.pulse 1·us
  return x

private def skewCall (delay : Duration) : ProgramM skew Unit := do
  let x ← wordVar 0 "x" 9
  wait delay
  callInto skewWord x x
  wait 1·us
private def timedBlink (localVar : Bool) : ProgramM skew Unit := do
  if localVar then discard (wordVar 0 "v" 7)
  wait 1·us
  trigger9.high
  wait 1·us
  call skewBlink ()
  wait 1·us
  trigger9.low
  wait 1·us

def rev : Sequence solo := do
  wait 2·us
  par
  | do
    pin8.high
    lead 1·us do pin8.low
  | pure ()
  wait 1·us
def late : ProgramM solo Unit := do
  wait 1·us
  lag 1·us do pin8.high
  wait 2·us

-- ADR 30 migration witnesses. The differences at 687621b are defects
-- under investigation. Replace each divergent assertion at its owner.
private def aliasPin : Sequence solo := do
  wait 1·us
  pin8.high
  wait 1·us
  ({pin8 with lead := 12·ns} : TtlOut solo).low
  wait 1·us

rtdef reversedCall : Source.Callable solo [] [] := do rev
rtdef aliasPinCall : Source.Callable solo [] [] := do aliasPin

private def delayedPin := {pin8 with lead := 12·ns}

private def parallelPins : Sequence solo := do
  wait 2·us
  par
  | do
    lag 1·us do delayedPin.high
    wait 2·us
    ({pin8 with lead := 12·ns} : TtlOut solo).low
  | pin9.pulse 500·ns
  wait 1·us

rtdef parallelCall : Source.Callable solo [] [] := do parallelPins

rtdef differentArms := fun (flag : .bit) => do
  Source.Builder.choose (.flag flag) (do wait 2·us; pin8.high) (do wait 1·us; pin8.low)
  wait 1·us

rtdef reversedAfterJoin := fun (flag : .bit) => do
  Source.Builder.choose (.flag flag) (do wait 2·us; pin8.high) (do wait 1·us; pin8.low)
  lead 500·ns do pin8.low
  wait 1·us

private def ttlAdmission : Except String Unit := do
  let badOrder := "out-of-order endpoint access"
  let badLead := "inconsistent physical calibration"
  let address : AddressMap solo := ⟨fun _ => ⟨0,0⟩, by decide⟩
  let d ← DeploymentPlan.check address (.single 0) [] []
  let rejectAll (why : String) (callee : Source.Callable solo [] []) := do
    let program : ProgramM solo Unit := do wait 1·us; call callee (); wait 1·us
    rejected why callee.project
    rejected why (bench program)
    rejected why (bench (do discard (wordVar 0 "x"); program))
    rejected why (bench (do wait 1·us; callInto callee () (); wait 1·us))
    rejected "mixed local and imported code" (Experiment.compile program 0)
    rejected why (d.compile program [])
  rejected badOrder (bench (do wait 1·us; rev; wait 1·us))
  rejected badLead (bench (do wait 1·us; aliasPin; wait 1·us))
  rejectAll badOrder reversedCall
  rejectAll badLead aliasPinCall
  discard differentArms.project
  rejected badOrder reversedAfterJoin.project
  compareAdmission "TTL source order" (do
    wait 2·us
    pin.high
    lead 1·us do pin.low
    wait 1·us) (some badOrder)
  compareAdmission "TTL fork reversal" (do
    wait 2·us
    par
    | do pin.high; lead 1·us do pin.low
    | pure ()
    wait 1·us) (some badOrder)
  let shifted := {pin with lead := 12·ns}
  compareAdmission "TTL lead alias" (do
    wait 1·us
    pin.high
    wait 1·us
    shifted.low
    wait 1·us) (some badLead)
  let marker : TtlOut rack := .master 0 rfl 9
  compareAdmission "TTL equal lead and independent fork" (do
    wait 2·us
    par
    | do
      lag 1·us do shifted.high
      wait 2·us
      ({pin with lead := 12·ns} : TtlOut rack).low
    | marker.pulse 500·ns
    wait 1·us)
  -- A local transfer must clobber the same pins at the same logical exit
  -- as a wired CALL. Neither misplaced neighbor overlaps the actual transfer.
  let nearCall (body : ProgramM solo Unit) := do
    rejected badOrder (bench (do
      wait 1·us
      lag 2·us do pin8.high
      body
      wait 2·us))
    rejected badOrder (bench (do
      wait 2·us
      body
      lead 1.5·us do pin8.high
      wait 1·us))
  nearCall (pin8.pulse 1·us)
  nearCall (call blink ())
  nearCall (callInto blink () ())
  let periodic : ProgramM solo Unit := forRT 2 (call blink ()) (some 2·us)
  rejected badOrder (bench (do
    wait 2·us
    periodic
    lead 5·us do pin8.high
    wait 1·us))
  -- The second span starts with an earlier logical write or a new calibration.
  let span (tail : ProgramM solo Unit) : ProgramM solo Unit := do
    wait 2·us
    pin8.high
    wait 1·us
    let cell ← wordVar 0 "split"
    cell.set 1
    tail
    wait 1·us
  rejected badOrder (bench (span (lead 2·us do pin8.low)))
  rejected badLead (bench (span delayedPin.low))
  rejected badLead (bench (do wait 1·us; call blink (); wait 1·us; delayedPin.high; wait 1·us))
  rejected badLead (bench (do wait 1·us; callInto blink () (); wait 1·us; delayedPin.high; wait 1·us))
  rejected badLead (bench (do
    let f ← wordVar 0 "choose"
    ifRT (.nonzero f) (do wait 1·us; pin8.high; wait 1·us) (wait 2·us)
    wait 1·us
    delayedPin.low
    wait 1·us))
  rejected badLead (bench (do
    forRT 2 (do wait 1·us; pin8.high; wait 1·us)
    wait 1·us
    delayedPin.low
    wait 1·us))
  let expected ← bench (do wait 1·us; parallelPins; wait 1·us)
  let called ← bench (do wait 1·us; call parallelCall (); wait 1·us)
  let entered ← bench (do wait 1·us; callInto parallelCall () (); wait 1·us)
  let split ← bench (span pin8.low)
  -- The local register ABI has an earlier epoch origin. Both pin intervals
  -- and the three-cycle lead are independent of this constant shift.
  unless expected == [(752,512),(877,0),(999,256),(1249,0)] && called == expected &&
      entered == [(750,512),(875,0),(997,256),(1247,0)] && split == [(500,256),(750,0)] do
    throw s!"parallel ttl inline={expected} called={called} local={entered} split={split}"

private def sameCarrier : Sequence rack := do
  c.set 10·MHz 0.25·FS
  wait 1·us
  c.set 10·MHz 0.25·FS
  wait 1·us

private def busyStart : Sequence rack := do
  gate.high
  wait 8·ns
  c.set 10·MHz 0.25·FS
  wait 1·us

rtdef repeated : Source.Callable rack [] [] := do sameCarrier
rtdef busyCall : Source.Callable rack [] [] := do busyStart

private def returned : Sequence rack := do
  sameCarrier
  c.set 0·MHz 0·FS
  wait 1·us

rtdef returnCall : Source.Callable rack [] [] := do returned
rtdef aliased : Source.Callable rack [] [] := do aliasCase

private def resetCase : Sequence rack := do
  sameCarrier
  c.set 10·MHz 0.25·FS (phaseReset := true)
  wait 1·us
  c.set 0·MHz 0·FS
  wait 1·us

rtdef resetCall : Source.Callable rack [] [] := do resetCase

private def sameIssue (reset ramp : Bool) : Sequence rack := do
  c.on
  wait 1·us
  c.set 10·MHz 0.25·FS (phaseReset := reset)
  if ramp then c.rampFreq 11·MHz 1·us else c.set 11·MHz 0.25·FS
  wait 1·us
  c.set 0·MHz 0·FS
  wait 1·us
  c.off
  wait 1·us

rtdef sameIssueCall (reset ramp : Bool) : Source.Callable rack [] [] := do sameIssue reset ramp

rtdef resetWord := fun (f : .ftw, dst : .ftw) => do
  c.on
  wait 1·us
  c.setFtw f 0.25·FS (reset := true)
  c.rampFtw dst 1·us

private def captureRoles : Except String Unit := do
  let collision := "same-cycle generator collision"
  let called (reset ramp : Bool) := pointEvents (delay := fun _ => 3)
    (do wait 1·us; call (sameIssueCall reset ramp) (); wait 1·us)
  for (reset,ramp) in [(false,false),(true,false),(true,true)] do
    let p := sameIssue reset ramp
    rejected collision (pointEvents (delay := fun _ => 3) p)
    rejected collision (Source.Builder.prepare (show B from p) 0 rfl)
    rejected collision (called reset ramp)
  rejected collision (resetWord.projectedBodies.run {})
  let (events,_) ← called false true
  unless captures events == [(493,0x33400000,0x0a3d70a4),(743,0xf1000000,0x0b439581),
      (993,0xf1000000,0)] do
    throw "a CALL ramp lost its initial carrier, endpoint or terminal mute"

private def checkRepeated (body : Sequence rack) (fn : Source.Callable rack [] [])
    (expected : List (Nat × Word × Word)) : Except String Unit := do
  let (inlineEvents,bound) ← images (delay := fun _ => 3) (do wait 1·us; body; wait 1·us)
  let (called,_) ← pointEvents (delay := fun _ => 3) (do wait 1·us; call fn (); wait 1·us)
  let rows (events : Array ImageReplay.Event) :=
    events.toList.filterMap fun e => do
      let .capture _ lanes := e.output | none
      return (e.cycle,lanes)
  let controls (events : Array ImageReplay.Event) :=
    (rows events).filterMap fun (t,lanes) => do
      let row ← lanes[0]?
      return (t,row[1],row[6])
  unless controls bound == expected && inlineEvents == bound && rows called == rows bound do
    throw s!"inline={controls inlineEvents}, bound={controls bound}, CALL={controls called}"

-- No static capture between the cold set and the ramps. Switching axes
-- must clear every outstanding frequency row on the same strobe.
private def chainedAxes : Sequence rack := do
  c.on
  wait 1·us
  c.set 10·MHz 0.25·FS
  c.rampFreq 11·MHz 1·us
  c.rampAmp 0.125·FS 1·us
  wait 1·us
  c.set 0·MHz 0·FS
  wait 1·us
  c.off
  wait 1·us

rtdef chainedCall : Source.Callable rack [] [] := do chainedAxes

private def aliasEntry (ch : RfChan rack) (intervene : Bool) : Sequence rack := do
  c.on
  wait 1·us
  c.set 10·MHz 0.25·FS
  if intervene then
    ch.set 20·MHz 0.5·FS
    c.rampFreq 11·MHz 1·us
  else ch.rampFreq 22·MHz 1·us

rtdef aliasEntryCall (ch : RfChan rack) (intervene : Bool) : Source.Callable rack [] [] := do
  aliasEntry ch intervene

private def noSegment : Sequence rack := do
  c.on
  wait 1·us
  MonadDevice.emit (.rf c .finish)
  c.rampFreq 11·MHz 1·us

rtdef noSegmentCall : Source.Callable rack [] [] := do noSegment

-- Exercise the decision directly. Global wiring independently rejects
-- both aliases and could otherwise conceal a search past the first use.
private def anchorAliases : Except String Unit := do
  let delayed := {c with sbgDelay := 60·ns}
  let doubled : RfChan rack := .onPort 1 .full 0 (passFactor := 2)
  let set (ch : RfChan rack) : Source.Op rack (Source.Expr (Source.arguments [])) :=
    .rf ch (.set (.lit 10·MHz) (.lit 0.25·FS) (.lit .zero) false)
  let ramp (ch : RfChan rack) : Source.Op rack (Source.Expr (Source.arguments [])) :=
    .rf ch (.ramp (.frequency (.lit 11·MHz)) (.lit 1·us))
  let raw : List (Source.UserEvent rack (Source.arguments []) × Int) :=
    [(.device (set delayed),0),(.device (ramp c),0)]
  let edit : List (Source.UserEvent rack (Source.arguments []) × Int) :=
    [(.device (.rf delayed (.update {})),0),(.device (ramp c),0)]
  let after := Source.heldLane c {freq := 10·MHz,amp := 0.25·FS}
  if (← CaptureRole.select .fixed (set c) 0 (CaptureRole.devices (set c) after edit)).val ||
      (← CaptureRole.select .fixed (set c) 0 (CaptureRole.devices (set c) {} raw)).val ||
      (← CaptureRole.select .fixed (set c) 0 [(set delayed,-15),(ramp c,0)]).val ||
      (← CaptureRole.select .fixed (set c) 0 [(ramp doubled,0)]).val then
    throw "an incompatible generator alias supplied a ramp anchor"
  for (ch,intervene) in [(delayed,true),(doubled,false)] do
    let why := "inconsistent physical calibration"
    compareAdmission "anchor alias" (aliasEntry ch intervene) (some why)
    rejected why (pointEvents (delay := fun _ => 3) (do wait 1·us; call (aliasEntryCall ch intervene) (); wait 1·us))
  compareAdmission "sibling anchor" (do
    c.on
    wait 1·us
    par
    | c.set 10·MHz 0.25·FS
    | c.rampFreq 11·MHz 1·us) (some "parallel writes share an endpoint")
  rejected "RF tone shadow is unknown" (pointEvents (delay := fun _ => 3) noSegment)
  rejected "stop without an open segment" (Source.Builder.prepare (show B from noSegment) 0 rfl)
  rejected "finish without a moving entry" (pointEvents (delay := fun _ => 3)
    (do wait 1·us; call noSegmentCall (); wait 1·us))
  let protectedCh := {c with safety := .keepNominal 0.3·FS}
  rejected "protected tone amplitude" (pointEvents (delay := fun _ => 3) (do
    wait 1·us
    par
    | protectedCh.set 10·MHz 0.25·FS
    | pin.high
    protectedCh.rampFreq 11·MHz 1·us))

private def warmFork : Sequence rack := do
  c.on
  wait 1·us
  c.set 9·MHz 0.25·FS
  wait 1·us
  par
  | c.set 10·MHz 0.25·FS
  | pin.low
  c.rampFreq 11·MHz 1·us
  wait 1·us
  c.set 0·MHz 0·FS
  wait 1·us
  c.off
  wait 1·us

rtdef warmForkCall : Source.Callable rack [] [] := do warmFork

private def anchorBindings (warm : Bool) : Except String Unit := do
  let s ← Schema.create [⟨"freq",.frequency 10·MHz,.frequency 11·MHz⟩]
  let f ← Source.Expr.parameter {schema:=s} "freq" .frequency
  let before : Sequence rack := do
    c.on
    wait 1·us
    if warm then
      c.set 9·MHz 0.25·FS
      wait 1·us
    c.set 10·MHz 0.25·FS
  let after : Sequence rack := do
    wait 1·us
    c.set 0·MHz 0·FS
    wait 1·us
    c.off
    wait 1·us
  let p : Source.Builder rack {schema:=s} Unit := do
    before
    c.rampFreqFor f (.lit 1·us)
    after
  let (expected,park) ← pointEvents (do before; c.rampFreq 10·MHz 1·us; after)
  let patch ← pointEvents (do before; c.rampFreq 11·MHz 1·us; after)
  let actual ← boundEvents p [("freq",.frequency 10·MHz)] park
    (some ([("freq",.frequency 11·MHz)],patch)) false
  unless actual == expected do throw "a bound flat ramp lost its required reload"

private def editedRamp (warm : Bool) : Sequence rack := do
  c.on
  wait 1·us
  c.set 10·MHz 0.25·FS
  if warm then
    wait 1·us
    c.update {amp? := some 0.5·FS}
  else
    c.update {amp? := some 0.25·FS}
  c.update {}
  c.rampFreq 11·MHz 1·us
  wait 1·us
  c.set 0·MHz 0·FS
  wait 1·us
  c.off
  wait 1·us

rtdef editedCall (warm : Bool) : Source.Callable rack [] [] := do editedRamp warm

private def blockedEdit (reset : Bool) : Sequence rack := do
  c.on
  wait 1·us
  c.set 10·MHz 0.25·FS
  if reset then
    wait 1·us
    c.update {phaseReset? := some true}
  else c.update {amp? := some 0.5·FS}
  c.rampFreq 11·MHz 1·us
  wait 1·us

rtdef blockedEditCall (reset : Bool) : Source.Callable rack [] [] := do blockedEdit reset

private def handoff (explicit : Bool) : Sequence rack := do
  c.on
  wait 1·us
  c.set 10·MHz 0.25·FS
  c.startLinearRamp 12·MHz 0.25·FS 1·us
  wait 1·us
  c.stopRamp (if explicit then some ⟨11·MHz,0.5·FS,.zero,false⟩ else none)
  c.update {}
  c.rampAmp 0.125·FS 1·us
  wait 1·us
  c.set 0·MHz 0·FS
  wait 1·us
  c.off
  wait 1·us
rtdef handoffCall (mode : Bool) : Source.Callable rack [] [] := do handoff mode

private def editedAnchors : Except String Unit := do
  for explicit in [false,true] do
    checkRepeated (handoff explicit) (handoffCall explicit)
      [(493,0x33400000,0xf1000000),(743,0xf1000000,0x33200000),
       (993,0,0x31000000),(1243,0x11000000,0x31000000)]
    let (events,_) ← pointEvents (delay := fun _ => 3) (do wait 1·us; handoff explicit; wait 1·us)
    let some row := events.toList.findSome? (fun e => do
      let .capture _ lanes := e.output | none
      guard (e.cycle == 743)
      lanes[0]?) | throw "missing axis handoff"
    let freq : Freq := if explicit then 11·MHz else 12·MHz
    unless some row[2] == freq.toFtw? 1 && row[7] == (if explicit then 0x40000 else 0x20000) do
      throw "lost predicted or explicit stop during handoff"
  checkRepeated (editedRamp false) (editedCall false)
    [(493,0x33400000,0xf1000000),(743,0xf1000000,0),(993,0xf1000000,0x11000000)]
  checkRepeated (editedRamp true) (editedCall true)
    [(493,0xf1000000,0xf1000000),(743,0x33400000,0xf1000000),
     (993,0x31000000,0),(1243,0x31000000,0x11000000)]
  let (out,_) ← pointEvents (delay := fun _ => 3) (do wait 1·us; editedRamp true; wait 1·us)
  let levels := out.toList.filterMap fun e => do
    let .capture _ lanes := e.output | none
    return (← lanes[0]?)[7]
  unless levels == [0x20000,0x40000,0x40000,0] do throw "lost patched amplitude"
  for reset in [false,true] do
    let error := "same-cycle generator collision"
    let bad := blockedEdit reset
    rejected error
      (pointEvents (delay := fun _ => 3) bad)
    rejected error (Source.Builder.prepare (show B from bad) 0 rfl)
    rejected error (pointEvents (delay := fun _ => 3) (do
      wait 1·us
      call (blockedEditCall reset) ()
      wait 1·us))
  let (expected,park) ← pointEvents (delay := fun _ => 3) (editedRamp false)
  -- Equality only at the lower bound cannot authorize a same-tick tie.
  for hi in [10·MHz,12·MHz] do
    let s ← Schema.create [⟨"f",.frequency 10·MHz,.frequency hi⟩]
    let f ← Source.Expr.parameter {schema := s} "f" .frequency
    let p : Source.Builder rack {schema := s} Unit := do
      c.on
      wait 1·us
      c.set f 0.25·FS
      c.update {freq? := some 10·MHz}
      c.rampFreq 11·MHz 1·us
      wait 1·us
      c.set 0·MHz 0·FS
      wait 1·us
      c.off
      wait 1·us
    if hi == 10·MHz then
      let actual ← boundEvents p [("f",.frequency 10·MHz)] park
      unless actual == expected do throw "singleton patch changed ramp capture"
    else rejected "same-cycle generator collision" (Source.Builder.prepare p 0 rfl)

-- An explicit flat segment is still a pair of observable captures.
private def flatSegments : Sequence rack := do
  c.on
  wait 1·us
  c.set 10·MHz 0.25·FS
  wait 1·us
  c.linearSegment (.frequency 10·MHz) 2·us (wait 2·us)
  wait 1·us
  c.linearSegment (.amplitude 0.25·FS) 2·us (wait 2·us)
  wait 1·us
  c.linearSegment (.both 10·MHz 0.25·FS) 2·us (wait 2·us)
  wait 1·us
  c.set 0·MHz 0·FS
  wait 1·us
  c.off
  wait 1·us

rtdef flatCall : Source.Callable rack [] [] := do flatSegments

private def patchSequence : Sequence rack := do
  c.set 10·MHz 0.25·FS
  wait 1·us
  c.update {amp? := some 0.25·FS}
  wait 1·us
  c.update {amp? := some 0.5·FS}
  wait 1·us
  c.set 0·MHz 0·FS
  wait 1·us

private def patchEdges : Sequence rack := do
  c.set 10·MHz 0.25·FS
  c.update {}
  wait 1·us
  c.update {freq? := some 10.000000001·MHz}
  wait 1·us
  c.update {phaseReset? := some true}
  wait 1·us
  c.update {}
  wait 1·us
  c.update {phaseReset? := some false}
  wait 1·us
  c.set 0·MHz 0·FS
  wait 1·us

private def patchOrder : Sequence rack := do
  c.set 10·MHz 0.25·FS
  wait 2·us
  c.update {}
  lead 1·us do c.update {amp? := some 0.5·FS}
  wait 1·us

rtdef patchedCall : Source.Callable rack [] [] := do patchSequence
rtdef patchEdgeCall : Source.Callable rack [] [] := do patchEdges
rtdef patchOrderCall : Source.Callable rack [] [] := do patchOrder
rtdef coldPatch : Source.Callable rack [] [] := do c.update {}; wait 1·us

rtdef forkPatch := do
  par
  | do c.set 10·MHz 0.25·FS; wait 1·us
  | do pin.high; wait 1·us
  c.update {}
  wait 1·us

rtdef clashPatch := do
  par
  | c.set 10·MHz 0.25·FS
  | c.update {}
  wait 1·us

rtdef changedSafety := do
  c.set 10·MHz 0.25·FS
  wait 1·us
  ({c with safety := .keepNominal (0.5·FS)} : RfChan rack).update {}
  wait 1·us

rtdef silentArms (patch : Bool) := fun (flag : .bit) => do
  c.set 10·MHz 0.25·FS
  wait 1·us
  Source.Builder.choose (.flag flag)
    (do if patch then c.update {}
        wait 1·us)
    (do if patch then c.update {}
        wait 1·us)

rtdef inheritedArg := fun (amp : .amplitude) => do
  c.set 10·MHz amp
  wait 1·us
  c.update {}
  wait 1·us

rtdef endPatch := do
  wait 1·us
  c.set 10·MHz 0.25·FS
  wait 2·us
  c.update {}

rtdef patchJoin (other : Amp) (patch : Bool) := fun (flag : .bit) => do
  Source.Builder.choose (.flag flag)
    (do c.set 10·MHz 0.25·FS; wait 1·us)
    (do c.set 10·MHz other; wait 1·us)
  if patch then c.update {amp? := some 0.25·FS}
  wait 1·us

private def patchAlignment : Except String Unit := do
  let trace (p : ProgramM rack Unit) := pointEvents (delay := fun _ => 3) (do
    wait 1·us
    p
    wait 1·us) 4
  let observe (p : ProgramM rack Unit) := do
    let (events,_) ← trace p
    return events.toList.filterMap fun e => do
      let .capture _ lanes := e.output | none
      let row ← lanes[0]?
      return (e.cycle,row[7])
  for fn in [silentArms,patchJoin 0.25·FS] do
    let without ← trace (call (fn false) true)
    unless (← trace (call (fn true) true)) == without && (captures without.1).length == 1 do
      throw "an entirely silent region changed CALL alignment"
  rejected "unknown RF tone" ((patchJoin 0.5·FS true).projectedBodies.run {})
  discard (forkPatch.projectedBodies.run {})
  unless (← observe (call inheritedArg 0.25·FS)) == [(243,0x20000)] do
    throw "silent patch dropped a live function argument"
  let loop ← observe (forRT 4 (call endPatch ()) (some 3·us))
  unless loop == [493,1243,1993,2743].map (·,0x20000) do
    throw s!"silent patch at the period boundary changed captures {loop}"

private def patchSelection : Except String Unit := do
  let unknown : Sequence rack := do c.update {}; wait 1·us
  rejected "unknown" (CatSeq.compile (← domain fabric) unknown)
  rejected "known steady entry" (Source.Builder.prepare (show B from unknown) 0 rfl)
  rejected "unknown RF tone" (coldPatch.projectedBodies.run {})
  rejected "inconsistent physical calibration" changedSafety.project
  rejected "parallel writes share an endpoint" clashPatch.project
  let fork := (← forkPatch.project).definition.regions
  unless fork.events.size == 3 && (RTDefinition.sourceIssues (1 : BoardId rack) fork.toRegionRows).length == 1 do
    throw "disjoint fork lost a source row or an inherited fact"
  let t : StaticTone := {freq := 10·MHz,amp := 0.25·FS}
  let staged := do
    CompileM.writeTone c t
    CompileM.Core.wait 1·us
    CompileM.stageStatic c t
    CompileM.updateTone c {}
  rejected "uncommitted RF tone" (staged.run {})
  let initial := (243,0xf1000000,0xf1000000)
  checkRepeated patchSequence patchedCall [initial,(743,0,0xf1000000),(993,0x11000000,0xf1000000)]
  checkRepeated patchEdges patchEdgeCall
    [initial,(493,0,0),(743,0x11000010,0),(993,0x11000010,0),(1243,0,0),(1493,0x11000000,0x11000000)]
  let region := (← (patchJoin 0.25·FS true).project).definition.regions
  let #[(250,row)] := region.events | throw "lost source patch deadline"
  unless !row.keep && (RTDefinition.sourceIssues (1 : BoardId rack) region.toRegionRows).isEmpty do
    throw "choice must agree before omitting a patch"
  rejected "unknown RF tone" (patchJoin 0.5·FS true).project
  let why := "out-of-order endpoint access"
  rejected why patchOrderCall.project
  compareAdmission "silent patch chronology" patchOrder (some why)
  let before : Sequence rack := do c.set 10·MHz 0.25·FS; wait 1·us
  let after : Sequence rack := do
    c.update {}
    wait 1·us
    c.set 0·MHz 0·FS
    wait 1·us
  admission "inherited patch" (do before; waitTrigger trig; after)
    (do before; waitTrigger trig; after) none

private def markedOrder (edit : Bool) : Sequence rack := do
  let marked := {c with markPin := some 0}
  wait 1·us
  marked.set 10·MHz 0.25·FS
  wait 2·us
  if edit then marked.update {} else marked.set 10·MHz 0.5·FS
  lead 1·us do gate.high
  wait 1·us

private def inFlight : Sequence rack := do
  c.on
  wait 1·us
  c.set 10·MHz 0.25·FS
  wait 1·us
  c.linearSegment (.frequency 20·MHz) 4·us (do
    wait 1·us
    c.update {amp? := some 0.25·FS}
    wait 3·us)
  wait 1·us

rtdef markedCall (edit : Bool) : Source.Callable rack [] [] := do markedOrder edit
rtdef movingPatch : Source.Callable rack [] [] := do inFlight

rtdef wordPatch (inside : Bool) := fun (f : .ftw, dst : .ftw) => do
  c.on
  wait 1·us
  c.setFtw f 0.25·FS
  wait 1·us
  c.update {}
  wait 1·us
  if inside then
    MonadDevice.emit (.rf c (.rampFtw dst (.lit 2·us)))
    wait 1·us
    c.update {amp? := some 0.5·FS}
    wait 1·us
    MonadDevice.emit (.rf c .finish)
  else c.rampFtw dst 2·us
  wait 1·us
  c.update {amp? := some 0.5·FS}
  wait 1·us
  c.update {freq? := some 10·MHz}
  wait 1·us

rtdef floorPatch (x y : RfChan r) (a : Amp) := do
  x.set 10·MHz a
  wait 1·us
  y.update {}
  wait 1·us

private def nested (f : Freq) (patch : Bool) : Sequence rack := do
  c.on
  wait 1·us
  c.set 10·MHz 0.25·FS
  wait 1·us
  c.linearSegment (.frequency f) 4·us (do
    wait 1·us
    if patch then
      c.update {}
      wait 2·us
    else c.linearSegment (.amplitude 0.5·FS) 2·us (wait 2·us)
    wait 1·us)
  wait 1·us

rtdef nestedCall (f : Freq) (patch : Bool) : Source.Callable rack [] [] := do nested f patch

private def startFlat : Sequence rack := do
  c.on
  wait 1·us
  c.set 10·MHz 0.25·FS
  wait 1·us
  c.startLinearRamp 10·MHz 0.25·FS 2·us
  wait 2·us

private def endFlat (target : Option StaticTone) : Sequence rack := do
  startFlat
  c.stopRamp target
  wait 1·us
  c.set 0·MHz 0·FS
  wait 1·us
  c.off
  wait 1·us

rtdef explicitEnd (t : Option StaticTone) : Source.Callable rack [] [] := do endFlat t
rtdef noEnd : Source.Callable rack [] [] := do startFlat

rtdef splitEnd (mismatch : Bool) := fun (flag : .bit) => do
  c.on
  wait 1·us
  c.set 10·MHz 0.25·FS
  wait 1·us
  c.startLinearRamp 10·MHz 0.25·FS 2·us
  Source.Builder.choose (.flag flag)
    (do wait 1·us
        if mismatch then c.stopRamp
        wait 1·us)
    (wait 2·us)
  c.stopRamp
  wait 1·us

rtdef asymmetric (patch : Bool) := fun (flag : .bit) => do
  c.set 10·MHz 0.25·FS
  wait 1·us
  Source.Builder.choose (.flag flag)
    (do if patch then c.update {}
        wait 1·us)
    (do wait 400·ns; c.set 10·MHz 0.5·FS; wait 600·ns)
  wait 1·us
  c.set 10·MHz 0·FS
  wait 1·us

-- Two groups cannot both count the free interval before the middle issue.
example : RTDefinition.setupStart
    [⟨⟨8,1,1⟩,15,15⟩,⟨⟨2,1,1⟩,10,10⟩,⟨⟨0,1,1⟩,0,0⟩] 15 = -2 := by decide +kernel

rtdef shortExit := fun (f : .bit) => do
  gate.high
  wait 400·ns
  Source.Builder.choose (.flag f) (do gate.low; wait 8·ns) (do gate.low; wait 8·ns)

rtdef tight := fun (f : .bit) => do
  gate.high
  Source.Builder.choose (.flag f) (wait 8·ns) (wait 8·ns)
  gate.low
  wait 1·us

private def segmentState : Except String Unit := do
  let fab ← domain fabric
  for (f,edit) in [(20·MHz,false),(10·MHz,false),(10·MHz,true)] do
    let body := nested f edit
    let fn := nestedCall f edit
    let why := if edit then "nonsteady patch" else "nonsteady ramp"
    rejected "expected steady tone" (CatSeq.compile fab body)
    rejected "known steady entry" (Source.Builder.prepare (show B from body) 0 rfl)
    rejected why fn.project
    rejected why (fn.projectedBodies.run {})
    rejected why (CatSeq.compile fab (do wait 2·us; call fn (); wait 1·us))
  rejected "unstopped" (CatSeq.compile fab startFlat)
  rejected "unstopped" (Source.Builder.prepare (show B from startFlat) 0 rfl)
  rejected "unstopped" noEnd.project
  rejected "unstopped" (CatSeq.compile fab (do wait 2·us; call noEnd (); wait 1·us))
  rejected "inconsistent RWG segment" (splitEnd true).project
  discard (splitEnd false).project
  let target : StaticTone := ⟨10·MHz,0.25·FS,.zero,false⟩
  let orphan : Sequence rack := do
    c.set 10·MHz 0.25·FS
    wait 1·us
    c.stopRamp (some target)
    wait 1·us
  rejected "no evolving ramp" (CatSeq.compile fab orphan)
  rejected "stop without an open segment" (Source.Builder.prepare (show B from orphan) 0 rfl)
  checkRepeated (endFlat (some {target with freq := 12·MHz}))
    (explicitEnd (some {target with freq := 12·MHz})) [(493,0xf1000000,0xf1000000),
      (743,0,0),(1243,0x11000000,0),(1493,0x11000000,0x11000000)]
  for t in [none,some target] do
    checkRepeated (endFlat t) (explicitEnd t) [(493,0xf1000000,0xf1000000),(743,0,0),
      (1243,0,0),(1493,0x11000000,0x11000000)]

rtdef wordRestart := fun (f : .ftw, dst : .ftw) => do
  c.on
  wait 1·us
  c.setFtw f 0.25·FS
  wait 1·us
  MonadDevice.emit (.rf c (.rampFtw dst (.lit 4·us)))
  wait 1·us
  c.rampFtw f 2·us
  wait 1·us
  MonadDevice.emit (.rf c .finish)
  wait 1·us

rtdef orphanFinish : Source.Callable rack [] [] := do
  c.set 10·MHz 0.25·FS
  wait 1·us
  MonadDevice.emit (.rf c .finish)
  wait 1·us

rtdef livePatch (x : RfChan rack) := fun (f : .frequency) => do
  twice.set f 0.25·FS
  wait 1·us
  twice.update {}
  wait 1·us
  x.set f 0.5·FS
  wait 1·us

private def patchInputs : Except String Unit := do
  segmentState
  rejected "nonsteady ramp entry" wordRestart.project
  rejected "finish without a moving entry" orphanFinish.project
  let live ← (livePatch twice).project
  unless live.passes == [(0,2)] && live.definition.regions.toRegionRows.selected.length == 2 do
    throw "patch duplicated a live argument calibration or committed a silent row"
  rejected "frequency slot used with different pass factors" (livePatch c).project
  for edit in [true,false] do
    let order := "out-of-order endpoint access"
    compareAdmission "paired mark" (markedOrder edit) (some order)
    rejected order (markedCall edit).project
  rejected "expected steady tone" (CatSeq.compile (← domain fabric) inFlight)
  rejected "known steady entry" (Source.Builder.prepare (show B from inFlight) 0 rfl)
  rejected "nonsteady patch" movingPatch.project
  rejected "nonsteady patch" (wordPatch true).project
  let (events,_) ← pointEvents (delay := fun _ => 3) (do
    wait 1·us
    call (wordPatch false) (0x10000000,0x18000000)
    wait 1·us)
  let data := events.toList.filterMap fun e => do
    let .capture _ lanes := e.output | none
    let row ← lanes[0]?
    return (e.cycle,row[2],row[7])
  let some ftw := (10·MHz).toFtw? 1 | throw "10 MHz tuning word"
  unless data == [(493,0x10000000,0x20000),(993,0x10000000,0x20000),
      (1493,0x18000000,0x20000),(1743,0x18000000,0x40000),(1993,ftw,0x40000)] do
    throw s!"lost tuning identity across CALL patch {data}"
  let lo := {c with safety := .keepNominal (0.1·FS)}
  let hi := {c with safety := .keepNominal (0.25·FS)}
  for (x,y) in [(lo,hi),(hi,lo)] do
    let seq : Sequence rack := do
      x.set 10·MHz 0.3·FS
      wait 1·us
      y.update {}
      wait 1·us
    discard (CatSeq.compile (← domain fabric) seq)
    rejected "resident port entry contract" (Source.Builder.prepare (show B from seq) 0 rfl)
    let fn := floorPatch x y 0.3·FS
    let projection ← fn.project
    unless projection.definition.regions.toRegionRows.selected.length == 1 &&
        projection.claims.floors.lookup (.generator c.board c.sbg) == some (0.25·FS : Amp).toAp0.toNat do
      throw "floor alias changed a capture or weakened a bound"
    discard (fn.projectedBodies.run {})
  rejected "protected tone amplitude" ((floorPatch lo hi 0.2·FS).projectedBodies.run {})

rtdef mixedRows := fun (f : .frequency, a : .amplitude) => do
  c.set 10·MHz a
  wait 1·us
  c.set 11·MHz a
  wait 1·us
  c.set 11·MHz a
  wait 1·us
  c.set f 0.25·FS
  wait 1·us
  c.set f 0.5·FS
  wait 1·us

private def mixedControls : Except String Unit := do
  let collect {k} (fn : RTFunc k) := fn.blocks.toList.flatMap fun block =>
    block.body.filterMap fun
      | .writeRwgToneData t => some t
      | _ => none
  let stages (body : SubM (.rwg .full) Unit) := do
    return collect (← SubM.build 2 (body *> SubM.ret []))
  let freq := fun f => c.localRt.set (.const f) (.reg (.arg 1))
  let amp := fun a => c.localRt.set (.reg (.arg 0)) (.const a)
  let fStages ← stages (do freq 10·MHz; freq 11·MHz; freq 11·MHz)
  let aStages ← stages (do amp 0.25·FS; amp 0.5·FS; amp 0.5·FS)
  let full : Word := 0xf1000000
  let base : Word := 0x11000000
  let pair := fun (t : RwgDynTone) => (t.fteBase,t.apeBase)
  unless fStages.map pair == [(full,full),(full,base),(0,base)] &&
      aStages.map pair == [(full,full),(base,full),(base,0)] do
    throw "mixed control sequence"
  let ([⟨_,fn,_⟩],_) ← mixedRows.projectedBodies.run {} | throw "missing mixed projection"
  let projected := collect fn
  unless projected.map pair == fStages.map pair ++ [(base,base),(base,base)] do
    throw "mixed projected controls"
  for t in fStages ++ aStages ++ projected do
    for (word,values) in [(t.fteBase,t.ft),(t.apeBase,t.ap)] do
      for j in List.finRange 4 do
        if j.val > 0 then
          let expected := if word.getLsbD (28+j.val) then some (Operand.literal 0) else none
          unless values[j] == expected do throw "mixed derivative payload"
  let (ev,_) ← pointEvents (delay := fun _ => 3) (do
    wait 1·us
    call mixedRows (12·MHz,0.75·FS)
    wait 1·us)
  let captures := ev.toList.filterMap fun e => do
    let .capture _ lanes := e.output | none
    let row ← lanes[0]?
    return (e.cycle,row[1],row[6],row[2],row[7],row[3] ||| row[4] ||| row[5] ||| row[8] ||| row[9] ||| row[10])
  let expected := [(243,full,full,10·MHz,0.75·FS),(493,full,base,11·MHz,0.75·FS),
    (743,0,base,11·MHz,0.75·FS),(993,base,base,12·MHz,0.25·FS),(1243,base,base,12·MHz,0.5·FS)]
  unless captures == expected.map (fun (t,f,a,hz,amp) =>
      (t,f,a,(hz.toFtw? 1).getD 0,amp.toAp0.zeroExtend 32,0)) do
    throw s!"mixed RF captures {captures}"

private def rawFrames : Except String Unit := do
  let t : StaticTone := {freq := 10·MHz, amp := 0.25·FS, phase := 0.25·turn}
  let f := {t with freq := 12·MHz}
  let a := {t with amp := 0.5·FS}
  let some base := t.freq.toFtw? c.passFactor | throw "FT0"
  let some changed := f.freq.toFtw? c.passFactor | throw "next FT0"
  let initial := constTone base t.amp.toAp0 t.phase.toPof
  let freqOnly : ToneSpec := {ft0 := changed, pof := f.phase.toPof, ape := 0}
  let ampOnly : ToneSpec := {ap0 := a.amp.toAp0, fte := 0}
  let capture (spec : ToneSpec) (mode : StaticTone) : CompileM rack Unit := do
    CompileM.stageTone c spec mode.mode
    CompileM.commitPort c
    CompileM.Core.wait 1·us
  let issue (x : StaticTone) := do
    CompileM.writeTone c x
    CompileM.Core.wait 1·us
  let bad := "lacks matching loaded bases"
  rejected bad ((capture {initial with ape := 0} t).run {})
  rejected bad ((capture {initial with fte := 0} t).run {})
  rejected bad ((issue t *> capture freqOnly {f with amp := .zero}).run {})
  rejected bad ((issue t *> capture ampOnly {a with phase := .zero}).run {})
  let replay (program : CompileM rack Unit) := do
    let (_,k,env) ← program.runRTProgram (master := some 0)
    let body ← match k with
      | .island m | .seq (.constBranch ..) (.island m) => pure m
      | _ => throw "unexpected frame program"
    let m : ImageReplay.Machine (.rwg .full) := {ext.board.markOwned := 0, rsm := 4}
    let plan ← (IslandScheduler.prepareDetailed .loopFixed3Word body 1 (env 1).functions 0 0).mapError (·.render)
    let some ⟨image,_⟩ := IslandChecker.check plan 0 m | throw "frame check"
    let events := (← ImageReplay.replay _ image m image.size).events
    let rows := events.toList.filterMap fun e => do
      let .capture _ lanes := e.output | none
      lanes[0]?
    let some row := rows.getLast? | throw "missing final capture"
    return row
  let delay := CompileM.Core.wait (rig := rack) 1·us
  let mute ← replay (delay *> issue t *> capture freqOnly f *> issue {f with amp := .zero})
  unless mute[6].getLsbD 28 && mute[7] == 0 do throw "frequency-only stage lost AP0 mute"
  let clear ← replay (delay *> issue t *> capture ampOnly a *> issue {a with freq := 0·MHz,phase := .zero})
  unless clear[1].getLsbD 28 && clear[2] == 0 && clear[0] == 0 do throw "amplitude-only stage lost FT0/POF"
  -- Inspect the scheduled suffix island. The branch inputs agree on AP0.
  let joined ← replay (CompileM.constBranch (issue t) (issue f) *> delay *> issue t)
  unless joined[1] == 0xf1000000 && joined[6] == 0 do throw "common AP0 reloaded in branch suffix"

-- Compare the two encoded axes independently, even when there is no
-- common physical tone that a source patch could inherit.
private def commitFrames : Except String Unit := do
  let t : StaticTone := {freq := 10·MHz,amp := 0.25·FS}
  let f := {t with freq := 12·MHz}
  let a := {t with amp := 0.5·FS}
  let issue (x : StaticTone) := do
    CompileM.writeTone c x
    CompileM.Core.wait 1·us
  let lane (s : SeqState rack) := ((s.shadow.lookup (.generator c.board c.sbg)).getD {}).sbg
  let (_,missing) ← (CompileM.constBranch (issue t) (pure ())).run {}
  unless (lane missing).active == {} do throw "inherited a missing arm"
  let (_,reset) ← (CompileM.constBranch (issue t) (issue {t with phaseReset := true})).run {}
  unless (lane reset).active.tone.isNone && SbgLatch.blocks (lane reset).latch do
    throw "lost reset hazard"
  let (_,cleared) ← (issue t).run reset
  unless !(SbgLatch.blocks (lane cleared).latch) && (lane cleared).read c == some t.mode do
    throw "retained reset hazard"
  let (_,initial) ← (issue t).run {}
  let (_,pending) ← (CompileM.stageStatic c f).run initial
  let some frame := (lane pending).staged | throw "missing pending frame"
  unless (lane pending).active == (lane initial).active && frame.tone == some (Source.carrierId c,f.mode) &&
      frame.axes.1.base == (f.freq.toFtw? c.passFactor).map (·,f.phase.toPof) do
    throw "stage mixed a pending word with the active tone"
  let (_,committed) ← (CompileM.commitPort c).run pending
  unless (lane committed).active == frame && (lane committed).staged.isNone do
    throw "port commit lost a pending frame"
  let full : Word := 0xf1000000
  for (other,fte,ape) in [(f,full,0),(a,0,full),({t with phase := 0.25·turn},full,0)] do
    let (_,joined) ← (CompileM.constBranch (issue t) (issue other)).run {}
    unless (lane joined).active.tone.isNone do throw "inherited a disagreeing tone"
    rejected "unknown" ((CompileM.updateTone c {}).run joined)
    let (_,next) ← (issue t).run joined
    let axes := (lane next).active.axes
    unless axes.1.control == fte && axes.2.control == ape do
      throw "Indexed lost a common axis"
    let set (x : StaticTone) := c.localRt.set (.const x.freq) (.const x.amp) (.const x.phase)
    let (_,result) ← SubM.buildLocal 1 (do
      SubM.ifNonZero (.arg 0) (set t) (set other)
      set t
      SubM.ret [])
    unless (result.frame c.sbg).axes == axes do throw "different CALL axis facts at join"
  -- A retained AP0 can justify a later sparse write only if the back
  -- edge still supplies it, even though the physical frequency is unknown.
  let (_,joined) ← (CompileM.constBranch (issue t) (issue f)).run {}
  rejected "retry body changes" ((CompileM.repeatUntil 2 (issue a)).run joined)
  discard ((CompileM.repeatUntil 2 (issue t)).run joined)

private def axisEvidence : Except String Unit := do
  rawFrames
  commitFrames
  let set := c.localRt.set (.const 10·MHz) (.const 0.25·FS)
  let reg := c.localRt.set (.reg (.arg 0)) (.const 0.25·FS)
  let facts (body : SubM (.rwg .full) Unit) := do
    let (_,s) ← SubM.buildLocal 1 (do body; SubM.ret [])
    return (s.frame c.sbg).axes
  let check (name : String) (body : SubM (.rwg .full) Unit) (f a : Word) := do
    let (x,y) ← facts body
    unless x.control == f && y.control == a do
      throw s!"{name} FTE={x.control} APE={y.control}"
  let full := (0xf1000000 : Word)
  check "unknown register" (do reg; reg) 0x11000000 0
  check "logical anchor" (do
    c.localRt.anchor ⟨.const 10·MHz,.const 0.25·FS,.const .zero,false⟩
    set) full full
  check "common amplitude" (do
    SubM.ifNonZero (.arg 0) set (c.localRt.set (.const 12·MHz) (.const 0.25·FS))
    set) full 0
  check "common base" (do SubM.ifNonZero (.arg 0) set set; set) 0 0
  check "missing arm" (do SubM.ifNonZero (.arg 0) set (pure ()); set) full full
  check "back edge" (do set; SubM.countLoop 2 set) full full
  check "empty loop" (do set; SubM.countLoop 0 reg; set) 0 0
  let raw : SubM (.rwg .full) Unit := SubM.emitOp (.rwgStage c.sbg {})
  check "raw overwrite" (do set; raw; SubM.emitOp (.rwgCommit 1 0 0 0); set) full full
  rejected "pending stage at counted back edge" (facts (SubM.countLoop 2 raw))

private def reloads (p : ProgramM rack Unit) : Except String (List (Nat × Word × Word)) := do
  let (events, _) ← pointEvents (delay := fun _ => 3) p
  return events.toList.filterMap fun e => do
    let .capture _ lanes := e.output | none
    let row ← lanes[0]?
    return (e.cycle, row[1], row[6])

private def siblingCarry : Except String Unit := do
  let set (lane : RfChan rack) (f : Freq) (reset := false) :=
    ProgramM.lower do lane.set f 0.25·FS (phaseReset := reset); wait 1·us
  let arm := set c 10·MHz true
  let replace := set c 10·MHz false
  let peer := set sib 12·MHz false
  let other := set siblingGate 12·MHz false
  let run (body : CompileM rack Unit) := body.runRTProgram (master := some 0)
  let reject (body : CompileM rack Unit) := rejected "live sibling SBG" (run body)
  reject (arm *> peer)
  for join in [CompileM.constBranch arm (pure ()), CompileM.constBranch (pure ()) arm,
      CompileM.constBranch arm replace, CompileM.constBranch replace arm] do
    reject (join *> peer)
    reject (CompileM.constBranch join (pure ()) *> peer)
    discard (run (join *> other))
    discard (run (join *> replace *> peer))
    reject (CompileM.repeatUntil 2 (peer *> join))
  -- Disagreeing static tones lose the value but retain a safe latch.
  discard (run (CompileM.constBranch replace (set c 11·MHz false) *> peer))
  let cycle := peer *> arm
  reject (cycle *> cycle)
  reject (CompileM.repeatUntil 2 cycle)
  discard (run (CompileM.repeatUntil 0 cycle *> peer))
  discard (run (CompileM.repeatUntil 1 cycle))
  reject (CompileM.repeatUntil 1 cycle *> peer)
  discard (run (CompileM.repeatUntil 3 (cycle *> replace) *> peer))
  let localArm := c.localRt.set (.const 10·MHz) (.const 0.25·FS) (phaseReset := true)
  let localPeer := sib.localRt.set (.const 12·MHz) (.const 0.25·FS)
  let localReplace := c.localRt.set (.const 10·MHz) (.const 0.25·FS)
  let raw (body : SubM (.rwg .full) Unit) := SubM.build 0 (body *> SubM.ret [])
  let pair := localPeer *> localArm
  let count := SubM.countLoop (k := .rwg .full)
  let bad := "incompatible device state at counted back edge"
  rejected "live sibling SBG" (raw (pair *> pair))
  rejected bad (raw (count 2 pair))
  rejected "pending stage at counted entry"
    (raw (SubM.emitOp (.rwgStage c.sbg {}) *> count 2 pair))
  discard (raw (count 1 pair))
  rejected "live sibling SBG" (raw (count 1 pair *> localPeer))
  discard (raw (count 3 (pair *> localReplace)))
  let moving := do
    localPeer
    localReplace
    discard (c.localRt.beginRamp (.const 11·MHz) (.const 0.25·FS) 1·us)
  let openPort : SubM (.rwg .full) Unit := SubM.emitOp (.pdmWrite 0)
  let flat := do
    openPort
    localReplace
    discard (c.localRt.beginRamp (.const 10·MHz) (.const 0.25·FS) 1·us)
  rejected "expected steady tone" (raw (flat *> discard c.localRt.known))
  discard (raw (flat *> discard (c.localRt.known (finish := true))))
  rejected "no evolving ramp" (raw (localReplace *> discard (c.localRt.known (finish := true))))
  discard (raw (openPort *> count 1 moving))
  rejected bad (raw (openPort *> count 2 moving))
  rejected bad (raw (count 2 openPort))

rtdef openSibling : Source.Callable rack [] [] := do siblingGate.on; wait 1·us

private def retrySelectors : Except String Unit := do
  let run (body : CompileM rack Unit) := body.runRTProgram (master := some 0)
  let retry := CompileM.repeatUntil (rig := rack)
  let reject (body : CompileM rack Unit) :=
    rejected "retry changes a PDM entry selector" (run (retry 2 body))
  let ramp := ProgramM.lower do
    wait 1·us
    c.set 10·MHz 0.25·FS
    wait 1·us
    c.rampFreq 13·MHz 3·us
    wait 1·us
  let shut := ProgramM.lower do c.off; wait 1·us
  let start := ProgramM.lower do c.on; wait 1·us
  let other := ProgramM.lower do siblingGate.on; wait 1·us
  let fire := ProgramM.lower (r := rack) do wait 1·us; call openSibling (); wait 1·us
  let cut := ProgramM.lower do waitTrigger trig
  for change in [shut,other,fire] do
    let body := ramp *> change
    rejected "port" (run (body *> body))
    discard (run (retry 0 body))
    discard (run (retry 1 body))
    reject body
    reject (retry 1 body)
    reject (ramp *> cut *> change)
  reject (CompileM.par ramp (pure ()) *> shut)
  reject (CompileM.constBranch ramp (pure ()) *> shut)
  reject (ramp *> CompileM.constBranch shut start)
  reject (Pulses.Rwg.pulseEntry c *> start)
  discard (run (retry 3 (start *> ramp *> shut)))
  discard (run (retry 3 (ramp *> start)))
  discard (run (retry 3 ramp))
  -- Unrolling succeeds, but the first write of the second trip now
  -- inherits a different selector. A back edge reuses the old word.
  let words (body : CompileM rack Unit) : Except String (List Word) := do
    let (_, .island m, _) ← run (body *> body) | throw "expected a single island"
    return (m.sites 1).filterMap fun row => match row.op with
      | .peripheral (.pdmWrite w) => some w
      | _ => none
  unless (← words (start *> other)) == [0x1110,0x1100,0x1100,0x1100] &&
      (← words (start *> fire)) == [0x1110,0x1100] do throw "lost inherited selector"
  for pair in [start *> other,start *> fire,fire *> start] do
    reject pair
    discard (run (start *> other *> retry 2 pair))
  let both := discard (CompileM.par start other)
  unless (← words both) == [0x1100,0x1100] do throw "simultaneous selectors"
  discard (run (retry 3 both))
  reject (other *> cut *> start)
  rejected "retry changes a PDM entry selector" (run (other *> cut *> retry 2 start))
  -- Raw staged ramps have no logical hotPort read. Physical capture
  -- must still register the entry condition.
  let physical : CompileM rack Unit := do
    let t : StaticTone := {freq := 10·MHz, amp := 0.25·FS}
    CompileM.Core.wait 1·us
    let base := linearRamp (← CompileM.tuning c t.freq) 0 t.amp.toAp0 0 t.phase.toPof
    CompileM.stageTone c base (.segment
      ⟨.evolving t.freq (some t.freq), .evolving t.amp (some t.amp), t.phase⟩)
    CompileM.commitPort c
    CompileM.Core.wait 1·us
    CompileM.writeTone c t
    CompileM.Core.wait 1·us
  reject (physical *> shut)
  discard (run (retry 2 (start *> physical *> shut)))

private def phaseSet : Sequence rack := do
  c.set 10·MHz 0.25·FS (phaseReset := true)
  wait 1·us

rtdef armPhase : Source.Callable rack [] [] := do phaseSet

rtdef periodicPhase : Source.Callable rack [] [] := do wait 1·us; phaseSet

rtdef splitPhase := fun (flag : .bit) => do
  Source.Builder.choose (.flag flag)
    (do wait 1·us; phaseSet)
    (do wait 1·us; c.set 10·MHz 0.25·FS; wait 1·us)
private def pendingClear (moving : Bool) : CompileM rack Unit := do
  let h ← Tests.MachineFixture.subroutine 1 0 (do SubM.writeRwgToneData {sbg := 0}; SubM.ret [])
  let tone : StaticTone := {freq := 10·MHz, amp := 0.25·FS}
  CompileM.Core.wait 1·us
  if moving then
    let base := linearRamp (← CompileM.tuning c tone.freq) 0 tone.amp.toAp0 0 tone.phase.toPof
    CompileM.stageTone c base (.segment
      ⟨.evolving tone.freq (some tone.freq), .evolving tone.amp (some tone.amp), tone.phase⟩)
    CompileM.commitPort c
  else CompileM.stageStatic c tone
  CompileM.Core.wait 1·us
  CompileM.runIsoSubroutine h
  CompileM.Core.wait 1·us
private def skewReset (delay : Duration) : CompileM rack Unit := do
  let h ← Tests.MachineFixture.subroutine 1 0 (do
    SubM.writeRwgToneData {sbg := 0, fteBase := 0x11000010}
    SubM.emitOp (.rwgCommit 1 0 0 0)
    SubM.ret [])
  CompileM.Core.wait 5·us
  CompileM.runIsoSubroutine h
  CompileM.Core.wait 1·us
  CompileM.writeTone {c with sbgDelay := delay} {freq := 10·MHz, amp := 0.25·FS}
  CompileM.Core.wait 1·us
rtdef periodicPeer : Source.Callable rack [] [] := do
  wait 1·us
  sib.set 12·MHz 0.25·FS
  wait 1·us
  phaseSet

-- Raw countBack bypasses source-level sample placement. Both variants
-- have identical timing and differ only in the last reset bit.
private def rawPeriodic (reset : Bool) : RTFunc (.rwg .full) :=
  let period : List (RTStmt (.rwg .full)) := [
    .writeRwgToneData {sbg := 1},.peripheral (.rwgCommit 1 0 0 0),.waitCycles 20,
    .writeRwgToneData {sbg := 0,fteBase := if reset then 0x11000010 else 0x11000000},
    .peripheral (.rwgCommit 1 0 0 0),.waitCycles 20]
  ⟨0,0,#[⟨0,[],.goto ⟨1,[]⟩⟩,⟨0,period,.countBack 4 66⟩,⟨0,[],.ret []⟩]⟩

private def phaseBoundary : Except String Unit := do
  let sel : Instr := .sfs fteAddr (.direct 0)
  let arm : List Instr := [.chi fteAddr 0x110,.clo fteAddr 16 .next]
  let clear : List Instr := [.chi fteAddr 0x110,.clo fteAddr 0 .next]
  let audit (words : List Instr) := auditCallWords (.rwg .full) false (sel :: words)
  let some yes := audit arm | throw "missing armed summary"
  let some no := audit (arm ++ clear) | throw "missing clear summary"
  let some either := diamondBoundary yes no | throw "missing branch summary"
  let some both := diamondBoundary no no | throw "missing clear intersection"
  unless yes.phaseArmed == [0] && no.phaseArmed.isEmpty && either.phaseArmed == [0] &&
      no.phaseCleared == [0] && both.phaseCleared == [0] && either.phaseCleared.isEmpty do
    throw "FTE bit lost at a branch or retained after clearing"
  let check (words : List Instr) (lanes : List (Fin 128)) := do
    let some out := audit words | throw "missing mask summary"
    unless out.phaseArmed == lanes do throw "incorrect per-lane phase summary"
  let some untouched := audit [] | throw "missing empty summary"
  let some partialClear := diamondBoundary no untouched | throw "missing partial clear"
  let some unknown := audit (clear ++ [.amk fteAddr (.reg 1) (.reg 2) .next]) |
    throw "missing dynamic summary"
  unless partialClear.phaseCleared.isEmpty && unknown.phaseCleared.isEmpty &&
      unknown.phaseArmed == [0] && !SbgLatch.covers (some ⟨false,true⟩) (some ⟨true,false⟩) do
    throw "unsound reset replacement"
  check (arm ++ [.sfs fteAddr (.direct 33)] ++ arm ++ [sel] ++ clear) [33]
  check (arm ++ [.amk fteAddr (.reg 1) (.imm 0) .next]) []
  check (arm ++ [.amk fteAddr (.xp 1 0) (.imm 0) .next]) [0]
  check [.amk fteAddr (.reg 1) (.reg 2) .next] [0]
  check [.amk fteAddr (.reg 1) (.reg 0) .next] []
  let scaled (n v : BitVec 8) : List Instr :=
    [.alu .shl 19 (.reg 2) (.imm n),.alu .bor 19 (.reg 19) (.imm v),
     .amk fteAddr (.reg 1) (.reg 19) .next]
  check (arm ++ scaled 20 0) []
  check (scaled 20 16) [0]
  check (scaled 4 0) [0]
  check (scaled 36 0) [0]
  check (scaled 20 0 ++ [.csr 19 scpAddr,.amk fteAddr (.reg 1) (.reg 19) .next]) [0]
  unless !SbgLatch.covered (r := rack) 1 [] yes.phaseArmed &&
      !SbgLatch.covered (r := rack) 1 [.generator 0 0] [] do
    throw "uncovered or foreign reset"
  let invoke : ProgramM rack Unit := do wait 1·us; call armPhase (); wait 1·us
  let peer : ProgramM rack Unit := do sib.set 12·MHz 0.25·FS; wait 1·us
  let replace : ProgramM rack Unit := do c.set 10·MHz 0.25·FS; wait 1·us
  let run (p : CompileM rack Unit) := p.runRTProgram (master := some 0)
  let reject (p : CompileM rack Unit) := rejected "live sibling SBG" (run p)
  let action := ProgramM.lower invoke
  let next := ProgramM.lower peer
  reject (pendingClear true)
  reject (pendingClear false)
  rejected "reordered RWG phase reset" (run (skewReset 3·us))
  discard (run (skewReset 0))
  let branch := ProgramM.lower (r := rack) do wait 1·us; call splitPhase true; wait 1·us
  discard (run branch)
  reject (branch *> next)
  let repeated (n : Nat) := ProgramM.lower (r := rack) do
    wait 1·us
    forRT n (call periodicPeer ()) (some 4·us)
    wait 1·us
  discard (run (repeated 1))
  reject (repeated 4)
  unless (compileRTFunc #[rawPeriodic false] 0 0 0).isSome &&
      (compileRTFunc #[rawPeriodic true] 0 0 0).isNone do
    throw "unchecked countBack phase reset"
  reject (action *> next)
  reject (CompileM.constBranch action (pure ()) *> next)
  reject (CompileM.repeatUntil 2 (next *> action))
  reject (action *> opaqueWrite *> next)
  reject (ProgramM.lower do invoke; waitTrigger trig; peer)
  let periodic : ProgramM rack Unit := do
    wait 1·us
    forRT 4 (call periodicPhase ()) (some 4·us)
    wait 1·us
  discard (run (ProgramM.lower periodic))
  reject (ProgramM.lower do periodic; peer)
  discard (run (ProgramM.lower do invoke; siblingGate.set 12·MHz 0.25·FS; wait 1·us))
  discard (run (ProgramM.lower do wait 1·us; call resetCall (); wait 1·us; peer))
  let capture (p : ProgramM rack Unit) (passes : Nat) := do
    let (events,_) ← pointEvents (delay := fun _ => 3) p passes
    return events.toList.filterMap fun e => do
      let .capture 0 lanes := e.output | none
      let row ← lanes[0]?
      return (e.cycle,row[1].getLsbD 4)
  let repeated ← capture periodic 4
  unless repeated == [(493,true),(1493,true),(2493,true),(3493,true)] do
    throw s!"unexpected counted phase strobes {repeated}"
  let called ← capture (do invoke; replace; peer) 1
  let direct ← capture (do wait 1·us; phaseSet; wait 1·us; replace; peer) 1
  unless called == direct && called == [(243,true),(743,false),(993,false)] do
    throw s!"unexpected phase observations {called} vs {direct}"

private def decisionBaseline : Except String Unit := do
  -- #643. Empty deployment should agree with ordinary compilation.
  let address : AddressMap solo := ⟨fun _ => ⟨0,0⟩, by decide⟩
  let d ← DeploymentPlan.check address (.single 0) [] []
  let pulse : ProgramM solo Unit := do wait 1·us; pin8.pulse 1·us; wait 1·us
  let withLocal : ProgramM solo Unit := do discard (wordVar 0 "x"); pulse
  let (_,a) ← CatSeq.compile (.single (0 : BoardId solo)) pulse
  let (_,b) ← CatSeq.compile (.single (0 : BoardId solo)) withLocal
  unless a.primary == (← d.compile pulse []).primary.primary && b.primary == a.primary && a.primary.size == 15 do
    throw "review #643 empty deployment witness"
  let localPulse ← d.compile withLocal []
  unless localPulse.primary.primary == b.primary && localPulse.finalEpoch.isNone do
    throw "empty deployment lost local entry"
  for hasLocal in [false,true] do
    let program : ProgramM solo Unit := do
      Source.Builder.stamp "before"
      outline hasLocal
      Source.Builder.stamp "after"
    let (_,direct) ← CatSeq.compile d.primary program
    let (_,plain) ← CatSeq.compile d.primary (outline hasLocal)
    let installed ← d.compile program []
    let (_,noLocal) ← CatSeq.compile d.primary (outline false)
    unless installed.channels.isEmpty && installed.finalEpoch.isNone &&
        (installed.primary.info matches .scheduled ..) && noLocal.primary == direct.primary do
      throw "empty deployment changed entry contract"
    for i in d.primary.members.attach do
      unless installed.primary.image i == direct.image i && direct.image i == plain.image i do
        throw "empty deployment changed stamped CALL image"
  -- #645. Compare both FTE and APE on the second physical capture.
  let initial : Nat × Word × Word := (243,0xf1000000,0xf1000000)
  axisEvidence
  mixedControls
  siblingCarry
  retrySelectors
  phaseBoundary
  captureRoles
  checkRepeated (sameIssue false true) (sameIssueCall false true)
    [(493,0x33400000,0xf1000000),(743,0xf1000000,0),(993,0xf1000000,0x11000000)]
  checkRepeated chainedAxes chainedCall
    [(493,0x33400000,0xf1000000),(743,0xf1000000,0x33200000),
     (993,0,0x31000000),(1243,0x11000000,0x31000000)]
  anchorAliases
  checkRepeated warmFork warmForkCall
    [(493,0xf1000000,0xf1000000),(743,0x33400000,0),
     (993,0x31000000,0),(1243,0x31000000,0x11000000)]
  anchorBindings false
  anchorBindings true
  editedAnchors
  patchSelection
  patchAlignment
  patchInputs
  unless (← reloads (do wait 1·us; sameCarrier; wait 1·us)) == [initial,(493,0,0)] &&
      (← reloads (do wait 1·us; call repeated (); wait 1·us)) == [initial,(493,0,0)] do
    throw "repeated carrier diverged at the call boundary"
  -- Onboard requires the transient amplitude to return to zero.
  checkOrders
  checkRepeated flatSegments flatCall [(493,initial.2),(743,0,0),(1243,0,0),
    (1493,0,0),(1993,0,0),(2243,0,0),(2743,0,0),(2993,0x11000000,0x11000000)]
  checkRepeated returned returnCall [initial,(493,0,0),(743,0x11000000,0x11000000)]
  checkRepeated aliasCase aliased [initial,(493,0,0),(743,0x11000000,0x11000000)]
  checkRepeated resetCase resetCall [initial,(493,0,0),(743,0x11000010,0),(993,0x11000000,0x11000000)]
  -- #647. The first job alone does not explain the preload demand.
  unless (← reloads (do wait 1·us; busyStart; wait 1·us)) == [(245,initial.2)] do
    throw "review #647 inline RF witness"
  let (inlineEdges,_) ← pointEvents (delay := fun _ => 3) (do wait 1·us; busyStart; wait 1·us)
  let (callEdges,_) ← pointEvents (delay := fun _ => 3) (do wait 1·us; call busyCall (); wait 1·us)
  let ttl := callEdges.toList.filterMap fun e => do
    let .ttl w := e.output | none
    return (e.cycle,w)
  unless callEdges == inlineEdges && ttl == [(243,1)] do throw "late RF changed TTL or capture"
  rejected "source deadlines straddle branch control"
    (reloads (do wait 1·us; call tight true; wait 1·us))
  for flag in [true,false] do
    let invoke : ProgramM rack Unit := call shortExit flag
    let (events,park) ← pointEvents (delay := fun _ => 3) (wait 1·us *> invoke)
    let edges := events.toList.filterMap fun e => do
      let .ttl w := e.output | none
      return (e.cycle,w)
    unless edges == [(243,1),(343,0)] && park > 352 do throw s!"short branch exit {edges} {park}"
    rejected "exclusive CALL interval" (pointEvents (delay := fun _ => 3)
      (wait 1·us *> invoke *> gate.high *> wait 1·us))
    let xs ← reloads (do wait 1·us; call (splitEnd false) flag; wait 1·us)
    unless xs.map Prod.fst == [493,743,1243] do throw s!"shifted branch join {xs}"
    let branch (patch : Bool) := reloads (do wait 1·us; call (asymmetric patch) flag; wait 1·us)
    let ys ← branch true
    unless ys == (← branch false) && ys.map Prod.fst == (if flag then [243,993] else [243,593,993]) do
      throw "asymmetric CALL shifted a committed edge"

private def control : Except String Unit := do
  for localVar in [false,true] do
    let (_,body) ← (outline localVar).run
    let ir ← Source.ControlIR.prepare Entry.needs body
    unless ir.requirements == ⟨localVar,false,false⟩ do throw "unexpected execution requirement"
    let t ← Source.ControlIR.timed body
    let [(.external (.invoke (.wired q) _) dt _,atTick)] := t.trace.events.filter
      (fun e => e.1 matches .external (.invoke ..) ..) | throw "lost wired call"
    unless q.callee.name == blink.name && dt == 1·us && atTick.lower == 2·us do
      throw "changed call identity or clock"
  let both : ProgramM rack Unit := do
    let x ← wordVar 0 "x" 0
    x.set 1
    c.on
  let (_,body) ← both.run
  let ir ← Source.ControlIR.prepare Entry.needs body
  unless ir.requirements == ⟨true,true,false⟩ do throw "lost mixed requirements"
  rejected "no common placement" (CatSeq.compile (.single (0 : BoardId rack)) both)
  let cut : ProgramM rack Unit := do waitTrigger trig
  let (_,body) ← cut.run
  let plan ← DeploymentPlan.check addr (← domain fabric) [] []
  rejected "synchronization" (plan.resolveEpoch body)
  let fork : ProgramM rack Unit := parAll [cut,wait 1·us]
  rejected "structured control in rigid scope" (CatSeq.compile (.single (0 : BoardId rack)) (do
    let f ← wordVar 0 "f"
    f.set 1
    fork))
  let projected : ProgramM rack Unit := do discard (wordVar 1 "p"); c.on
  let single := SyncFabric.single (1 : BoardId rack)
  let (_,simple) ← CatSeq.compile single (do c.on)
  let (_,withDeclaration) ← CatSeq.compile single projected
  unless simple.primary == withDeclaration.primary do throw "declaration changed RF placement"
  rejected "local outside synchronization domain" (CatSeq.compile single (do
    discard (wordVar 0 "other")
    c.on))
  rejected "duplicate local" (CatSeq.compile single (do
    discard (wordVar 1 "duplicate")
    discard (wordVar 1 "duplicate")
    c.on))
  let multi ← domain fabric
  let program (mark : ProgramM rack Unit) : ProgramM rack Unit := do
    wait 1·us
    pin.high
    mark
    at 2·us do c.set 10·MHz 0.25·FS
    wait 1·us
  let (_,ref) ← CatSeq.compile multi (program (pure ()))
  let (_,extra) ← CatSeq.compile multi (program (discard (wordVar 1 "unused" 99)))
  for i in multi.members.attach do
    unless ref.image i == extra.image i do throw "unused declaration changed synchronized image"
  let escaped : ProgramM solo (Source.Cell solo) := wordVar 0 "escaped" 55
  let (cell,kept) ← CatSeq.compile (.single (0 : BoardId solo)) escaped
  let .control entry := kept.info | throw "returned handle lost its frame"
  unless (entry.locals.lookup cell).isSome do throw "lost returned local"
  let capture : ProgramM solo (Unit → Source.Cell solo) := do
    let x ← wordVar 0 "captured" 7
    return fun _ => x
  let (f,retained) ← CatSeq.compile (.single (0 : BoardId solo)) capture
  let .control entry := retained.info | throw "escaping closure lost its frame"
  unless (entry.locals.lookup (f ())).isSome do throw "lost captured local"
  let template : B := do
    par
    | waitTrigger trig
    | wait 1·us
  rejected "synchronization" (Source.Builder.prepare template 0 rfl)

private def controlTiming : Except String Unit := do
  let gaps (p : ProgramM solo Unit) := do
    let [(a,512),(b,768),(c,512),(e,0)] ← bench p | throw "CE3: marker sequence"
    return (b-a,c-b,e-c)
  unless (← gaps (outline false)) == (250,250,250) &&
      (← gaps (outline true)) == (250,250,250) do throw "CE3: CALL gaps"
  for localVar in [false,true] do
    let start := 2
    let edges ← replayAt (0 : BoardId skew) (timedBlink localVar)
    unless edges.map (fun (t,v) => (t + 11 - start,v)) ==
        [(250,512),(500,768),(750,512),(1000,0)] do throw s!"calibrated CALL drift {edges}"
  rejected "entry deadline missed" (bench (do
    let v ← wordVar 0 "v" 7
    v.set 8
    wait 32·ns
    call blink ()
    wait 1·us))
  rejected "entry deadline missed" (bench (do
    let v ← wordVar 0 "v" 7
    v.set 8
    wait 1·us
    call blink ()
    wait 4·ns))
  let es ← replayAt (0 : BoardId skew) (skewCall 2·us)
  unless es == [(489,256),(739,0)] do throw s!"register calibration {es}"
  rejected "entry deadline missed" (replayAt (0 : BoardId skew) (skewCall 88·ns))
  rejected "out-of-order endpoint access" (bench rev)
  rejected "out-of-order endpoint access" (bench (do discard (wordVar 0 "r"); rev))
  unless (← bench late) == [(502,256)] do throw "CE4: lag"
  unless (← bench (do discard (wordVar 0 "l"); late)) == [(502,256)] do throw "CE4: declaration shifted lag"

private abbrev rspRack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.rsp,0,fun _ => 0⟩]⟩
private def servo0 : ServoOut rspRack := ⟨1,rfl,0,0x80000⟩
private def servo1 : ServoOut rspRack := ⟨1,rfl,1,0x80000⟩
private def dac0 : DacOut rspRack := ⟨1,rfl,0,123⟩
private def controls : RspControl rspRack := ⟨1,rfl⟩
private def backwards (first second : Sequence rspRack) : Sequence rspRack := do
  wait 2·us
  first
  lead 1·us do second
  wait 1·us

rtdef reverseDac : Source.Callable rspRack [] [] := do backwards dac0.reset dac0.shutdown
rtdef reverseServo : Source.Callable rspRack [] [] := do
  backwards (servo0.pidConfig [] 0) (servo0.pidConfig [] 0)
rtdef reverseControl : Source.Callable rspRack [] [] := do
  backwards (controls.setAdc 1) (controls.setAdc 0)
rtdef separateBanks : Source.Callable rspRack [] [] := do
  backwards (servo0.pidConfig [] 0) (servo1.pidConfig [] 0)

rtdef reverseDacAfterJoin := fun (flag : .bit) => do
  Source.Builder.choose (.flag flag) (do wait 2·us; dac0.reset) (do wait 1·us; dac0.shutdown)
  lead 500·ns do dac0.shutdown
  wait 1·us

rtdef reversedTone := do
  wait 2·us
  c.set 10·MHz 0.25·FS
  lead 1·us do c.set 11·MHz 0.25·FS
  wait 1·us

rtdef reversedPortRead := do
  wait 2·us
  c.on
  lead 1·us do c.set 11·MHz 0.25·FS
  wait 1·us

private def servoCase : Sequence rspRack := do
  servo1.pidConfig [] 0x11800000
  wait 1·us
  par
  | do wait 1·us; servo0.pidConfig [⟨.offset, 9⟩] 0
  | servo1.pidConfig [] 0
  wait 1·us

private def servoMirror : Sequence rspRack := do
  servo1.pidConfig [] 0x11800000
  wait 1·us
  par
  | servo1.pidConfig [] 0
  | do wait 1·us; servo0.pidConfig [⟨.offset, 9⟩] 0
  wait 1·us
private abbrev two : Rig := ⟨#[⟨.master,1,fun _ => 2⟩,⟨.rwg .full,4,fun p => if p==0 then 3 else 5⟩]⟩
private def a : RfChan two := .onPort 1 .full 0
private def b : RfChan two := .onPort 1 .full 1
private def multi (mirror : Bool) : Sequence two := do
  a.on
  b.on
  wait 1·us
  let stagePair (f g : Freq) (amp : Amp) : Sequence two :=
    let left : Sequence two := a.set f amp
    let right : Sequence two := do wait 8·ns; b.set g amp
    parAll (if mirror then [right,left] else [left,right])
  stagePair 10·MHz 20·MHz 0.25·FS
  wait 1·us
  stagePair 0·MHz 0·MHz 0·FS
  wait 1·us
  a.off
  b.off
  wait 1·us

private def admissionCases : Except String Unit := do
  let rsp : BroadcastPlan rspRack := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
  let rwg : BroadcastPlan two := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
  let rspAddr : AddressMap rspRack := ⟨fun i => ⟨0,if i.val == 0 then 0 else 2⟩,by decide⟩
  let single := SyncFabric.single (1 : BoardId rspRack)
  let checkOrder (p : Sequence rspRack) (fn : Source.Callable rspRack [] []) := do
    let order := "out-of-order endpoint access"
    rejected order (CatSeq.compile single p)
    rejected order (Source.Builder.prepare (s := Schema.empty) p 0 rfl)
    rejected order fn.project
    rejected order (CatSeq.compile single (do wait 1·us; call fn (); wait 1·us))
  rejected "out-of-order endpoint access" reverseDacAfterJoin.project
  rejected "out-of-order endpoint access" reversedTone.project
  rejected "out-of-order endpoint access" reversedPortRead.project
  checkOrder (backwards dac0.reset dac0.shutdown) reverseDac
  checkOrder (backwards (servo0.pidConfig [] 0) (servo0.pidConfig [] 0)) reverseServo
  checkOrder (backwards (controls.setAdc 1) (controls.setAdc 0)) reverseControl
  discard (CatSeq.compile single (do wait 1·us; call separateBanks (); wait 1·us))
  let servo (p : Sequence rspRack) : Except String Unit := do
    discard (CatSeq.compile (← domain rsp) p)
    let (_, .island island,_) ← (ProgramM.lower p).runRTProgram (master := some 0)
      | throw "missing RSP island"
    let (_,schedule) ← Source.Builder.prepare (p : Source.Builder rspRack {schema := Schema.empty} Unit) 0 rfl
    let host ← Pipeline.RTMQ.Host.compile schedule (← Schema.empty.bind [])
    Tests.Host.compare island 1 {ext.board := {},rsm := 4} host.boards[1].2.data
    rejected "unsupported Onboard target" (compileTemplate 37 rsp rspAddr (p : Source.Builder rspRack {schema := Schema.empty} Unit))
  servo servoCase
  servo servoMirror
  servo (do
    lag 1·us do servo0.pidConfig [] 0
    servo1.pidConfig [] 0
    wait 2·us)
  servo (do
    wait 1·us
    servo1.pidConfig [] 0
    lead 1·us do servo0.pidConfig [] 0
    wait 1·us)
  let fork : CompileM rspRack Unit := do
    ProgramM.lower do servo1.pidConfig [] 0x11800000; wait 1·us
    CompileM.parallelActions [ProgramM.lower (do wait 1·us; servo0.pidConfig [⟨.offset, 9⟩] 0),
      ProgramM.lower (servo1.pidConfig [] 0)]
    CompileM.Core.wait 1·us
  discard (fork.runRTProgram (master := some 0))
  for mirror in [false,true] do
    let dangerous : Sequence rspRack := do
      servo1.pidConfig [] 0x11800000
      wait 1·us
      let release : Sequence rspRack := do wait 1·us; servo1.pidConfig [] 0
      let write : Sequence rspRack := servo0.pidConfig [⟨.offset, 9⟩] 0
      parAll (if mirror then [release,write] else [write,release])
      wait 1·us
    let why := "RF1 live route reads DSP 24"
    rejected why (CatSeq.compile (← domain rsp) dangerous)
    rejected why (Pipeline.RTMQ.Host.compileTemplate rsp
      (dangerous : Source.Builder rspRack {schema := Schema.empty} Unit) (← Schema.empty.bind []))
    rejected why (compileTemplate 37 rsp rspAddr
      (dangerous : Source.Builder rspRack {schema := Schema.empty} Unit))
  for mirror in [false,true] do
    let pdm : Sequence two := do
      let pair (x y : Sequence two) : Sequence two :=
        let late : Sequence two := do wait 8·ns; y
        parAll (if mirror then [x,late] else [late,x])
      pair a.on b.on
      wait 1·us
      pair a.off b.off
    let (l,r) ← images pdm
    unless l == r && l.size == 2 do throw "CE9: PDM release drift"
    discard (CatSeq.compile (← domain rwg) (multi mirror))
    let (x,y) ← images (multi mirror)
    unless x == y && (captures x).map (fun z => (z.1,z.2.2.toNat)) ==
        [(253,0x0a3d70a4),(253,0x147ae148),(505,0),(505,0)] do throw "CE9: different coalesced strobes"

-- An equal lower bound alone cannot remove a capture from a fixed layout.
private def constantEdit : Except String Unit := do
  let p : Sequence rack := do
    c.set 10·MHz 0.25·FS
    wait 1·us
    c.update {freq? := some 10·MHz}
    wait 1·us
    c.set 0·MHz 0·FS
    wait 1·us
  let (ref,park) ← pointEvents p
  let times (es : Array ImageReplay.Event) := (captures es).map Prod.fst
  unless times ref == [22,522] do throw "unexpected point patch"
  let run (hi : Freq) (fixed : Bool) := do
    let s ← Schema.create [⟨"f", .frequency 10·MHz,.frequency hi⟩]
    let f ← Source.Expr.parameter {schema := s} "f" .frequency
    let t : Source.Builder rack {schema := s} Unit := do
      c.set f 0.25·FS
      wait 1·us
      c.update {freq? := some 10·MHz}
      wait 1·us
      c.set 0·MHz 0·FS
      wait 1·us
    boundEvents t [("f",.frequency 10·MHz)] park none fixed
  unless (← run 10·MHz true) == ref do throw "singleton RF patch drift"
  unless times (← run 12·MHz false) == [22,272,522] do throw "lost a varying RF patch"

private def singleton : Except String Unit := do
  let literal (freq : Freq) (gap : Duration) : Sequence rack := do
    gate.high
    wait 4·ns
    c.set freq 0.25·FS
    wait gap
    c.set 10·MHz 0.25·FS
    wait 1·us
    c.set 0·MHz 0·FS
    wait 1·us
    gate.low
    wait 1·us
  for hi in [10·MHz,12·MHz] do
    let folded := hi == 10·MHz
    let s ← Schema.create [⟨"f", .frequency 10·MHz,.frequency hi⟩,
      ⟨"gap",.duration 1·us,.duration (if folded then 1·us else 3·us)⟩]
    let f ← Source.Expr.parameter {schema:=s} "f" .frequency
    let width ← Source.Expr.parameter {schema:=s} "gap" .duration
    let p : Source.Builder rack {schema:=s} Unit := do
      gate.high
      wait 4·ns
      c.set f 0.25·FS
      Source.Builder.waitFor width
      c.set 10·MHz 0.25·FS
      wait 1·us
      c.set 0·MHz 0·FS
      wait 1·us
      gate.low
      wait 1·us
    let args (freq : Freq) (gap : Duration) := [("f",Template.Value.frequency freq),("gap",.duration gap)]
    let gap := if folded then 1·us else 3·us
    let (expected,park) ← pointEvents (literal 10·MHz 1·us)
    let patch ← if folded then pure (expected,park) else pointEvents (literal hi gap)
    let actual ← boundEvents p (args 10·MHz 1·us) park (some (args hi gap,patch)) folded
    unless actual == expected do throw "one-tick TTL/RF placement or fixed suffix drift"

-- A variable residual belongs in the free interval, which can be on
-- either side of the staging words. Exercise both entry and port holds.
private def variablePreload : Except String Unit := do
  let s ← Schema.create [⟨"gap",.duration 1·us,.duration 3·us⟩]
  let width ← Source.Expr.parameter {schema:=s} "gap" .duration
  let other : RfChan rack := .onPort 1 .full 1
  let run (start : Sequence rack) (target : RfChan rack) (finish : Sequence rack) := do
    let tail : Sequence rack := do
      target.set 12·MHz 0.25·FS
      wait 1·us
      target.set 0·MHz 0·FS
      wait 1·us
      finish
    let p : Source.Builder rack {schema:=s} Unit := do
      start
      Source.Builder.waitFor width
      tail
    let (expected,park) ← pointEvents (do start; wait 1·us; tail)
    let patch ← pointEvents (do start; wait 3·us; tail)
    let actual ← boundEvents p [("gap",.duration 1·us)] park (some ([("gap",.duration 3·us)],patch)) false
    unless actual == expected do throw "variable RF preload drift"
  run (pure ()) c (pure ())
  run c.on c (do c.off; wait 1·us)
  run (c.set 10·MHz 0.25·FS) other (do c.set 0·MHz 0·FS; wait 1·us)
  run (do c.set 10·MHz 0.25·FS; wait 20·ns; gate.high) c (do gate.low; wait 1·us)

private def variableSlopes : Except String Unit := do
  let s ← Schema.create [⟨"freq",.frequency 11·MHz,.frequency 14·MHz⟩,
    ⟨"amp",.amplitude 0.3·FS,.amplitude 0.4·FS⟩]
  let f ← Source.Expr.parameter {schema:=s} "freq" .frequency
  let a ← Source.Expr.parameter {schema:=s} "amp" .amplitude
  let start : Sequence rack := do
    c.on
    wait 1·us
    c.set 10·MHz 0.25·FS
    wait 1·us
  let stop : Sequence rack := do
    wait 1·us
    c.set 0·MHz 0·FS
    wait 1·us
    c.off
    wait 1·us
  let p : Source.Builder rack {schema:=s} Unit := do
    start
    c.rampFreqFor f (.lit 5·us)
    wait 1·us
    c.rampAmpFor a (.lit 5·us)
    stop
  let ramp (freq : Freq) (amp : Amp) : Sequence rack := do
    start
    c.rampFreq freq 5·us
    wait 1·us
    c.rampAmp amp 5·us
    stop
  let (expected,park) ← pointEvents (ramp 11·MHz 0.3·FS)
  let patch ← pointEvents (ramp 14·MHz 0.4·FS)
  let actual ← boundEvents p [("freq",.frequency 11·MHz),("amp",.amplitude 0.3·FS)] park
    (some ([("freq",.frequency 14·MHz),("amp",.amplitude 0.4·FS)],patch)) false
  unless actual == expected do throw "dynamic ramp capture or stop drift"

rtdef gated := do c.pulse 1·us

rtdef conflictingRoute := do
  servo1.pidConfig [] 0x11800000
  wait 1·us
  servo0.pidConfig [⟨.offset, 9⟩] 0
  wait 1·us
  servo1.pidConfig [] 0

rtdef openRamp := do
  c.set 10·MHz 0.25·FS
  wait 1·us
  c.rampFreqTo 11·MHz 1·us
  wait 1·us

private def otherPortUnknown (cached inline_ : Bool) : Except String Unit := do
  let other : RfChan rack := .onPort 1 .full 1
  let body : CompileM rack Unit := do
    ProgramM.lower (do c.on; wait 1·us)
    if cached then ProgramM.lower (do call openRamp (); wait 1·us)
    CompileM.constBranch (ProgramM.lower other.on) (ProgramM.lower other.off)
    let (_,unknown) := (← get).pdm 1
    unless unknown == 0x70 do throw "expected an unknown gate on RF1 only"
    if inline_ then
      ProgramM.lower (do
        c.set 10·MHz 0.25·FS
        wait 1·us
        c.rampFreq 11·MHz 1·us
        wait 1·us)
    else ProgramM.lower (do call openRamp (); wait 1·us)
  let (_,_,env) ← body.runRTProgram (master := some 0)
  unless (env 1).functions.size == (if inline_ then 0 else 1) do
    throw "a change on RF1 invalidated the RF0 service"

rtdef coldRamp := do
  c.off
  wait 1·us
  c.set 10·MHz 0.25·FS
  wait 1·us
  c.rampFreqTo 11·MHz 1·us

rtdef retrigger := do
  c.set 10·MHz 0.25·FS (phaseReset := true)
  wait 1·us
  sib.set 11·MHz 0.25·FS

rtdef cold := do
  c.off
  wait 1·us
  c.set 10·MHz 0.25·FS
  wait 1·us

def check : Except String Unit := do
  aliases
  rfClaims
  branchClaims
  admissionCases
  ttlAdmission
  decisionBaseline
  control
  controlTiming
  order
  let fab ← domain fabric
  discard (CatSeq.compile fab (do call gated ()))
  rejected "closed port" (CatSeq.compile fab (do c.on; wait 1·us; call gated ()))
  rejected "closed port" (CatSeq.compile fab (do
    call gated ()
    wait 1·us
    c.on
    wait 1·us
    call gated ()))
  rejected "RF1 live route reads DSP 24" (ProgramM.lower (r := rspRack)
    (do call conflictingRoute ()) |>.runRTProgram (master := some 0))
  otherPortUnknown false true
  otherPortUnknown false false
  otherPortUnknown true false
  -- A fresh structured frame cannot assume a parked board or idle routes.
  rejected "unsupported entry" (CatSeq.compile (.single (1 : BoardId rack)) (do
    let v ← wordVar 1 "v"
    wait 1·us
    call cold ()
    v.set 1
    wait 1·us
    call gated ()))
  rejected "unsupported entry" (CatSeq.compile (.single (1 : BoardId rspRack)) (do
    let v ← wordVar 1 "v"
    v.set 1
    wait 1·us
    call conflictingRoute ()))
  rejected "open PDM" (CatSeq.compile fab (do call coldRamp ()))
  rejected "live sibling" (CatSeq.compile fab (do call retrigger ()))
  let p : ProgramM rack Unit := do call cold ()
  discard (CatSeq.compile fab p)
  let inlinePreset : Sequence rack := do c.off; wait 1·us; c.set 10·MHz 0.25·FS; wait 1·us
  compareAdmission "CE7" inlinePreset
  let (direct,_) ← pointEvents (delay := fun _ => 3) inlinePreset
  let (viaCall,_) ← pointEvents (delay := fun _ => 3) p
  let relative (es : Array ImageReplay.Event) := es.toList.map fun e =>
    (e.cycle - (es[0]?.map (·.cycle)).getD 0,e.output)
  unless !direct.isEmpty && relative direct == relative viaCall do
    throw "CE7: inline and called preset disagree on PDM, RF capture or edge spacing"
  singleton
  constantEdit
  variablePreload
  variableSlopes

end Baseline

def check : IO Unit := IO.ofExcept do
  siblingGates
  cuts
  rf
  placement
  timers
  Baseline.check

end Tests.Lowering
