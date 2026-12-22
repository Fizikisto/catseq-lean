import Tests.MachineFixture
import Examples.ClosedLoop
import Conversion.CatSeqToRTMQ.Host.Island
import Conversion.CatSeqToRTMQ.Indexed.Lifecycle

namespace Tests.ErgonomicDslV44
open RTMQ.Spec RTMQ.IR CatSeq
private abbrev caps : RwgCaps := ⟨8,3⟩
private abbrev rig := Examples.ClosedLoop.pair (.rwg caps)
private abbrev P := CompileM rig
private def ttl (i : Fin 32) : TtlOut rig := .master 0 rfl i
private def bank (port : Fin 4) : RfBank rig 4 := {board := 1, caps, kindEq := rfl, port}
private def rf := (bank 0).lane 0
private def resident : RfChan rig := {rf with
  safety := .keepNominal (0.03·FS) (some (10·us)),
  idleTone := {freq := -1·MHz, amp := 0.1·FS}}
private def failed (p : P Unit) (needle : String) := match p.runRTProgram with
  | .error e => (List.range (e.toList.length+1)).any fun n => needle.toList.isPrefixOf (e.toList.drop n)
  | .ok _ => false
private def island (p : CompileM rig Unit) : Except String (RigidIsland rig pointDomain) := do
  let (_, .island m, _) ← p.runRTProgram | throw "expected one rigid island"
  return m
private def geometry (p : P Unit) := (island p).toOption.map fun m =>
  (m.logicalDuration.eval 0,(m.sites 0).map (fun s => s.desired.eval 0))
private def shifted : Except String Unit := do
  let prior : Pending .master :=
    {due := ⟨100⟩,channel := 0,op := .peripheral (.ttlWrite 1 1),label := "prior"}
  let blocker := {prior with due := ⟨99⟩}
  let op : BoardOp .master := .ttlWrite 0x10002 0
  let cost ← TimedOp.Budget.board .commit op
  let follow := fun sites => Pending.follow (r := rig) 0 sites 100 0 1 op
  unless cost.prepare > 0 && (← follow [prior]) == 0 &&
      (← follow [prior,blocker]) == cost.prepare+1 &&
      (← follow [blocker,prior]) == cost.prepare+1 do throw "lost merged deadline"

example : shifted.isOk := by decide +kernel

private def stages (p : P Unit) := (island p).toOption.map fun m =>
  (m.sites 1).filterMap fun row => match row.op with
    | .peripheral (.rwgStage _ spec) => some spec
    | _ => none
private def gates (p : P Unit) := (island p).toOption.map fun m =>
  (m.sites 1).filterMap fun row => match row.op with
    | .peripheral (.pdmWrite w) => some w.toNat
    | _ => none

#check_failure 3·ns
#check_failure 0.001·us
#check_failure 1.01·FS
#check_failure -0.1·FS
structure Config where
  holdUs : Int
private def duration (cfg : Config) := cfg.holdUs·us
private def waitNs (n : Int) : P Unit := do CompileM.Core.wait (← (n·ns : Except String Duration))
private def exact := (5·us - 8·us).cycles == -750 && (-576·ns) == -0.576·us &&
  (duration ⟨-3⟩).cycles == -750 && (8.533·ms).cycles == 2133250 && (1.4e-2·ms).cycles == 3500 &&
  (+1.16076·MHz).uHz == 1160760000000 && (-39.6·MHz).uHz == -39600000000000 &&
  (0.120776·FS).toAp0.toNat == 63321 && (-0.274·turn).toPof.toNat == 761266 &&
  (90·deg).toPof.toNat == 262144 && (125·MHz).toFtw?.isNone && (-125·MHz).toFtw?.isNone
private def negatives := failed (waitNs 3) "4 ns grid" && geometry (waitNs 12) == some (3,[]) && [CompileM.Core.wait (5·us - 8·us), ProgramM.lower <| (ttl 0).pulse (5·us - 8·us),
    ProgramM.lower <| (ttl 0).pulse (0·ns),ProgramM.lower <| rf.pulse (0·ns), ProgramM.lower <| rf.pulse (-4·ns), ProgramM.lower <| (ttl 0).pulse (-4·ns),
    CompileM.Core.withLead (-1·us) (pure ())].all fun p =>
  failed (CompileM.withLabel "outer" (CompileM.withLabel "inner" p)) "[outer @ cursor=0] [inner"
theorem signedUnits : exact ∧ negatives := by decide +kernel

private def crossing (smooth : Bool) : P Unit := ProgramM.lower do
  rf.set (-1·MHz) (0.1·FS)
  wait (2·us)
  if smooth then rf.smoothRamp (1·MHz) (0.1·FS) (10·us)
  else rf.rampFreq (1·MHz) (10·us)
private def ftws := ((1·MHz).toFtw?,(-1·MHz).toFtw?) == (some 17179869,some 4277787427) &&
  (1·MHz).toFtw? 2 == (2·MHz).toFtw?
private def compiledFt (smooth : Bool) : Option (List Word) := do
  let fab := Examples.ClosedLoop.fabric (.rwg caps) ⟨.rtlink,{},0,0,20,0⟩
  let artifact ← (Tests.MachineFixture.image fab (crossing smooth)).toOption
  return (artifact.imagesAt 0 1).toList.filter fun w => (decode w).any fun
    | Instr.chi a _ | Instr.clo a .. => ft0Addr ≤ a && a ≤ ft3Addr
    | _ => false
private def expectedImage (f1 f2 f3 : Word) :=
  let derivatives := [(ft1Addr,f1),(ft2Addr,f2),(ft3Addr,f3)]
  let changed := derivatives.filter (fun row => row.2 != 0)
  (writeWord ft0Addr 0xfef9db23 ++ derivatives.flatMap (fun row => writeWord row.1 0) ++
    changed.flatMap (fun (addr,w) => writeWord addr w) ++ writeWord ft0Addr 0x010624dd ++
    (derivatives.take (if f3 != 0 then 3 else if f2 != 0 then 2 else 1)).flatMap (fun row => writeWord row.1 0)).map encode
theorem linearImage : ftws ∧ compiledFt false = some (expectedImage 0x6b5fca6b 0 0) := by decide +kernel
theorem smoothImage : compiledFt true = some (expectedImage 0 0x083f0ff5 0xf27d3c49) := by decide +kernel
private def timed : P Unit := ProgramM.lower do
  stage "one" do
    at 0·ms do (ttl 0).pulse 10·us
    at 5.010·ms do (ttl 1).high
  stage "two" do
    at 1·us do (ttl 2).high
private def leading (initialWait : Duration) : P Unit := ProgramM.lower do
  wait initialWait
  stage "advance" do
    let early := {(ttl 0) with lead := 8·ns}
    lead 5·ms do early.high
    (ttl 1).high
    wait (1·us)
private def overrun : P Unit := ProgramM.lower do
  stage "overrun" do
    (ttl 0).pulse (10·us)
    at 9·us do (ttl 1).high
private def parallel : P Unit := ProgramM.lower do
  par | (ttl 0).high; wait (10·us); (ttl 0).low | wait (5·ms)
private def timeChecks := geometry timed == some (1252750,[0,2500,1252500,1252750]) &&
  geometry (leading (0·ns)) == some (1250252,[0,1250002]) &&
  geometry (leading (6·ms)) == some (1500250,[249998,1500000]) &&
  geometry parallel == some (1250000,[0,2500]) && failed overrun "stage timeline overrun"
theorem stageGeometry : timeChecks := by decide +kernel

-- Schema times normalize differences before bounding. A negative intercept
-- with nonnegative values throughout the box is now legal.
private def delayBox : Template.Schema :=
  Template.Schema.ticks 5 2

private def affineChecks :=
  let w := Template.Time.input (s:=delayBox) ⟨0,by decide⟩ rfl
  let scaled := (4 : Int) * (w - 8·ns + 8·ns)
  (w - 8·ns).lower.cycles == 3 && (w - 8·ns).upper.cycles == 5 &&
  (w - 24·ns).lower.cycles < 0 && (w - 20·ns).lower.cycles == 0 &&
  scaled.lower.cycles == 20 && scaled.upper.cycles == 28

private def placedChecks := ((do
  let s ← Template.Schema.create [⟨"w",.duration ⟨5⟩,.duration ⟨7⟩⟩]
  let w ← s.duration "w"
  let expr := w - 8·ns
  let scaled := (4 : Int) * (expr + 8·ns)
  let delay := scaled - 8·ns
  let bad : Source.UserBlock rig {schema:=s} := .wait (w - 24·ns)
  let edge : Source.UserBlock rig {schema:=s} := .emit (.edge (ttl 0) true)
  let pulse := Source.Block.seq edge (.seq (.wait (w - 20·ns)) (.emit (.edge (ttl 0) false)))
  let good := Source.Block.seq (.lead (.fixed 8·ns) edge)
    (.seq (.wait delay) (.emit (.edge (ttl 1) true)))
  let result ← good.compile
  return expr.lower.cycles == 3 && expr.upper.cycles == 5 &&
    !bad.compile.isOk && !pulse.compile.isOk &&
    scaled.lower.cycles == 20 && scaled.upper.cycles == 28 &&
    result.shift.lower.cycles == 2) : Except String Bool).toOption == some true

private def barrierOrigin (edge : P Unit) : P Unit := do
  CompileM.Core.wait 1·ms
  CompileM.withLabel "outer" do
    CompileM.Core.wait 1·us
    CompileM.withLabel "inner" do edge
    CompileM.Core.atTime 4·ns do (CompileM.setTtl (ttl 0) true)

private def boundaries :=
  let edges : List (P Unit) := [
    CompileM.resyncBarrier .steady, CompileM.waitForCut (.message ⟨0,0⟩),
    CompileM.waitForCut (.trigger { board := 0, source := .gpio 8 }), CompileM.masterCall 0,
    CompileM.constBranch (pure ()) (pure ()), CompileM.repeatUntil 1 (pure ())]
  edges.all fun edge =>
    ((barrierOrigin edge).runRTProgram (master := some 0)).toOption.any fun (_, k, _) => match k with
      | .seq _ (.island m) => (m.sites 0).map (·.desired.eval 0) == [1]
      | _ => false

theorem affineBoundaries : affineChecks ∧ boundaries := by decide +kernel

private def variant := {rf with ampRampCapable := false}
private def init (c : RfChan rig) : P Unit := ProgramM.lower <| c.set (1·MHz) (0.1·FS) *> wait (2·us)
-- Only the indexed lifecycle interpreter may consult the active tone to
-- decide whether a reset consumes time. Source programs need a fixed ramp.
example : failed (ProgramM.lower resident.shutdown) "state-dependent reset" := by decide +kernel

private def unknownReset : P Unit := do
  let x ← Tests.MachineFixture.subroutine 1 0 (SubM.ret []) [WireEndpoint.generator rf.board rf.sbg]
  init resident
  CompileM.runIsoSubroutine x
  CompileM.Core.wait 2·us
  Compound.run (.reset resident)
private def safetyChecks := (init variant *> ProgramM.lower (variant.rampFreq (-2·MHz) (10·us))).runRTProgram.isOk &&
  [variant.rampAmp (0.2·FS) (10·us),variant.smoothRamp (2·MHz) (0.2·FS) (10·us),
   variant.startLinearRamp (2·MHz) (0.2·FS) (10·us),
   variant.piecewise [⟨10·us,.const (1·MHz),.cubic (0.1·FS) 1 (-1) 0 (0.1·FS),.zero⟩]].all
     (fun p => failed (init variant *> ProgramM.lower p) "amplitude ramps") &&
  [resident.off,resident.pulse (1·us),resident.set (0·MHz) (0·FS),resident.stage (0·MHz) (0.029·FS),
   resident.update {phaseReset? := true},resident.rampAmp (0.029·FS) (10·us)].all
     (fun p => failed (init resident *> ProgramM.lower p) "protected")
private def restore := init resident *> shutdownAll [resident,resident]
private def protectedChecks := (stages restore).any (fun rows => rows.length == 3 && rows.all (!·.fte.getLsbD 4)) &&
  gates restore == some [] && gates unknownReset == some [] &&
  (stages unknownReset).any (fun rows => rows.length == 2 && rows.getLast?.any (fun s => s.ft0 == 0xfef9db23 && !s.fte.getLsbD 4)) && (stages (Compound.run (.reset resident) *> Compound.run (.reset resident))).any (·.length == 1) &&
  gates (Compound.run (.reset resident) *> CompileM.Core.wait (2·us) *> shutdownAll [(bank 1).lane 1,resident]) == some [0x1110] &&
  gates (shutdownAll [(bank 1).lane 0,resident]) == some [0x1110] &&
  RigSafetyMasks.forBoard (r := rig) 1 (Bundle.leaves (resident, bank 1)) == ⟨0x7770,0x1110,0xe0000⟩
theorem referenceContracts : safetyChecks ∧ protectedChecks := by decide +kernel

structure Group where
  light : RfChan rig
  trigger : TtlOut rig
instance : Bundle rig Group := Bundle.via (fun (g : Group) => (g.light,g.trigger))
private def a : Group := ⟨rf,ttl 0⟩
private def b : Group := ⟨rf,ttl 1⟩
private def flow : P Unit := ProgramM.lower do
  a.light.set (-1·MHz) 0.1·FS
  wait (2·us)
  b.light.update {amp? := 0.12·FS}
private def bundleChecks := (stages flow).any (fun rows => rows.length == 2 && rows[1]?.any (·.fte == 0)) &&
  (ProgramM.lower (CatSeq.parAll [a.trigger.high,b.trigger.high] : ProgramM rig Unit)).runRTProgram.isOk &&
  failed (ProgramM.lower <| CatSeq.parAll [a.light.on,b.light.on]) "parallel writes" &&
  (stages (resetAll [a,b])).any (·.length == 1) && gates (shutdownAll [a,b]) == some [0x1111] &&
  geometry (Bundle.resetExcept a b) == some (0,[0]) &&
  Bundle.verifyDisjoint a && !(Bundle.verifyDisjoint (a,b)) &&
  !(dedupAtoms [.rfChan rf, .rfChan resident]).isOk
structure GroupPatch where
  level : Option Bool := none
instance : PatchableBundle rig Group where
  Patch := GroupPatch
  applyPatch g patch := patch.level.elim (pure ()) (fun v => MonadDevice.emitStatic (.ttl g.trigger v))
def Group.set (g : Group) : GroupPatch → ProgramM rig Unit := Bundle.set g
private abbrev analog := Examples.ClosedLoop.pair .rsp
private def dac (i : Fin 6) : DacOut analog := ⟨1,rfl,i,42⟩
private def analogCodes (stop : Bool) : Option (List (Nat × Nat)) := do
  let b := (dac 0,(dac 1,dac 0))
  let act : CompileM analog Unit := if stop then Bundle.shutdown b else Bundle.reset b
  let (_, .island m, _) ← act.runRTProgram.toOption | none
  return (m.sites 1).filterMap fun (x : Site .rsp) => match x.op with
    | .peripheral (.dacInp ch code) => some (ch.val,code.toNat)
    | _ => none
theorem analogAndPatch :
    analogCodes false = some [(0,42),(1,42)] ∧ analogCodes true = some [(0,0),(1,0)] ∧
    geometry (ProgramM.lower <| a.set {} *> a.set {level := some true}) = some (0,[0]) := by decide +kernel
private def bankOverlap := ((bank 0).lane 2,bank 0)
private def aliasChecks := (stages (Bundle.reset bankOverlap)).any (·.length == 4) &&
  !(dedupAtoms (Bundle.leaves (bank 0, resident))).isOk &&
  (stages (Compound.run (.reset resident) *> ProgramM.lower (resident.update {amp? := some (.permille 100)}))).any (·.length == 1)

example : (dedupAtoms (Bundle.leaves (a, b))).toOption ==
    some [.rfChan rf, .ttlOut (ttl 0), .ttlOut (ttl 1)] := by decide +kernel

private def marked := {rf with markPin := some 1}

example : !(dedupAtoms (Bundle.leaves (marked, TtlOut.rwg (r := rig) 1 caps rfl 1))).isOk := by
  decide +kernel

#check_failure ({
  board := 1
  caps
  kindEq := rfl
  port := 0
  idleGrid := Array.replicate 5 resident.idleTone } : RfBank rig 4)

theorem defaultsAndAliases : aliasChecks := by decide +kernel
theorem bundleAlgebra : bundleChecks := by decide +kernel
example : PairwiseDisjoint [(ttl 0).endpoint,(ttl 1).endpoint] :=
  pairwiseDisjoint_of_sortedKeys (by decide)

example : PairwiseDisjoint ((List.range 200).map fun i => WireEndpoint.output (rig := rig) 0 i) :=
  pairwiseDisjoint_of_sortedKeys (by decide)
example : PairwiseDisjoint ((List.range 400).map fun i => WireEndpoint.output (rig := rig) 0 i) :=
  pairwiseDisjoint_of_sortedKeys (by decide +kernel)

def check : IO Unit := do
  unless exact && negatives && ftws && timeChecks && affineChecks && placedChecks && boundaries && safetyChecks && protectedChecks && bundleChecks do
    throw (IO.userError "V4.4 frontend regression")
end Tests.ErgonomicDslV44
