import Tests.MachineFixture
import Conversion.CatSeqToRTMQ.Indexed.Pulses
import Pipeline.RTMQ.Artifact
import Pipeline.RTMQ.Observation

namespace Tests.UnifiedCallContractV50
open RTMQ.Spec RTMQ.IR RTMQ.Lowering CatSeq IslandChecker

private abbrev dom : ParamDomain := ⟨0,0⟩
private abbrev rf := BoardKind.rwg .basic
private abbrev solo : Rig := ⟨#[⟨rf,0,fun _ => 0⟩]⟩
private def commit : RwgOp := .rwgCommit 1 0 0 0
private def straight (k : BoardKind) (n : Fin 9) (body : List (RTStmt k)) (locals := 1) : RTFunc k :=
  ⟨locals,0,#[⟨n,body,.ret []⟩]⟩
private def opFn (op : RwgOp) (locals := 1) :=
  straight rf 0 [.peripheral op (.localSlot 0)] locals

private def boundaryPlan (due : Nat) (outer : RwgOp := commit) := Id.run do
  let m : RigidIsland solo dom := {logicalDuration := .fixed (due+24), sites := fun ⟨0,_⟩ =>
    [⟨.fixed 0,0,.peripheral outer⟩,
     ⟨.fixed due,0,.callIso 0 [] (fun t obs => projectOp rf (t+10) obs commit)⟩]}
  return IslandScheduler.prepare .loopFixed3Word m 0 #[opFn commit] 0 0

private def boundaryRun (due : Nat) : Option (List Nat × Nat) := do
  let p ← boundaryPlan due
  let ⟨_,out⟩ ← check p 0 {ext := {board := {}}, rsm := 4}
  return (out.exit.ext.board.trace.map ObsEvent.cycle,out.exit.ext.board.portReady[0])

theorem boundary13And14 :
    (boundaryPlan 3).isNone ∧ (boundaryPlan 3 (.rwgCommit 0 1 0 0)).isNone ∧
    (boundaryPlan 3 (.rwgCommit 2 0 0 0)).isSome ∧
    (boundaryPlan 3 (.rwgCommit 0 0 1 1)).isSome ∧
    boundaryRun 4 = some ([14,0],28) := by decide +kernel

private def windowAudit (n : Nat) := do
  let f ← (← compileRTFunc #[opFn commit n] 0 0 0).functions[0]?
  let b ← f.isoBody?
  return (b.cycles,← f.roundtripCycles?,b.summary.strobe[0].firstNeed,
    b.summary.tone[0].lastRelease,b.summary.strobe[0].exitCooldown (← f.roundtripCycles?))

theorem allocatedLeafAndWindow :
    windowAudit 1 = some (4,24,some 10,some 24,0) ∧
    windowAudit 9 = some (4,29,some 15,some 29,0) := by decide +kernel

private def trackedMask (reg : Reg) (invalidate : Bool) := do
  let words : List Instr := [Instr.glo reg 0x11,.nop .next] ++
    (if invalidate then [Instr.alu .bor reg (.reg 0) (.imm 0),.nop .next] else []) ++
    [Instr.amk sbgAddr (.reg reg) (.reg reg) .next]
  let body ← auditCallWords rf false words
  return (body.strobe[0].firstNeed,body.strobe[1].firstNeed)

theorem scratchBoundary :
    trackedMask 18 false = some (some 12,some 12) ∧
    trackedMask 19 false = some (some 12,some 12) ∧
    trackedMask 19 true = none ∧ trackedMask 20 false = none := by decide +kernel

theorem relocatedCost :
    let sym : SymTab := ⟨#[0,1,2,3,4],5⟩
    let edge := (RelocTerm.call 2 1).relocate 2
    resolveTerm sym 2 edge = some [.clo ptrAddr 4 .pause] ∧
    resolveTerm sym 1 edge = none ∧ termCycles edge true = 10 ∧ edge.wordCount = 1 ∧
    (literalArgWords [0,0xffffffff,42]).length = 6 := by decide +kernel

private def toneEntry (due : Nat) (outer : RwgOp) := Id.run do
  let f := straight rf 0 [.writeRwgToneData {
    sbg := 0, pof := some (.literal 0), writeFte := false, writeApe := false}]
  let m : RigidIsland solo dom := {logicalDuration := .fixed 60, sites := fun ⟨0,_⟩ =>
    [⟨.fixed 0,0,.peripheral outer⟩,⟨.fixed due,0,.callIso 0 []⟩]}
  return IslandScheduler.prepare .loopFixed3Word m 0 #[f] 0 0

theorem firstToneWrite :
    (toneEntry 2 commit).isNone ∧ (toneEntry 3 commit).isSome ∧
    (toneEntry 2 (.rwgCommit 0 1 0 0)).isSome := by decide +kernel

/-- The 100-cycle timer is followed by GLO and a writeback tick for
    the shared strobe operand. Check each affected port separately. -/
private def splitAfterTimer : Option (List (Option Nat) × List (Option Nat)) := do
  let f := straight rf 0 [.waitTimer 100,.peripheral (.rwgCommit 5 8 1 1) (.localSlot 0)]
  let code ← (← compileRTFunc #[f] 0 0 0).functions[0]?
  let c := (← code.isoBody?).summary
  return ((List.finRange 4).map (fun (p : Fin 4) => c.strobe[p].firstNeed),
    (List.finRange 4).map (fun (p : Fin 4) => c.tone[p].lastRelease))

theorem timedMask :
    splitAfterTimer = some ([some 112,none,some 112,some 112],[some 126,none,some 126,none]) := by
  decide +kernel

private def loopPlan (period : Nat) (gap : Option Nat) := Id.run do
  let m : RigidIsland solo dom := {logicalDuration := .fixed period, sites := fun ⟨0,_⟩ =>
    [⟨.fixed 0,0,.callIso 0 [] (fun t obs => projectOp rf (t+10) obs commit)⟩,
     ⟨.fixed 32,0,.peripheral commit⟩]}
  return IslandScheduler.prepare .loopFixed3Word m 0 #[opFn commit] 0 0 gap

theorem iterationBoundary :
    (loopPlan 35 none).isSome ∧ (loopPlan 35 (some 0)).isNone ∧
    (loopPlan 36 (some 0)).isSome ∧ (loopPlan 35 (some 1)).isSome := by decide +kernel

private def pdmRun (offset : Option Nat) : Option Word := do
  let op := RwgOp.pdmWrite 0xffff1110
  let m : RigidIsland solo dom := {logicalDuration := .fixed 22, sites := fun ⟨0,_⟩ =>
    [⟨.fixed 0,0,.callIso 0 [] (fun t s => offset.elim s fun n => projectOp rf (t+n) s op)⟩]}
  let p ← IslandScheduler.prepare .loopFixed3Word m 0 #[opFn op] 0 0
  let ⟨_,out⟩ ← check p 0 {ext := {board := {}}, rsm := 4}
  return out.exit.ext.board.pdm

private def channel : RfChan solo := RfChan.onPort {board := 0} .basic 0
private def switchCall (values : List Word) : CompileM solo Unit := do
  let f ← Tests.MachineFixture.subroutine 0 0 (do
    for v in values do SubM.emitOp (.pdmWrite v)
    SubM.ret [])
  CompileM.runIsoSubroutine f

private def pulse (v : Word) : CompileM solo Unit := do
  switchCall [v]
  CompileM.Core.wait (512·ns)
  Pulses.Rwg.sbgTonePulse channel (.mhz 1) (.permille 10) .zero (512·ns)

private def resident (vs : List Word) : CompileM solo Unit := do
  CompileM.protectPort 0 0 (.keepNominal .zero none)
  switchCall vs

private def sibling : Option Word := do
  let seq_ : CompileM solo Unit := do
    switchCall [0x1150]
    CompileM.Core.wait (32·ns)
    CompileM.setPdm 0 rfl 2 ⟨0⟩ true
  let (_, .island m,env) ← seq_.runRTProgram.toOption | none
  let p ← IslandScheduler.prepare .loopFixed3Word m 0 (env 0).functions 0 0
  let ⟨_,out⟩ ← check p 0 {ext := {board := {}}, rsm := 4}
  return out.exit.ext.board.pdm

theorem pdmObservation :
    pdmRun none = none ∧ pdmRun (some 10) = none ∧
    pdmRun (some 11) = some 0x1110 ∧ sibling = some 0x1050 := by decide +kernel

theorem hotAndPersistentPorts :
    (pulse 0x1110).runRTProgram.isOk ∧ !(pulse 0x1111).runRTProgram.isOk ∧
    (resident [0x1110]).runRTProgram.isOk ∧ !(resident [0x1111,0x1110]).runRTProgram.isOk := by decide +kernel

private abbrev rig : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨rf,0,fun _ => 0⟩,⟨.rsp,0,fun _ => 0⟩]⟩
private def ft : Word := 0xa1234567
private def amp : Word := 0x54321

/-- Each function has a different body. The observable edge is 17 cycles
    after CALL on every board, unless the DAC delay is deliberately changed. -/
private def family (late : Nat) : CompileM rig Unit := do
  let master ← CompileM.defSubroutine 0 (straight .master 0
    [.waitCycles 7,.peripheral (.ttlWrite 1 1) (.localSlot 0)])
  let rwg ← CompileM.defSubroutine 1 (straight rf 2 [
    .writeRwgToneData {
      sbg := 0, ft := #v[some (.value (.arg 0)),none,none,none],
      ap := #v[some (.value (.arg 1)),none,none,none]},
    .peripheral commit (.localSlot 0)])
  let rsp ← CompileM.defSubroutine 2 (straight .rsp 1
    -- SFS now fills the second shift interlock. Keep the physical DAC edge at +17.
    [.waitCycles (3+late),.writeRspDacReg 1 (.value (.arg 0))])
  let tone := constTone ft (amp.extractLsb' 0 20) 0
  CompileM.parallelActions [
    CompileM.runIsoSubroutine master [] (fun t s => projectOp .master (t+17) s (.ttlWrite 1 1)),
    CompileM.runIsoSubroutine rwg [ft,amp] (fun t s =>
      projectOp rf (t+17) (projectOp rf t s (.rwgStage 0 tone)) commit),
    CompileM.runIsoSubroutine rsp [amp] (fun t s => projectOp .rsp (t+17+late) s (.dacInp 1 0x54321))]

private def inputs (env : RTProgramCompiler.RigEnv rig) (lag : Nat) : RigInput rig
  | ⟨0,_⟩ => ⟨(env 0).functions,{ext := {board := {}}, wallClock := 100,fetchAt := 100,rsm := 4},0⟩
  | ⟨1,_⟩ => ⟨(env 1).functions,{ext := {board := {}}, wallClock := 100,fetchAt := 100,rsm := 4},0⟩
  | ⟨2,_⟩ => ⟨(env 2).functions,{ext := {board := {}}, wallClock := 100+lag,fetchAt := 100+lag,rsm := 4},0⟩

private def familyRun (lag late : Nat) : Option (Nat × List (Nat × List Nat) × Word × Word) := do
  let (_, .island m,env) ← (family late).runRTProgram.toOption | none
  let scan ← checkPoint .loopFixed3Word m (inputs env lag)
  let times ← (List.finRange 3).mapM fun i => do
    let [call] := (scan.runAt i rfl).2.calls | none
    return (call.pre.wallClock,call.edges)
  let rows ← (scan.runAt 1 rfl).2.exit.ext.board.captured[0]
  return (m.lead,times,rows[2],(scan.runAt 2 rfl).2.exit.ext.board.dac[1])

private def dacWitness (lag late : Nat) : Option (Nat × List Nat) := do
  let (_, .island m,env) ← (family late).runRTProgram.toOption | none
  let input := inputs env lag 2
  let plan ← IslandScheduler.prepare .loopFixed3Word m 2 input.functions 0 0
  let ⟨_,out⟩ ← check plan 0 input.entry
  let [call] := out.calls | none
  return (call.pre.wallClock,call.edges)

private def fab : BroadcastPlan rig := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,0xffff,7,16⟩

private def shot (late : Nat) : Option (Word × Word) := do
  let seq_ : CompileM rig Unit := do
    family late
    CompileM.Core.wait (64·ns)
    let f ← CompileM.defSubroutine 1 (opFn (.pdmWrite 0x1110))
    CompileM.runIsoSubroutine f
  let artifact ← (Tests.MachineFixture.image fab seq_).toOption
  let entries : BoardStates rig := fun i => ((inputs artifact.env 0) i).entry
  let source : RTProgramInputs rig Nat := {
    islandStart := fun t _ => t, finishIsland := Nat.add
    trigger := fun _ _ => none, call := fun _ _ _ => none, barrier := fun _ _ s => some s}
  let q : ShotRequest artifact 0 Nat := {
    io := source, entries
    initial := ⟨102,0,fun i => observeIsland _ (entries i).ext.board,0⟩
    inputs := {trigger := fun _ _ _ => none, call := fun _ _ _ => none}}
  let c ← q.certify
  let cert := c.shot
  -- 100 entry + 2 startup + 4 lead + 17 to the first callee effects.
  let tone := constTone ft (amp.extractLsb' 0 20) 0
  let expected : Vector (List ShotHistory.Item) 3 := #v[
    [.effect ⟨123,.ttl 1⟩,.broadcast],
    [.effect ⟨123,.strobe 1⟩,.effect ⟨123,.capture 0 #[tone.rows]⟩,
      .effect ⟨164,.pdm 0x1110⟩,.broadcast],
    [.effect ⟨123,.dac 1 amp⟩,.broadcast]]
  for i in List.finRange 3 do
    let xs ← ShotHistory.record (r := rig) i (Observation.fullPath c)
    guard (decide (xs.val = expected[i]))
  return ((cert.exits 1).ext.board.pdm,(← (cert.refExit.observation 1).rf).pdm)

def check : IO Unit := do
  unless familyRun 0 0 = some (4,[(104,[121]),(104,[121]),(104,[121])],ft,amp) do
    throw (IO.userError "absoluteIssueAndEdges: expected lead 4, CALL at 104 and edges at 121 on all boards")
  unless dacWitness 1 0 = some (105,[122]) ∧ (familyRun 1 0).isNone do
    throw (IO.userError "rejectsPhysicalDrift: expected rejection of a one-cycle DAC entry lag")
  unless dacWitness 0 1 = some (104,[122]) ∧ (familyRun 0 1).isNone do
    throw (IO.userError "rejectsPhysicalDrift: expected rejection of a one-cycle DAC edge delay")
  unless shot 0 = some (0x1110,0x1110) ∧ (shot 1).isNone do
    throw (IO.userError "shotRefinement: expected matching PDM and rejection of the late shot")

end Tests.UnifiedCallContractV50
