import CatSeq.DSL.RTDef
import Pipeline.RTMQ.Artifact
import RTMQ.Checker.IslandChecker
import RTMQ.Replay.ImageReplay

namespace Tests.SchedulerCheckpointB
open CatSeq RTMQ.Spec RTMQ.IR RTMQ.Lowering

private abbrev rig : Rig := ⟨#[⟨.rwg .full,0,fun _ => 0⟩]⟩
private abbrev k := BoardKind.rwg .full
private def site (tick ch : Nat) (op : RwgOp) : Site k := ⟨.fixed tick,ch,.peripheral op⟩
private def tone := constTone 0x12345678 0x1000 0
private def changed := cubicRamp 0x12345679 0x1000001 0x1000002 0x1000003 2 3 4 5 1
private def stageWords (after : ToneSpec) :=
  (RwgOp.lower .full (.rwgStage 1 after) 19 (tone.rows.map some)).map PeripheralPlan.cycles

#guard stageWords {tone with ap0 := 17} == some 2
#guard stageWords {tone with pof := 97} == some 2

-- Exercise zero literals on every physical row, including a selected lane.
#guard (List.finRange 11).all fun row =>
  let addr := pofAddr + BitVec.ofNat 8 row.val
  let select := Instr.sfs fteAddr (.direct 1)
  let lo := Instr.clo addr 0 .next
  let narrow := addr == pofAddr || addr == ap0Addr
  let words := (ToneRow.mk 1 row 0 true).words
  words == (if narrow then [select, lo] else [select, .chi addr 0, lo]) &&
    (Artifact.checkRwgToneWords #[encode select, encode lo]).isOk == narrow &&
    !(Artifact.checkRwgToneWords #[encode (.chi addr 0), encode (.nop .next), encode lo]).isOk

private def checkNegativeReturn : Except String Unit := do
  let ramp := linearRamp (-0x1234567) (-0x12345) 17 0 0
  let hold := {(constTone 0 17 0) with fte := 0x31000000}
  let commit := RwgOp.rwgCommit 1 0 0 0
  let sites := [site 64 0 (.rwgStage 0 ramp), site 64 0 commit,
    site 128 0 (.rwgStage 0 hold), site 128 0 commit]
  let src : RigidIsland rig ⟨0,0⟩ := {logicalDuration := .fixed 142, sites := fun ⟨0,_⟩ => sites}
  let plan ← (IslandScheduler.prepareDetailed .loopFixed3Word src 0 #[] 0 0).mapError (·.render)
  let some ⟨image, _⟩ := IslandChecker.check plan 0 {rsm := 4, ext.board.markOwned := 0}
    | throw "negative ramp failed island verification"
  Artifact.checkRwgToneWords image
  let code := image.toList.map decode
  for (addr, negative) in [(ft0Addr, ramp.ft0), (ft1Addr, ramp.ft1)] do
    let writes := code.zip (code.drop 1) |>.filterMap fun
      | (some (.chi a hi), some (.clo b lo .next)) =>
        if a == addr && b == addr then some (hi ++ lo) else none
      | _ => none
    unless writes == [negative, 0] do throw s!"missing negative-to-zero pair at CSR {addr.toNat}"
    let broken := image.filter (· != encode (.chi addr 0))
    if (Artifact.checkRwgToneWords broken).isOk then throw "accepted a missing CHI 0"

/-- Follow the public API all the way to the fetched instruction stream.
    Bound each write check by successive port captures so initialization
    writes cannot accidentally satisfy a stop assertion. -/
private def checkRampStop (name : String) (frequencyOrder amplitudeOrder : Nat)
    (ramp : RfChan rig → CompileM rig Unit) (preloadedStatic := false)
    (cachedZero := false) : Except String Unit := do
  let ch := RfChan.onPort (rig := rig) {board := 0} .full 0
  let program : CompileM rig Unit := do
    ProgramM.lower <| ch.on
    CompileM.Core.wait 1·us
    ProgramM.lower <| ch.set 1·MHz 0.25·FS
    CompileM.Core.wait 1·us
    ramp ch
    CompileM.Core.wait 1·us
    ProgramM.lower <| ch.update {phase := 0.25·turn}
    CompileM.Core.wait 1·us
  let (_, .island m, env) ← program.runRTProgram | throw "expected one ramp island"
  let plan ← (IslandScheduler.prepareDetailed .loopFixed3Word m 0 (env 0).functions 0 0).mapError (·.render)
  let mut machine : ImageReplay.Machine k := {rsm := 4, ext.board.markOwned := 0}
  let some ⟨image,_⟩ := IslandChecker.check plan 0 machine | throw s!"{name}: failed island check"
  Artifact.checkRwgToneWords image
  let trace ← ImageReplay.replay k image machine (image.size+1)
  let [_,(start,active),(stop,hold),(last,steady)] := trace.events.toList.filterMap (fun e =>
    match e.output with
    | .capture 0 lanes => some (e.cycle,lanes[0]!)
    | _ => none) | throw s!"{name}: unexpected captures"
  let mut afterStart := []
  let mut afterStop := []
  for _ in [:image.size] do
    if machine.holdAt.isSome then break
    let some op := image[machine.pc]?.bind decode | throw "invalid fetch"
    if start < machine.wallClock && machine.wallClock < stop then afterStart := op :: afterStart
    if stop < machine.wallClock && machine.wallClock < last then afterStop := op :: afterStop
    let some next := stepInstr machine op | throw "failed step"
    machine := next
  let instructions := afterStart.reverse
  let axes : List (Nat × Nat × CsrAddr × Nat) := [(1,2,ft0Addr,frequencyOrder),(6,7,ap0Addr,amplitudeOrder)]
  for (control,base,csr,order) in axes do
    let expected := if preloadedStatic || order == 0 then 0 else 2^(order-1)
    unless (active[control]!).extractLsb' 25 3 == BitVec.ofNat 3 expected &&
        (hold[control]!).extractLsb' 25 3 == 0 do throw s!"{name}: wrong ramp/stop order"
    if order > 0 && (active[base+order]! == 0) != cachedZero then
      throw s!"{name}: unexpected leading derivative before stop"
    if order > 0 && !(hold[control]!).getLsbD 24 then throw s!"{name}: missing order reload"
    for j in [1:4] do
      let addr := csr + BitVec.ofNat 8 j
      let pair := (instructions.zip (instructions.drop 1)).count (.chi addr 0,.clo addr 0 .next)
      unless (hold[control]!).getLsbD (28+j) == (j ≤ order) && hold[base+j]! == 0 &&
          pair == (if j ≤ order then 1 else 0) do throw s!"{name}: incorrect stop for CSR {addr.toNat}"
      unless steady[base+j]! == 0 && !afterStop.contains (.clo addr 0 .next) do throw s!"{name}: redundant static derivative write"

-- Disabling a generator does not clear its staged coefficients in hardware.
#guard (tone.dirtyRows 0 .full (changed.rows.map some)).any (fun w => w.row == 4 && w.value == 0)
#guard StagingBank.known (StagingBank.forget (StagingBank.record {} 0 .full tone) 0 [ft0Addr]) 0 ==
  (tone.rows.map some).set 2 none

private def run (sites : List (Site k)) (last : Nat)
    (captures : List (Nat × Array ToneSpec) := []) : Except String (List (Nat × Nat) × List Nat) := do
  let src : RigidIsland rig ⟨0,0⟩ := {logicalDuration := .fixed (last+14),sites := fun ⟨0,_⟩ => sites}
  let p ← (IslandScheduler.prepareDetailed .loopFixed3Word src 0 #[] 0 0).mapError (·.render)
  let mut state : ImageReplay.Machine k := {rsm := 4,ext := {board := {markOwned := 0}}}
  let some ⟨im,result⟩ := IslandChecker.check p 0 state
    | throw "fetch or source projection mismatch"
  let trace ← ImageReplay.replay k im state (im.size+1)
  let actual := trace.events.filterMap fun e => match e.output with
    | .capture p lanes => some (e.cycle,p.val,lanes)
    | _ => none
  let expected := captures.toArray.map fun (t,specs) => (t,0,
    (Array.range RwgCaps.full.tonesPerPort).map (fun n => (specs[n]?.map ToneSpec.rows).getD (.replicate 11 0)))
  unless actual == expected do throw "captured rows differ from source coefficient words"
  let mut writes := []
  for _ in [:im.size] do
    if state.holdAt.isSome then break
    let some op := im[state.pc]?.bind decode | throw "invalid instruction"
    if let .clo a .. := op then
      if pofAddr ≤ a && a ≤ ap3Addr then writes := state.wallClock :: writes
    let some next := stepInstr state op | throw "invalid machine transition"
    state := next
  return (result.exit.ext.board.trace.reverse.map (fun e => (e.cycle,e.addr.toNat)), writes.reverse)

private abbrev rack : Rig := ⟨Array.replicate 6 ⟨.rwg .full,0,fun _ => 0⟩⟩

private abbrev board3 : BoardId rack := ⟨3,by decide⟩
private abbrev board5 : BoardId rack := ⟨5,by decide⟩

private def gated (b : BoardId rack) (p : Fin 4) : RfChan rack :=
  RfChan.onPort {board := b,pdmDelay := 0.5·us} .full p
    (kindEq := by simp [rack, Array.getElem_replicate])

rtdef fiveOutputs (trap a b total : RfChan r) (sw : TtlOut r) := do
  par
  | at 644·ns do
      trap.off
      wait 248·ns
      trap.on
  | at 644·ns do sw.pulse 248·ns
  | at 708·ns do a.pulse 12·ns
  | at 696·ns do b.pulse 12·ns
  | at 632·ns do total.pulse 92·ns

private def pulseGrid : CompileM rack Unit := ProgramM.lower do
  let trap := gated board5 3
  call (fiveOutputs trap (gated board3 0) (gated board3 1) (gated board3 2)
    (TtlOut.rwg board5 .full rfl 3)) ()

private def strobes (b : BoardId rack) (h : rack.boards[b].kind = .rwg .full) :
    Except String (List (Nat × ImageReplay.Output)) := do
  let (_, .island m,env) ← pulseGrid.runRTProgram | throw "expected one island"
  let plan ← (IslandScheduler.prepareDetailed .loopFixed3Word m b (env b).functions 0 0).mapError (·.render)
  let s : ImageReplay.Machine (.rwg .full) := {rsm := 4,ext := {board := {markOwned := 0}}}
  let entry : ImageReplay.Machine rack.boards[b].kind := h.symm ▸ s
  let some ⟨im,cert⟩ := IslandChecker.check plan 0 entry | throw "projected call failed machine check"
  let [call] := cert.calls | throw "expected single linked call"
  let trace ← ImageReplay.replay _ im entry (im.size+50)
  let start := call.pre.wallClock+10
  return trace.events.toList.filterMap fun e =>
    if start ≤ e.cycle && e.cycle < call.post.wallClock then some (e.cycle-start,e.output) else none

private abbrev controller : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
private def collision : RigidIsland controller ⟨0,0⟩ := {
  logicalDuration := .fixed 64
  sites := fun ⟨0,_⟩ => [⟨.fixed 32,1,.peripheral (.ttlWrite 2 2)⟩,
                           ⟨.fixed 32,1,.peripheral (.ttlWrite 2 0)⟩] }

/-- Replay the allocator's real words with nonzero unknown rows, an old
CHI and two SBGs sharing a port. A dynamic FT0 write must invalidate only
that row and force it back on the next literal stage. -/
private def checkSparseBank : Except String Unit := do
  let fn : RTFunc k := ⟨0,0,#[⟨0,[],.ret []⟩]⟩
  let initial : ImageReplay.Machine k := {
    chiStaged := some (pofAddr,0xfff)
    ext.board := {markOwned := 0, tones := .replicate 11 (.replicate 128 42)}}
  let some a := allocStmt fn {} (.peripheral (.rwgStage 0 tone)) | throw "first stage rejected"
  let some b := allocStmt fn a (.peripheral (.rwgStage 1 changed)) | throw "second stage rejected"
  let some c := allocStmt fn b (.writeRwgToneData {
    sbg := 0, writeFte := false, writeApe := false, ft := #v[some (.literal 13),none,none,none]})
    | throw "dynamic FT0 rejected"
  unless c.staging.known 0 == (tone.rows.map some).set 2 none &&
      c.staging.known 1 == changed.rows.map some do throw "incorrect dynamic invalidation"
  let some mid := runImage (c.words.map encode) c.words.size initial | throw "dynamic fetch failed"
  unless mid.ext.board.tones[2][0] == 13 && mid.ext.board.tones[2][1] == changed.ft0 do
    throw "dynamic write did not isolate FT0 on lane 0"
  let some d := allocStmt fn c (.peripheral (.rwgStage 0 tone)) | throw "restore rejected"
  let restore := (d.words.extract c.words.size d.words.size).toList
  unless restore == .sfs fteAddr (.direct 0) :: writeWord ft0Addr tone.ft0 do
    throw "literal restore rewrote a clean row or skipped the invalidated row"
  let code := (d.words.push (.clo sbgAddr 1 .next)).map encode
  let some final := runImage code code.size initial | throw "sparse port commit failed"
  let captured := final.ext.board.captured
  unless captured[0] == some tone.rows && captured[1] == some changed.rows &&
      captured[2] == some (.replicate 11 42) do throw "first port sampled incorrect lanes"

  -- The local scheduler can separate the selector from a wide batch.
  -- Reusing the old lane here would silently write to SBG 0.
  let rows : List ToneRow := [⟨1,2,0x456789ab,false⟩, ⟨1,3,0,false⟩]
  unless (allocStmt fn d (.stageRows rows)).isNone do throw "accepted a stale selector"
  let some selected := allocStmt fn d (.selectTone 1) | throw "split selector rejected"
  let some batch := allocStmt fn selected (.stageRows rows) | throw "shared selector rejected"
  let suffix := batch.words.extract d.words.size batch.words.size
  unless suffix.toList == .sfs fteAddr (.direct 1) :: rows.flatMap ToneRow.words do
    throw "incorrect selector or wide pair in scheduled batch"
  let some staged := runImage (batch.words.map encode) batch.words.size initial
    | throw "scheduled batch fetch failed"
  unless staged.ext.board.tones[2][1] == 0x456789ab && staged.ext.board.tones[3][1] == 0 &&
      staged.ext.board.tones[2][0] == tone.ft0 && (batch.staging.known 1)[3] == some 0 do
    throw "shared selector or recorded rows disagree with physical staging"

  let some plan := RwgOp.lower .f1S (.rwgStage 0 tone) 19 | throw "linear stage rejected"
  let linear : NodeState (RwgExt .f1S) := {ext.board.tones := initial.ext.board.tones}
  let some out := runImage (plan.words.map encode).toArray plan.words.length linear
    | throw "linear fetch failed"
  let expected := captureTarget .f1S (.replicate 11 42) tone.rows
  unless (Vector.ofFn fun i : Fin 11 => out.ext.board.tones[i][0]) == expected do
    throw "linear stage changed an unsupported derivative"

def check : IO Unit := do
  IO.ofExcept checkSparseBank
  IO.println "Sparse RWG staging verified: unknown bank, dynamic FT0, shared port, F1-S row bounds"
  IO.ofExcept <| checkRampStop "FT" 1 0 fun ch => ProgramM.lower <| ch.rampFreqTo (-2·MHz) 1·us
  IO.ofExcept <| checkRampStop "AP" 0 1 fun ch => ProgramM.lower <| ch.rampAmpTo (0.125·FS) 1·us
  IO.ofExcept <| checkRampStop "smooth" 3 3 fun ch => ProgramM.lower <| ch.smoothRampTo (-2·MHz) (0.125·FS) 1·us
  IO.ofExcept <| checkRampStop "quadratic" 2 0 fun ch => Pulses.Rwg.piecewisePolyRamp ch [
    ⟨1·us,.cubic (1·MHz) 0 (1·MHz).uHz 0 (2·MHz),.const (0.25·FS),.zero⟩]
  IO.ofExcept <| checkRampStop "preloaded FT1" 1 0 (fun ch => do
    let tone ← CompileM.known ch
    let base := constTone (← CompileM.tuning ch tone.freq) tone.amp.toAp0 tone.phase.toPof
    CompileM.stageTone ch {base with fte := 0x31000000, ft1 := -17} tone.mode
    CompileM.commitPort ch
    CompileM.Core.wait 1·us
    ProgramM.lower <| ch.update {freq := tone.freq}) true
  IO.ofExcept <| checkRampStop "preloaded AP3" 0 3 (fun ch => do
    let tone ← CompileM.known ch
    let base := constTone (← CompileM.tuning ch tone.freq) tone.amp.toAp0 tone.phase.toPof
    CompileM.stageTone ch {base with ape := 0x91000000, ap3 := 17} tone.mode
    CompileM.commitPort ch
    CompileM.Core.wait 1·us
    ProgramM.lower <| ch.update {amp := tone.amp}) (preloadedStatic := true)
  -- Both derivative rows are already zero in the staging bank. The evolving
  -- control words still require a fresh pair on each axis at the next stop.
  IO.ofExcept <| checkRampStop "cached zero FT1/AP1" 1 1 (fun ch => do
    let tone ← CompileM.known ch
    let base := linearRamp (← CompileM.tuning ch tone.freq) 0 tone.amp.toAp0 0 tone.phase.toPof
    CompileM.stageTone ch base (.segment
      ⟨.evolving tone.freq (some tone.freq), .evolving tone.amp (some tone.amp), tone.phase⟩)
    CompileM.commitPort ch
    CompileM.Core.wait 1·us
    CompileM.stopRamp ch) (cachedZero := true)
  IO.println "Ramp stop capture and fetched zero pairs verified: FT1, AP1, quadratic, cubic FT/AP1-3, preloaded FT1/AP3, cached zeros, sparse static update"
  IO.ofExcept checkNegativeReturn
  IO.println "Negative FT0/FT1 followed by adjacent CHI 0 and CLO 0 verified"
  IO.println s!"CB-01: AP0={stageWords {tone with ap0 := 17}}, POF={stageWords {tone with pof := 97}} preload words"
  let commit := RwgOp.rwgCommit 1 0 0 0
  let origin := 64
  let sites (gap : Nat) := [site origin 0 (.rwgStage 0 tone), site origin 0 (.rwgStage 1 tone),site origin 0 commit,
    site (origin+25) 3 (.ttlWrite 8 8),site (origin+gap) 0 (.rwgStage 0 changed),
    site (origin+gap) 0 (.rwgStage 1 {tone with ap0 := 49,pof := 11}),site (origin+gap) 0 commit]
  let gap := 42
  let (trace,writes) ← IO.ofExcept (run (sites gap) (origin+gap)
    [(origin,#[tone,tone]),(origin+gap,#[changed,{tone with ap0 := 49,pof := 11}])])
  unless trace == [(64,sbgAddr.toNat),(89,ttlAddr.toNat),(origin+gap,sbgAddr.toNat)] do
    throw (IO.userError s!"edge mismatch {trace}")
  IO.println s!"CB-02: L0 issue cycles {trace.map (fun e => e.1-origin)}, both full-port captures verified"
  let late := (writes.filter (· ≥ origin)).map (·-origin)
  unless late == [15,17,19,21,23,27,29,31,33,35,37,39,41] do
    throw (IO.userError s!"preload failed to straddle the rigid edge {late}")
  IO.println s!"CB-02: fetched tone-row writes between captures {late}"
  let expectRejected (sites : List (Site k)) (last : Nat) (want : String) := do
    match run sites last with
    | .ok _ => throw (IO.userError "accepted an infeasible capture")
    | .error got =>
      unless got == want do throw (IO.userError s!"expected {want}, got {got}")
      IO.println s!"CB-03: {got}"
  expectRejected (sites 38) (origin+38)
    "stageLabel=island board=0 port=0 sbg=1 sourceTick=102 calibratedIssueCycle=102 blocker=preload bandwidth availableCycles=0 requiredCycles=4"
  expectRejected [site 64 0 commit,site 77 0 commit] 77
    "stageLabel=island board=0 port=0 sourceTick=77 calibratedIssueCycle=77 blocker=PAR_UPD spacing (14-cycle dead zone) availableCycles=13 requiredCycles=14"
  expectRejected [site 64 0 commit,site 79 0 (.rwgStage 1 tone),site 79 0 commit] 79
    "stageLabel=island board=0 port=0 sbg=1 sourceTick=79 calibratedIssueCycle=79 blocker=preload bandwidth availableCycles=1 requiredCycles=22"
  let fab : BroadcastPlan controller := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,0,1,0⟩
  let .error direct := checkRTProgram fab (fun _ => {}) (.island collision)
    | throw (IO.userError "accepted duplicate raw issue slots")
  unless direct == "stageLabel=island board=0 pinMask=2 sourceTick=32 calibratedIssueCycle=32 blocker=rigid issue collision availableCycles=0 requiredCycles=1" do
    throw (IO.userError s!"lost kernel-level deadline diagnostic {direct}")
  let x ← IO.ofExcept (strobes board5 rfl)
  let y ← IO.ofExcept (strobes board3 rfl)
  unless x.map Prod.fst == [36,98,161,223] && y.map Prod.fst == [33,49,52,55,56] do
    throw (IO.userError s!"wrong projected issues {repr x} / {repr y}")
  IO.println s!"CB-02: board 5 {x.map Prod.fst}, board 3 {y.map Prod.fst}"

end Tests.SchedulerCheckpointB
