import Conversion.CatSeqToRTMQ.Indexed.Point
import CatSeq.DSL.RTDef
import RTMQ.Replay.ImageReplay
import RTMQ.Machine.SpecLemmas

namespace Tests.SchedulerCheckpointC
open RTMQ.Spec RTMQ.IR RTMQ.Lowering CatSeq
open IslandScheduler

-- The low half consumes exactly the matching pending high half.
theorem matchingHigh [Peripherals E] (s : NodeState E) (h : s.chiStaged = some (a,hi)) :
    CoreDefs.issue s (.clo a lo .next) 0 =
      CoreDefs.writeCsr {s with gloStaged := none,chiStaged := none} a .next none (hi ++ lo) 0 := by
  simp [CoreDefs.issue,h]

-- A selector chooses a bank at fetch and invalidates any pending high half.
theorem directSelector [Peripherals E] (s : NodeState E)
    (sub : csrClass s a = some .subfile) (banked : Peripherals.selector s.ext a = a) :
    CoreDefs.issue s (.sfs a (.direct lane)) 0 = some
      ({s with
        gloStaged := none, chiStaged := none, cursor := s.cursor.set! a.toNat lane
        selectorReady := s.selectorReady.set! a.toNat (s.wallClock+1+subfileReadGap)},false) := by
  simp [CoreDefs.issue,sub,banked,guard]

-- At every parameter value, an accepted successor lies outside the reserved CALL.
theorem pastReturn (h : before span (later issue cost) next) (hj : j ≤ span) :
    issue.eval j + cost ≤ next.eval j := by
  simpa [later,Scheduling.CycleExpr.eval,Nat.add_assoc] using before_sound h hj

private def ttl : Instr := .amk ttlAddr (.xp 1 0) (.xp 1 0) .next
private def selectLane (i : Fin 128) := [Instr.sfs fteAddr (.direct (BitVec.ofNat 8 i.val))]
private def split (limit : Nat) (target : ToneSpec) (reserved : List (Nat × Instr))
    (varying : List CsrAddr := []) :
    Except String (List Instr) := do
  let ctx : Deadline := ⟨"fragmented preload",0,"sbg=0",.fixed limit,.fixed limit⟩
  let base : Booking := {staging := ({} : StagingBank).insert 0 (.replicate 11 (some 0))}
  let cal ← (reserveIssues 0 (reserved.map fun (t,i) =>
    ⟨ctx,.fixed t,1,[i],0,false,selectorNeutral i⟩)).mapError (·.render)
  let (_,placed) ← (scheduleTone (List.flatMap ToneRow.words) selectLane 0 ctx base .full 0 target cal.plan varying).mapError (·.render)
  let mut code := #[]
  for (_,slot) in placed.rows do
    code := code ++ Array.replicate (slot.start.b-code.size) (.nop .next) ++ slot.payload.toArray
  return code.toList ++ [.clo sbgAddr 1 .next,.nop .hold]

private def latch (words : List Instr) (target : ToneSpec) : Except String Unit := do
  let tr ← ImageReplay.replay (.rwg .full) (words.map encode).toArray
    {ext := {board := {markOwned := 0}}} words.length
  let banks := tr.events.filterMap fun e => match e.output with
    | .capture p lanes => some (p,lanes)
    | _ => none
  let expected := (Array.replicate 32 (Vector.replicate 11 (0 : Word))).set! 0 target.rows
  unless banks == #[(0,expected)] do throw "L0 port capture differs"

private abbrev rig : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.rwg .full,0,fun _ => 0⟩,⟨.rsp,0,fun _ => 0⟩]⟩
private def pins : List (TtlOut rig × TtlOut rig) := [
  (TtlOut.master 0 rfl 0,TtlOut.master 0 rfl 1),
  (TtlOut.rwg 1 .full rfl 4,TtlOut.rwg 1 .full rfl 5),
  (TtlOut.rsp 2 rfl 0,TtlOut.rsp 2 rfl 1)]

rtdef markPulse (t : TtlOut r) := do t.pulse 400·ns

private def overlap (a b : TtlOut rig) (offset : Nat) : Except String Unit := do
  let program : CompileM rig Unit := do
    CompileM.Core.wait 1·us
    CompileM.parallelActions [ProgramM.lower <| call (markPulse a) (), do CompileM.Core.wait ⟨offset⟩; ProgramM.lower b.high]
  discard program.runRTProgram

private abbrev samplerRig : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩

structure SampleConfig where
  spacing : Duration

def SampleConfig.set (cfg : SampleConfig) := cfg.spacing

rtdef acquire (cfg : SampleConfig) (repeatRead : Bool) := do
  wait cfg.set
  let x ← Source.Builder.readGpioInput (0 : BoardId samplerRig)
  let y ← if repeatRead then Source.Builder.readGpioInput (0 : BoardId samplerRig) else pure x
  wait cfg.set
  return (x,y)

private def sampleOnce (repeatRead : Bool) : Except String (Nat × List Word) := do
  let spacing := (100·ns : Duration)
  let (bodies,_) ← ((acquire ⟨spacing⟩ repeatRead).projectedBodies).run {}
  let [⟨⟨0,_⟩,f,_⟩] := bodies | throw "expected one projected input sampler"
  let some lib := compileRTFunc #[f] 2 0 0 | throw "sample compilation failed"
  let some code := lib.functions[0]? | throw "missing sample code"
  let client : Array LinkBlock := #[⟨[],.call 2 1⟩,⟨[],.haltHold⟩]
  let some (symbols,im) := linkProgram (client ++ lib.blocks) | throw "sample link failed"
  let some pc := symbols.entryPc[2]? | throw "missing sample entry"
  let s : IslandChecker.State .master := {rsm := 4,ext.board := {
    dio := #v[255,0,0,0],extTtlIn := fun t => BitVec.ofNat 32 t}}
  let t := ptrJumpCycles + spacing.cycles.toNat
  let some cert := checkFunctionCall im pc code s 0 (fun _ _ => true) | throw "sample replay failed"
  let reads := im.filter fun w => match decode w with
    | some (.csr _ a) => a == ttlAddr
    | _ => false
  unless reads.size == 1 do throw s!"expected one input sample, got {reads.size}"
  return (t,returnValues code.signature.outputs cert.exit)

def check : IO Unit := do
  let body ← IO.ofExcept (acquire ⟨100·ns⟩ true).body
  let (.result x, .result y) := body.outputs | throw (IO.userError "missing sample identity")
  if x == y then throw (IO.userError "two source reads shared an identity")
  let bad : Source.Builder samplerRig (Source.arguments []) (Source.Expr _ .word) := do
    let (a,_) ← MonadProgram.par2 (Source.Builder.readGpioInput (0 : BoardId samplerRig)) (pure ())
    return a
  if (Source.define "escape" [] bad).body.isOk then throw (IO.userError "parallel read escaped")
  let (tick,values) ← IO.ofExcept (sampleOnce false)
  unless (← IO.ofExcept (sampleOnce true)) == (tick,values) do
    throw (IO.userError "same-edge sample was not shared")
  unless values == List.replicate 2 (BitVec.ofNat 32 tick) do
    throw (IO.userError s!"expected two copies of input at {tick}, got {values}")
  IO.println s!"CC-01 GPIO: one sample at {tick}, both consumers returned {values}"
  let tone : ToneSpec := {fte := 0,ape := 0,ft0 := 0xabc12345}
  let .error fragmented := split 4 tone [(1,ttl),(3,ttl)] | throw (IO.userError "split an atomic pair")
  IO.println s!"CC-03 I1 rejected: {fragmented}"
  let pair ← IO.ofExcept (split 3 tone [(1,ttl)])
  IO.ofExcept (latch pair tone)
  let scattered ← IO.ofExcept (split 3 tone [(1,ttl)] [ft0Addr])
  unless scattered == pair do throw (IO.userError "lost a split variable upload")
  let late ← IO.ofExcept (split 9 tone [] [ft0Addr])
  unless late.take 6 == List.replicate 6 (.nop .next) && late.length == 11 do
    throw (IO.userError "variable upload lost the adjacent free interval")
  IO.ofExcept (latch late tone)
  let both := {tone with ft1 := 0xdef98765}
  let interleaved ← IO.ofExcept (split 6 both [(3,Instr.sfs fteAddr (.direct 1))])
  unless (interleaved.filter (· == Instr.sfs fteAddr (.direct 0))).length == 2 do
    throw (IO.userError "missing selector reload")
  IO.ofExcept (latch interleaved both)
  IO.println "CC-03 I1/I2 contiguous pair and interleaved banks: 32 lanes x 11 words equal"
  for (a,b) in pins do
    for t in [0,110] do
      let .error err := overlap a b t | throw (IO.userError "accepted instruction inside CALL")
      unless err.contains "exclusive CALL interval" do throw (IO.userError err)
      IO.println s!"CC-03 I3: {err}"
  for ((a,_),(_,b)) in pins.zip (pins.drop 1 ++ pins.take 1) do
    IO.ofExcept (overlap a b 0)
  IO.println "CC-03 I3: three independent cross-board intervals accepted"

end Tests.SchedulerCheckpointC
