import RTMQ.Conversion.ScheduleToMachine.IslandScheduler
import RTMQ.Conversion.BoardToSchedule.Timing
import RTMQ.Analysis.CallSummary
import Scheduling

namespace Tests.Scheduling
open _root_.Scheduling

/-- A load issues on a shared port. Its result must be ready before a
second issue, which commits two ticks later at tick 12. -/
private def exampleProblem : Problem String :=
  let issue : Point := ⟨0,0⟩
  let ready : Point := ⟨0,4⟩
  let prepare : Point := ⟨1,-2⟩
  let commit : Point := ⟨1,0⟩
  { operations := #[⟨0,9⟩,.exact 12]
    bounds := [⟨prepare,⟨8,10⟩⟩]
    dependencies := [⟨ready,prepare⟩]
    claims := [⟨"port",issue,⟨0,1⟩⟩,⟨"port",prepare,commit⟩,⟨"value",ready,commit⟩] }

-- The second resource origin is two ticks before the commit. The
-- dependency, including its sign, must be present in the checked input.
example {s : Solution} {x y : Nat} (ok : Valid exampleProblem s) (hx : s.starts[0]? = some x)
    (hy : s.starts[1]? = some y) :
    ResourceWindow.fits {lastRelease := some 4} {firstNeed := some 0}
      ((y + (-2 : Int)) - (x + (0 : Int))) := by
  apply Boundary.scheduled_handoff ok _ _ hx hy
  simp [exampleProblem]

private def atoms : Except String Unit := do
  let a : Atomic := ⟨78,89,2⟩
  let some early := a.solve .early | throw "missing early pair"
  let some late := a.solve .late | throw "missing late pair"
  unless early.val.starts == #[78] && late.val.starts == #[87] do throw "atomic bounds"
  for bad in [Atomic.mk 88 89 2, ⟨89,78,2⟩, ⟨0,1,0⟩] do
    if (bad.place .early).isSome || (bad.place .late).isSome then throw "partial atomic write"

private def placement : Except String Unit := do
  let solve (p : Problem String) := Placement.solve p
  let .ok a := solve exampleProblem | throw "dependency propagation"
  unless a.val.starts == #[0,12] do throw "unstable earliest start"
  let busy : Problem String := {
    operations := #[⟨0,5000000⟩,.exact 0,.exact 1000000]
    claims := [⟨"spi",⟨0,1⟩,⟨0,4⟩⟩,⟨"spi",⟨1,0⟩,⟨1,1000000⟩⟩,
      ⟨"spi",⟨2,0⟩,⟨2,240⟩⟩,⟨"issue",⟨0,0⟩,⟨0,1⟩⟩] }
  let .ok b := solve busy | throw "calendar search"
  unless b.val.starts == #[1000239,0,1000000] do throw "wrong release or acquire offset"
  let .error .searchExhausted := solve {busy with operations := #[.exact 1,.exact 0,.exact 1000000]}
    | throw "overlapping exact intervals"
  let .error .malformed := solve {busy with operations := #[]} | throw "dangling claim"
  let .error .searchExhausted := solve {exampleProblem with operations := #[⟨7,9⟩,.exact 12]}
    | throw "unsatisfied dependency"
  let .error .searchExhausted := solve {exampleProblem with bounds := [⟨⟨0,4⟩,.exact 0⟩]}
    | throw "negative latest start"
  let tied : Problem String := {
    operations := #[⟨0,4⟩,⟨0,4⟩]
    claims := [⟨"p",⟨0,0⟩,⟨0,4⟩⟩,⟨"p",⟨1,0⟩,⟨1,1⟩⟩] }
  let .ok c := solve tied | throw "tied placements"
  unless c.val.starts == #[0,4] do throw "unstable tie break"
  let tricky := {tied with operations := #[⟨0,1⟩,⟨0,2⟩]}
  unless verify tricky ⟨#[1,0]⟩ do throw "missing feasible alternative"
  let .error .searchExhausted := solve tricky | throw "greedy failure is inconclusive"
  let .ok alt := Placement.solve tricky {alternatives := 1} | throw "discarded alternative"
  unless alt.val.starts == #[1,0] do throw "incorrect recovered placement"
  let .ok late := Placement.solve tied {direction := .late} | throw "late placement"
  unless late.val.starts == #[4,3] do throw "missed prior release boundary"
  let .error .rejected := Placement.checked tricky (fun _ => .ok ⟨#[0,0]⟩)
    | throw "accepted invalid proposal"
  let .error .malformed := Placement.checked {tricky with operations := #[]}
      (fun _ => .error .searchExhausted) | throw "malformed input reached search"

open RTMQ RTMQ.IR RTMQ.Spec in
private def operands : Except String Unit := do
  let run (xs : List Instr) := xs.foldlM stepInstr ({ext.board.ttl := 0xa5a5} : NodeState MasterExt)
  for (v,width) in [(0,1),(0x7ffff,1),(0x80000,2),(0xfff7ffff,2),(0xfff80000,1),(0xffffffff,1)] do
    let xs := loadImm 6 v
    let some s := run xs | throw "constant issue"
    unless xs.length == width && s.tcsMem[6] == v do throw "signed GLO width"
  let plan m v := MasterOp.lower (.ttlWrite m v) 19
  for (mask,value,size) in [(1,1,1),(0x11,0,3),(0x11,1,3),(0x11,0x11,3),
      (0x80010001,0x80010001,4),(0x80010001,0x10001,5),(0x81010001,0x81000001,6)] do
    let p := (plan mask value).withScratch 10
    let some s := run p.words | throw "masked issue"
    unless p.words.length == size && s.ext.board.ttl == masked 0xa5a5 mask value &&
      s.ext.board.trace.map (·.cycle) == [size-1] do throw s!"mask selection {mask} {value}"
  unless (plan 0x11 1).issue == .amk ttlAddr (.reg 6) (.imm 1) .next &&
      (plan 0x11 0x11).issue == .amk ttlAddr (.reg 6) (.reg 6) .next &&
      (flagWrite ttlAddr 2 (.reg 20) 18).prepare.isEmpty &&
      (flagWrite ttlAddr 0x11 (.reg 20) 18).words ==
        [.glo 18 0x11,.nop .next,.amk ttlAddr (.reg 18) (.reg 20) .next] do
    throw "implicit scratch or stale dynamic GPIO"
  unless writeWord ft1Addr 0 == [.chi ft1Addr 0,.clo ft1Addr 0 .next] &&
      Lowering.timerLoadReg 8 == .amk timAddr (.xp 2 0) (.reg 8) .next do
    throw "numeric mode or CSR literal"

open RTMQ RTMQ.IR RTMQ.Spec in
private def devices : Except String Unit := do
  let k := BoardKind.rwg .full
  let some capture := lowerBoardOp k (.rwgCommit 1 0 0 0) 19 | throw "commit"
  let some stage := lowerBoardOp k (.rwgStage 0 (linearRamp 1 2 3 4 0)) 19 | throw "stage"
  let some pdm := lowerBoardOp k (.pdmWrite 7) 19 | throw "pdm"
  let some ttl := lowerBoardOp k (.ttlWrite 1 1) 19 | throw "ttl"
  let p := Timing.contracts k [(.exact 64,capture),(⟨0,160⟩,stage),
    (.exact 132,capture),(.exact 136,pdm),(.exact 140,ttl)]
  unless verify p ⟨#[64,114,132,136,140]⟩ do throw "legal RWG preparation"
  for bad in [#[64,60,132,136,140], #[64,160,132,136,140], #[64,114,132,136,141]] do
    if verify p ⟨bad⟩ then throw "write crossed a capture or moved an edge"
  let shots := Timing.contracts k [(.exact 64,capture),(⟨65,90⟩,capture)]
  unless verify shots ⟨#[64,78]⟩ && !verify shots ⟨#[64,77]⟩ do throw "PAR_UPD guard"
  let wide : PeripheralPlan := {
    prepare := [.sfs fteAddr (.direct 0),.chi ft0Addr 0],
    issue := .clo ft0Addr 1 .next, stagePort := some 0}
  let boundary := Timing.contracts k [(.exact 64,capture),(⟨65,90⟩,wide)]
  unless !verify boundary ⟨#[64,78]⟩ && verify boundary ⟨#[64,79]⟩ do
    throw "wide row must wait for PAR_UPD at CHI"
  let body (n : Nat) := [Instr.clo sbgAddr 1 .next] ++ List.replicate n (Instr.nop .next) ++ wide.words
  unless (Lowering.auditCallWords k false (body 11)).isNone &&
      (Lowering.auditCallWords k false (body 12)).isSome do throw "CALL staged before PAR_UPD release"
  -- Same CB-02 inputs as SchedulerCheckpointB. Supply individual dirty
  -- rows, keeping each selector or high word adjacent to its low word.
  let tone := constTone 0x12345678 0x1000 0
  let changed := cubicRamp 0x12345679 0x1000001 0x1000002 0x1000003 2 3 4 5 1
  let rows (idx : Fin 128) (t : ToneSpec) : List ToneRow :=
    (t.dirtyRows idx .full (tone.rows.map some)).zipIdx.map fun (r,i) =>
      {r with select := i == 0 || r.narrowLiteral}
  let writes := rows 0 changed ++ rows 1 {tone with ap0 := 49,pof := 11}
  let some edge := lowerBoardOp k (.ttlWrite 8 8) 19 | throw "TTL"
  let mut plans : List (Window × PeripheralPlan) := []
  for row in writes do
    let some last := row.words.getLast? | throw "empty row"
    plans := plans ++ [(⟨64 + parUpdCycles + row.words.length - 1,105⟩,
      {prepare := row.words.dropLast,issue := last,stagePort := some 0})]
  let cb := Timing.contracts k ([(.exact 64,capture),(.exact 89,edge)] ++ plans ++ [(.exact 106,capture)])
  let .ok schedule := Placement.solve cb | throw "split preparation failed"
  unless schedule.val.starts == #[64,89,79,81,83,85,87,91,93,95,97,99,101,103,105,106] do
    throw "CB-02 write timing"
  let some servo := lowerBoardOp .rsp (.servo 0 .start [⟨.gain,1⟩]) 19 | throw "servo"
  let rsp := Timing.contracts .rsp [(⟨0,64⟩,servo)]
  unless verify rsp ⟨#[64]⟩ && !verify rsp ⟨#[0]⟩ do throw "RSP setup before origin"
  let mask (r : Reg) : Problem Timing.Resource :=
    { operations := #[.exact 0,.exact 10,.exact 20]
      claims := Timing.maskLease 6 ⟨0,0⟩ ⟨1,0⟩ ++ Timing.maskLease r ⟨1,0⟩ ⟨2,0⟩ }
  let proposal : Solution := ⟨#[0,10,20]⟩
  unless verify (mask 8) proposal && !verify (mask 7) proposal do throw "live pair overwritten"

open RTMQ.Lowering.IslandScheduler in
private def calendars : Except String Unit := do
  unless Placement.byDeadline Prod.fst [(2,0),(1,1),(2,2)] == [(1,1),(2,0),(2,2)] do
    throw "unstable deadline order"
  let ctx (n : Nat) : Deadline := ⟨"fixed",0,"output",.fixed n,.fixed n⟩
  let pdm : RTMQ.IR.PeripheralPlan := {prepare := [], issue := .clo RTMQ.Spec.pdmAddr 1 .next}
  let reserved (w : RTMQ.Spec.Instr) : Calendar Work :=
    ({} : Calendar Work).insert 10 ⟨.fixed 10,1,.words [w],ctx 10,true⟩
  let fill (c : Calendar Work) := c.refine (ctx 10) .machine pdm 6 true
  let .ok result := fill (reserved pdm.issue) | throw "valid PDM reservation"
  let some row := result[10]? | throw "lost PDM issue"
  let .words [w] := row.payload | throw "wrong PDM payload"
  unless w == pdm.issue && (fill {}).toOption.isNone &&
      (fill (reserved (.nop .next))).toOption.isNone &&
      ((reserved pdm.issue).refine (ctx 10) .machine
        {pdm with issue := .nop .next} 6 true).toOption.isNone &&
      (fill ((reserved pdm.issue).modify 10 fun r => {r with length := 2})).toOption.isNone do
    throw "unauthorized fixed issue replacement"
  let edge (n : Nat) : RigidIssue Unit := ⟨ctx n,.fixed n,1,(),1,false,false⟩
  let fixed := [edge 10,edge 24]
  let put (cal : Calendar Unit) (t n due : Nat) :=
    cal.insert t ⟨.fixed t,n,(),ctx due,false⟩
  let base := put (put {} 10 1 10) 24 1 24
  let blocked := put {} 1 1 1
  let timeline := Calendar.timeline blocked 0
  unless timeline.earliest (.fixed 0) (.fixed 0) 0 == some (.fixed 0) &&
      timeline.earliest (.fixed 0) (.fixed 0) 1 == none do throw "empty operand occupies a slot"
  let rows := [Placement.Timeline.Prepared.mk () 2 false]
  let some [split] := timeline.ordered (fun _ => true) (.fixed 0) (.fixed 4) rows
    | throw "lost separate setup"
  unless split.separateSetup == some (.fixed 0) && split.start == .fixed 2 &&
      (timeline.ordered (fun _ => false) (.fixed 0) (.fixed 4) rows).isNone do
    throw "setup survived clobber"
  let masks (release : Nat) :=
    maskSlots ({} : Calendar Unit) 1 (.fixed 0) (.fixed release) (.fixed 10) (.fixed 9) (by decide) 2 2
  let some pair := masks 5 | throw "lost exact scratch handoff"
  unless pair.first.b == 5 && pair.last.b == 7 && (masks 6).isNone do
    throw "mask writeback or prior register lease"
  -- Only the two complete registers can be separated. Keep each
  -- GLO/GHI pair contiguous and leave a writeback tick before AMK.
  let splitCal := put {} 6 1 6
  let some loads := maskSlots splitCal 0 (.fixed 4) (.fixed 0) (.fixed 10) (.fixed 9) (by decide) 2 2
    | throw "a fixed edge between independent AMK loads blocked both"
  unless loads.first.b == 4 && loads.last.b == 7 &&
      ((Calendar.timeline splitCal 0).latest (.fixed 4) (.fixed 9) 4).isNone do
    throw "wrong AMK load pair or contiguous block over a fixed edge"
  let fragments := Calendar.timeline base 0
  unless (fragments.latest (.fixed 0) (.fixed 25) 2).map Subtype.val == some (.fixed 22) &&
      (fragments.latest (.fixed 9) (.fixed 12) 2).isNone &&
      fragments.capacity (.fixed 9) (.fixed 12) == 2 do throw "late pair split over a fixed edge"
  let occupiedScan := Calendar.timeline base 1
  if (occupiedScan.reserve ⟨⟨1,8⟩,2,(),ctx 10,false⟩).isSome then
    throw "affine overlap at the second coordinate"
  let some kept := occupiedScan.reserve ⟨⟨1,11⟩,12,(),ctx 24,false⟩
    | throw "adjacent reservations at opposite endpoints"
  unless kept.val.size == 3 && kept.val.contains 10 && kept.val.contains 24 &&
      (occupiedScan.reserve ⟨.fixed 10,1,(),ctx 10,false⟩).isNone do
    throw "overwrote a fixed reservation"
  let packed := put (put base 8 2 10) 11 13 24
  unless verifyCalendar fixed packed do throw "legal calendar with adjacent fragments"
  for bad in [packed.erase 10, put packed 10 2 10, put base 9 2 10,
      put base 2 3 3, put base 0 0 1, put base 24 1 25] do
    if verifyCalendar fixed bad then throw "invalid calendar accepted"
  let close := put (base.erase 24) 23 1 23
  if verifyCalendar [edge 10,edge 23] close then throw "lost strobe protection"
  unless verifyCalendar [edge 10,{edge 23 with ports := 2}] close do throw "unrelated ports"
  let drifting := {edge 10 with start := ⟨1,10⟩, context.calibratedIssueCycle := ⟨1,10⟩}
  let certified ← (reserveIssues 0 fixed fun _ n => n == 1).mapError (·.render)
  unless verifyCalendar fixed certified.plan.rows &&
      !(certified.plan.prepare (ctx 10) (.fixed 12) 1 ()).isOk &&
      !(certified.plan.prepare (ctx 10) (.fixed 9) 2 ()).isOk &&
      !(reserveIssues 1 [drifting,edge 24]).isOk &&
      !(reserveIssues 0 [edge 10,{edge 10 with ports := 2}]).isOk &&
      !(reserveIssues 0 [{edge 10 with width := 0}]).isOk &&
      !(reserveIssues 0 fixed fun _ n => n == 2).isOk do
    throw "incremental calendar accepted invalid coverage, spacing or width"
  let scan := base.modify 10 fun r => {r with start := drifting.start, context := drifting.context}
  unless verifyCalendar [drifting,edge 24] scan &&
      !verifyCalendar [drifting,edge 24] scan 1 do throw "missed affine strobe collision"
  let stale := base.modify 10 fun r => {r with start := drifting.start}
  let late := base.modify 10 fun r => {r with context := drifting.context}
  let spill := packed.modify 11 fun r => {r with start := ⟨1,11⟩}
  unless verifyCalendar fixed stale && !verifyCalendar fixed stale 1 &&
      !verifyCalendar fixed late 1 && !verifyCalendar fixed spill 1 &&
      !verifyCalendar [edge 10,edge 10,edge 24] base &&
      !verifyCalendar fixed base 0 (fun row => row.length == 2) do
    throw "changed issue, deadline, order, coverage or encoded width"
  let call := {edge 10 with width := 10, call := true, ports := 0}
  let occupied := put {} 10 10 10
  unless verifyCalendar [call] occupied && !verifyCalendar [call] (put occupied 15 1 24) do
    throw "CALL occupancy"

-- Independent reference graph for the streaming production construction.
/-- The allocator includes result latency in a local statement's issue
width. SPI additionally holds its lane after the last instruction. -/
structure Step where
  width : Nat
  transfer : Option (Fin 16 × Nat) := none

/-- The conservative local path serializes all effects, including unknown
aliases. A following statement can use any earlier result. Distinct lanes
can still transmit concurrently. Every transfer drains by the block exit. -/
def problem (entry exit : Nat) (steps : List Step) : Problem (Fin 16) := Id.run do
  let mut windows := #[]
  let mut bounds := []
  let mut edges := []
  let mut claims := []
  let mut previous : Option Point := none
  for (step,i) in steps.zipIdx do
    windows := windows.push (Window.mk entry exit)
    let start : Point := ⟨i,0⟩
    let stop : Point := ⟨i,step.width⟩
    if let some ready := previous then edges := ⟨ready,start⟩ :: edges
    previous := some stop
    bounds := ⟨stop,⟨entry,exit⟩⟩ :: bounds
    if let some (lane,busy) := step.transfer then
      let done : Point := ⟨i,(step.width : Int) - 1 + busy⟩
      claims := ⟨lane,start,done⟩ :: claims
      bounds := ⟨done,⟨entry,exit⟩⟩ :: bounds
  return {operations := windows, bounds, dependencies := edges, claims}


private def localSteps : Except String Unit := do
  let some first := Serial.reserve 0 10 17 240 0 (by decide) | throw "initial transfer"
  unless first.due == 256 && first.drain == 256 &&
      (Serial.reserve first.due 255 262 240 first.drain (by decide)).isNone &&
      (Serial.reserve first.due 256 263 240 first.drain (by decide)).isSome do
    throw "lane handoff"
  let trace (lane : Fin 16) (exit : Nat) :=
    problem 0 exit [⟨8,none⟩,⟨2,none⟩,⟨7,some (0,240)⟩,⟨7,some (lane,240)⟩]
  let s : Solution := ⟨#[0,8,10,17]⟩
  unless verify (trace 1 263) s && !verify (trace 0 263) s &&
      !verify (trace 1 262) s && !verify (trace 1 263) ⟨#[0,7,10,17]⟩ do
    throw "readiness, lane occupancy or exit"
  unless verify (trace 0 502) ⟨#[0,8,10,256]⟩ do throw "lane unavailable after completion"
  let effects := problem 0 8 [⟨2,none⟩,⟨2,none⟩,⟨2,none⟩,⟨2,none⟩]
  for reordered in [#[2,0,4,6],#[0,4,2,6],#[0,2,6,4]] do
    if verify effects ⟨reordered⟩ then throw "reordered local effects"

open RTMQ.Lowering.IslandScheduler in
private def cuts : Except String Unit := do
  let cut (xs : Array (Nat × Nat × Nat)) :=
    Periodic.find Prod.fst (·.2.1) (·.2.2) xs 10 10 2
  let samples := #[(9,11,4),(11,12,5),(19,21,4),(21,22,5),(29,31,4),(31,32,5)]
  unless (cut samples).map Subtype.val == some 14 &&
      (cut (samples.set! 5 (31,32,6))).isNone &&
      (cut (samples.push (32,33,7))).isNone &&
      (cut #[(10,20,1)]).isNone do throw "stationary cut or occupied control window"
  let f := Placement.frontier 10 ⟨2,0⟩ (.fixed 12)
  unless f.eval 0 ≥ 12 && f.eval 10 ≥ 20 do throw "crossing affine releases"
  let some wait := gap .loopFixed3Word 5 (.fixed 2) ⟨1,13⟩ | throw "11-tick timer"
  unless (wait.emit 0).length == 3 && (wait.emit 5).length == 3 &&
      (gap .loopFixed3Word 5 (.fixed 2) ⟨1,12⟩).isNone &&
      (gap .loopFixed3Word 0 (.fixed 2) (.fixed 1)).isNone &&
      (gap .loopFixed3Word 0 (.fixed 0) (.fixed (2^32))).isSome &&
      (gap .loopFixed3Word 1 (.fixed 0) ⟨1,2^32⟩).isNone &&
      (gap .probeCompact 1 (.fixed 0) ⟨1,10⟩).isNone &&
      (gap .probeCompact 0 (.fixed 0) (.fixed 10)).isSome do throw "timer bounds"
  let release := 23
  unless Boundary.recurrence release 10 2 3 && !Boundary.recurrence release 10 1 3 &&
      !Boundary.drained release 20 && Boundary.drained release 23 do
    throw "recurrence versus final drain"
  unless Boundary.padding release 9 10 == 4 && Boundary.padding release 15 10 == 0 do
    throw "return latency"
  let held : Scheduling.ResourceWindow := {lastRelease := some 13}
  let need : Scheduling.ResourceWindow := {firstNeed := some 17}
  unless held.fits {} (-9) && held.fits need (-4) && !held.fits need (-5) &&
      (held.join need).exitReady 3 0 == 16 do throw "signed resource handoff"
  let ports : IslandBoundary := {toneReady := (Vector.replicate 4 (.fixed 0)).set 0 (.fixed 20)}
  let independent : IslandBoundary := {firstStrobe := (Vector.replicate 4 none).set 0 (some (0,0))}
  let shared : IslandBoundary := {firstTone := independent.firstStrobe}
  unless independent.fitsAfter ports 0 (.fixed 19) && !shared.fitsAfter ports 0 (.fixed 19) &&
      shared.fitsAfter ports 0 (.fixed 20) do throw "independent strobe and tone resources"
  let w : Scheduling.ResourceWindow := {firstNeed := some 3, lastRelease := some 20}
  unless (applyWindow 0 (.fixed 10) (.fixed 13) w).isSome &&
      (applyWindow 0 (.fixed 10) (.fixed 14) w).isNone do throw "opaque CALL handoff"
  unless fitsNext 2 (.fixed 10) ⟨2,10⟩ (some (0,4)) &&
      !fitsNext 2 (.fixed 10) ⟨2,10⟩ (some (0,3)) do throw "backedge at upper endpoint"

def check : IO Unit := do
  IO.ofExcept cuts
  IO.ofExcept localSteps
  IO.ofExcept calendars
  IO.ofExcept operands
  IO.ofExcept devices
  IO.ofExcept atoms
  IO.ofExcept placement
  let p := exampleProblem
  let s : Solution := ⟨#[6,12]⟩
  unless p.wellFormed && s.time? ⟨1,-2⟩ == some 10 && s.time? ⟨0,-7⟩ == some (-1) &&
      s.time? ⟨2,0⟩ == none do throw (IO.userError "invalid point evaluation")
  unless verify p s && verify p ⟨#[0,12]⟩ do throw (IO.userError "legal schedule rejected")
  for starts in [#[6], #[6,12,0], #[6,11], #[7,12], #[10,12]] do
    if verify p ⟨starts⟩ then throw (IO.userError s!"bad anchor placement {starts}")
  let ports : Problem String := {
    operations := #[⟨0,20⟩,⟨0,20⟩]
    claims := [⟨"port",⟨0,0⟩,⟨0,4⟩⟩,⟨"port",⟨1,0⟩,⟨1,4⟩⟩] }
  unless verify ports ⟨#[0,4]⟩ && verify ports ⟨#[4,0]⟩ &&
      !verify ports ⟨#[0,3]⟩ && !verify ports ⟨#[0,0]⟩ do
    throw (IO.userError "half-open occupancy")
  for bad in [{p with bounds := [⟨⟨1,-2⟩,⟨11,12⟩⟩]},
      {p with dependencies := [⟨⟨0,-7⟩,⟨1,0⟩⟩]},
      {p with claims := [⟨"port",⟨1,0⟩,⟨0,0⟩⟩]},
      {p with claims := [⟨"port",⟨0,-7⟩,⟨1,0⟩⟩]}] do
    unless bad.wellFormed && !verify bad s do throw (IO.userError "invalid point accepted")
  for bad in [{p with operations := #[⟨5,4⟩,.exact 12]},
      {p with bounds := [⟨⟨0,0⟩,⟨1,0⟩⟩]},
      {p with dependencies := [⟨⟨0,0⟩,⟨2,0⟩⟩]},
      {p with claims := [⟨"port",⟨1,0⟩,⟨1,0⟩⟩]},
      {p with claims := [⟨"port",⟨2,0⟩,⟨1,0⟩⟩]}] do
    if bad.wellFormed || verify bad s then throw (IO.userError "malformed scheduling problem")

end Tests.Scheduling
