import Tests.SchedulerCheckpointB
import CatSeq.DSL.Entry
import Conversion.CatSeqToRTMQ.Indexed.Point
import Pipeline.RTMQ.Artifact

namespace Tests.SchedulerCheckpointD
open CatSeq RTMQ.Spec RTMQ.IR RTMQ.Lowering

private abbrev rack : Rig := ⟨#[⟨.rwg .full,0,fun _ => 0⟩]⟩
private def ch : RfChan rack := RfChan.onPort {board := 0} .full 0

rtdef twoLevels (c : RfChan r) := do
  c.set 1.5·MHz 0.12·FS
  wait 400·ns
  c.set (-2·MHz : Freq) 0·FS

private def program (n : Nat) : CompileM rack Unit := ProgramM.lower do
  ch.on
  CatSeq.wait 1·us
  forRT n (call (twoLevels ch) ()) (some 1·us)

private def verify (n : Nat) : Except String Unit := do
  let (_, .island m,env) ← (program n).runRTProgram | throw "expected a single island"
  unless m.logicalDuration.b == 250 + n*250 do throw "incorrect source cursor"
  let plan ← (IslandScheduler.prepareDetailed .loopFixed3Word m 0 (env 0).functions 0 0).mapError (·.render)
  let mut s : ImageReplay.Machine (.rwg .full) := {rsm := 4,ext := {board := {markOwned := 0}}}
  let some ⟨im,_⟩ := IslandChecker.check plan 0 s | throw "counted call failed linked machine check"
  let origin := m.lead+250
  let target := (List.range n).flatMap fun j =>
    [(origin+j*250,(0.12·FS).toAp0.toNat),(origin+j*250+100,0)]
  let fuel := (n+1)*(im.size+10)
  let tr ← ImageReplay.replay (.rwg .full) im s fuel
  let observed := tr.events.toList.filterMap fun e => match e.output with
    | .capture 0 lanes => lanes[0]?.map fun w => (e.cycle,w[7].toNat)
    | _ => none
  unless observed == target do throw s!"N={n} captures={observed} expected={target}"
  let mut writes := #[]
  for _ in [:fuel] do
    if s.holdAt.isSome then break
    let some op := im[s.pc]?.bind decode | throw "invalid loop word"
    if let .clo a .. := op then
      if pofAddr ≤ a && a ≤ ap3Addr then writes := writes.push s.wallClock
    let some next := stepInstr s op | throw "L0 rejected loop instruction"
    s := next
  for j in [1:n] do
    let first := origin+j*250
    unless writes.any (fun t => first-150+14 ≤ t && t < first) do throw s!"iteration {j} missed preload"
  if n != 0 then
    let final := s.ext.board
    for lane in List.finRange 32 do
      let active := final.captured[lane.val]!
      let staged := Vector.ofFn fun row : Fin 11 => final.tones[row][lane.val]!
      unless active == some staged do throw s!"unlatched words on lane {lane.val}"
  if let some (last,_) := observed.getLast? then
    unless writes.all (· < last) do throw "uncommitted staging after the final edge"

private abbrev fleet : Rig :=
  ⟨#[⟨.master,0,fun _ => 0⟩] ++ Array.replicate 12 ⟨.rwg .full,0,fun _ => 0⟩⟩
private local instance : NeZero fleet.boards.size := ⟨by decide⟩
private def fab : BroadcastPlan fleet := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,1,0⟩
private def train (n : Nat) : CompileM fleet Unit := ProgramM.lower do
  let gate (i : BoardId fleet) (p : Fin 4) (h : fleet.boards[i].kind = .rwg .full) :=
    RfChan.onPort (rig := fleet) {board := i, pdmDelay := 0.5·us} .full p (kindEq := h)
  CatSeq.wait 1·us
  let marker : TtlOut fleet := .rwg 5 .full rfl 2
  if n > 2 then marker.high
  forRT n (call (SchedulerCheckpointB.fiveOutputs (gate 5 3 rfl) (gate 3 0 rfl) (gate 3 1 rfl)
    (gate 3 2 rfl) (.rwg 5 .full rfl 3)) ()) (some 1·us)
  if n > 2 then marker.low

private def trainSize (n : Nat) : IO (List Nat) := do
  let start ← IO.monoMsNow
  let (_,k,env) ← IO.ofExcept ((train n).runRTProgram (master := some 0))
  let .island m := k | throw (IO.userError "train split across islands")
  let im ← IO.ofExcept (compileLinked fab env k)
  let sizes := (List.finRange 13).map fun i => (im.imagesAt 0 i).size
  let elapsed := (← IO.monoMsNow)-start
  unless elapsed < 500 && m.logicalDuration.b == 250+n*250 do
    throw (IO.userError s!"count={n} elapsed={elapsed} duration={m.logicalDuration.b}")
  IO.println s!"CD-01 N={n} cycles={n*250} ms={elapsed} sizes={sizes}"
  return sizes

def check : IO Unit := do
  let baseline ← trainSize 0
  let small ← trainSize 10
  let large ← trainSize 10000
  unless small == large && (small.sum-baseline.sum) < 200 do
    throw (IO.userError "loop image exceeds constant space budget")
  for n in [0,1,2,3,100] do
    IO.ofExcept (verify n)
    IO.println s!"CD-01 N={n} verified {2*n} captures on the period grid, no pending writes"

end Tests.SchedulerCheckpointD
