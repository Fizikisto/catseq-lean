import Conversion.CatSeqToRTMQ.Indexed.Point
import Conversion.CatSeqToRTMQ.Indexed.Pulses
import CatSeq.DSL.RTDef

namespace Tests.Pdm
open RTMQ.Spec RTMQ.IR RTMQ.Lowering CatSeq IslandChecker

private abbrev kind := BoardKind.rwg .f1
private abbrev rig : Rig := ⟨#[⟨kind,2,fun _ => 1⟩]⟩
private abbrev dom : ParamDomain := ⟨0,0⟩
private def ch (port : Fin 4) : RfChan rig :=
  RfChan.onPort {board := 0, pdmDelay := 4·ns} .f1 port
private def entry : State kind :=
  {ext := {board := {}}, wallClock := 94, fetchAt := 94, rsm := 4}

private def gate (merged : Bool) (width : Duration := 24·ns) : CompileM rig Unit := ProgramM.lower do
  CatSeq.wait (40·ns)
  if merged then
    (ch 0).on
    (ch 3).on
    CatSeq.wait width
    (ch 0).off
    (ch 3).off
  else (ch 0).pulse width
  CatSeq.wait (8·ns)

private def image (seq_ : CompileM rig Unit) : Option (RigidIsland rig dom × Array Word × Nat) := do
  let (_, .island m,env) ← seq_.runRTProgram.toOption | none
  let p ← IslandScheduler.prepare .loopFixed3Word m 0 (env 0).functions 0 0
  let ⟨im,out⟩ ← IslandChecker.check p 0 entry
  return (m,im,out.fetches)

rtdef timed (c : RfChan r) := do
  c.on
  wait 40·ns
  c.off

private def callGate : ProgramM rig Unit := do
  (ch 1).on
  wait (1·us)
  call (timed (ch 0)) ()
  wait (1·us)
  (ch 1).off

private def write (v : Word) := encode (.clo pdmAddr (v.extractLsb' 0 20) .next)

-- Mutants must still execute to the same end cycle. Except for a missing
-- close they even have the same final PDM as the original program.
private def reject (name : String) (m : RigidIsland rig dom) (im : Array Word)
    (n duration : Nat) (final : Word := 0x1111) : Except String Unit := do
  let some out := runImage im n entry | throw s!"{name}: invalid mutant"
  unless out.wallClock == entry.wallClock + duration && out.ext.board.pdm == final do
    throw s!"{name}: unexpected exit"
  unless (checkPdm m 0 0 entry im n).isNone do throw s!"{name}: accepted PDM mismatch"

private def checkGate : Except String Unit := do
  -- 94 + 10 requested - 1 path lead - 2 trigger skew - 1 board delay
  let some (_,long,count) := image (gate false (400·ns)) | throw "timer pulse rejected"
  unless ImageReplay.fetchedPdm long count kind entry == some [⟨100,0x1110⟩,⟨200,0x1111⟩] do
    throw "timer pulse compensation"
  -- Short waits leave single-cycle NOPs for length-preserving mutations.
  let some (m,im,n) := image (gate false) | throw "pulse rejected"
  let expected : List PdmWrite := [⟨100,0x1110⟩,⟨106,0x1111⟩]
  unless ImageReplay.fetchedPdm im n kind entry == some expected &&
      PdmWrite.transitions 0 0x1111 expected == [(100,0),(106,1)] do throw "pulse compensation"
  let some openPc := im.finIdxOf? (write 0x1110) | throw "missing open"
  let some closePc := im.finIdxOf? (write 0x1111) | throw "missing close"
  let nop := encode (.nop .next)
  let dropOpen := im.set openPc nop
  let dropClose := im.set closePc nop
  reject "missing open" m dropOpen n 18
  reject "missing close" m dropClose n 18 0x1110
  reject "shorter by one" m (dropOpen.set! (openPc.val+1) (write 0x1110)) n 18
  reject "longer by one" m (dropClose.set! (closePc.val+1) (write 0x1111)) n 18
  reject "extra transition" m (im.set! (openPc.val+2) (write 0x1112)) n 18
  reject "repeated open" m (im.set! (openPc.val+2) (write 0x1110)) n 18
  let some (_,both,count) := image (gate true) | throw "compatible RF0/RF3 edits rejected"
  unless ImageReplay.fetchedPdm both count kind entry == some [⟨100,0x0110⟩,⟨106,0x1111⟩] do
    throw "same-cycle PDM edits did not coalesce"
  let some (cm,ci,cn) := image (ProgramM.lower callGate) | throw "CALL rejected"
  unless ImageReplay.fetchedPdm ci cn kind entry ==
      some [⟨95,0x1101⟩,⟨345,0x1100⟩,⟨355,0x1101⟩,⟨605,0x1111⟩] do
    throw "CALL trace"
  let some pc := ci.finIdxOf? (write 0x1100) | throw "missing CALL open"
  reject "missing open inside CALL" cm (ci.set pc nop) cn (cm.duration.eval 0)

-- A drained TIM still has its upper bits. Exercise the actual standalone
-- image, including the unexecuted terminal hold, from that dirty state.
private def compact : Except String Unit := do
  let long := (2^20 + 30 : Nat)
  let arm := (timWait (long+1)).map encode |>.toArray
  let some prior := runImage arm arm.size entry | throw "long timer"
  unless prior.ext.tim.toNat == long && prior.ext.deadline.isNone &&
      prior.wallClock == entry.wallClock + long + 1 do throw "TIM did not drain"
  let dirty := {prior with pc := 0}
  for (d,n) in [(1,1),(7,1),(9,3),(10,4),(11,3),(14,2),(15,3),(20,3),(21,3),(22,3),(30,3),
      (2^20,3),(2^20+1,3),(2^32,3)] do
    let m : RigidIsland rig dom := {logicalDuration := .fixed d, sites := fun _ => []}
    let some p := IslandScheduler.prepare .probeCompact m 0 #[] 0 0 | throw s!"prepare {d}"
    if (IslandChecker.check p 0 {dirty with pendingResume := true}).isSome then
      throw "admitted stale request"
    let some ⟨im,run⟩ := IslandChecker.check p 0 dirty | throw s!"compact check {d}"
    let expected := if d ≤ 10 || d == 14 || d == 15 || d == 21 then linearWait d else timWait d
    unless im == ((expected ++ [Instr.nop .hold]).map encode).toArray &&
        run.fetches == n && run.exit.wallClock == dirty.wallClock + d do
      throw s!"compact image length or timing {d}"
    if d == 30 && (im[0]? != some (encode (.chi timAddr 0)) ||
        im[1]? != some (encode (.clo timAddr 29 .next)) ||
        im[2]? != some 0x02e30104) then throw "missing fused TIM=29"
  unless (IslandScheduler.gap .probeCompact 0 (.fixed 0) (.fixed (2^32+1))).isNone &&
      Gap.emit .interlock 30 == linearWait 30 do throw "compact range or interlock"

-- Cold and consecutive waits, including stale upper bits. Only the
-- ordinary timer group owns the RSM assignment. No external events here.
private def fused : Except String Unit := do
  let fixed := timWait 11
  let prepared := [timerLoadReg 18,timerHold]
  let fetch (s : State kind) (xs : List Instr) := runImage (xs.map encode).toArray xs.length s
  let legacy := [Instr.chi timAddr 0,.clo timAddr 10 .next,.nop .hold]
  if bodyAllowed legacy || bodyAllowed prepared || bodyAllowed [timerHold] then
    throw "unchecked HOLD in fixed-duration body"
  let cold := {entry with rsm := 0, ext.tim := 0xfff00000, tcsMem := entry.tcsMem.set! 18 10}
  let armed := {cold with rsm := 0x82}
  match h : runBody armed fixed with
  | some u =>
    if (checkBodyClock armed u fixed h).isSome then throw "timer in an armed CALL window"
  | none => throw "missing isolated timer replay"
  for xs in [fixed,prepared] do
    if (fetch {cold with pendingResume := true} xs).isSome ||
        (fetch {cold with resumeMisaligned := true} xs).isSome then throw "unsafe TIM restart"
    for mask in [0,0x100002] do
      let some v := fetch {cold with rsm := mask} (xs ++ xs) | throw "consecutive timer"
      let elapsed := if xs == fixed then 22 else 20
      unless v.wallClock == cold.wallClock+elapsed && v.fetchAt == v.wallClock &&
          v.holdAt.isNone && v.ext.deadline.isNone && v.rsm == 4 &&
          !v.pendingResume && !v.resumeMisaligned && v.toCoreState.excClean do
        throw "wrong fused wake"
  if (fetch {cold with tcsMem := cold.tcsMem.set! 18 9} prepared).isSome ||
      (fetch cold (timerWords 0 9)).isSome then throw "sub-minimum timer"

def check : Except String Unit := do
  fused
  checkGate
  compact
  for port in List.finRange 4 do
    for src in List.finRange 8 do
      let shift := 4 * port.val
      let v : Word := (0x1111 &&& ~~~((7 : Word) <<< shift)) ||| (BitVec.ofNat 32 src.val <<< shift)
      let raw := v ||| 0x8888
      let request : RigidIsland rig dom := {logicalDuration := .fixed 5, sites := fun ⟨0,_⟩ =>
        [⟨.fixed 3,port.val,.peripheral (.pdmWrite raw)⟩,⟨.fixed 4,port.val,.peripheral (.pdmWrite raw)⟩]}
      let some obs := checkPdm request 0 0 entry #[write raw,write raw] 2 | throw "selector replay"
      let writes := obs.val.pdmWrites
      unless writes == [⟨94,v⟩,⟨95,v⟩] do throw "selector value or multiplicity"
      for p in List.finRange 4 do
        let changes := if port == p && src.val != 1 then [(94,BitVec.ofNat 3 src.val)] else []
        unless PdmWrite.transitions p 0x1111 writes == changes do throw "selector transitions"
  let amk (r : Reg) := encode (.amk pdmAddr (.reg r) (.imm 0) .next)
  unless ImageReplay.fetchedPdm #[amk 0,amk 1] 2 kind entry == some [⟨95,0⟩] do
    throw "AMK mask enable"

end Tests.Pdm
