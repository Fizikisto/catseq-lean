import RTMQ.Spec.Boards

namespace Tests.CsrHigh
open RTMQ.Spec

-- The-- Chassis 2 §9. The faulted run is not certified even for a gap that
-- recovered on the bench. A fresh handoff is a separate precondition.
private def pending [BoardIO B] (start : NodeState (CohExt B)) : Except String Unit := do
  let fetch (s : NodeState (CohExt B)) (xs : List Instr) :=
    runImage (xs.map encode).toArray xs.length s
  let mask := Instr.amk rsmAddr (.reg 1) (.imm 4) .next
  let hold := Instr.amk rsmAddr (.reg 1) (.imm 4) .hold
  let load := [Instr.chi timAddr 0, .clo timAddr 29 .next]
  let off := Instr.amk excAddr (.xp 2 0) (.reg 0) .next
  let some fault := fetch {start with excEnable := 2} [off,mask,.chi timAddr 0,.clo timAddr 15 .next,.nop .pause,.nop .pause]
    | throw "missing timer fault"
  unless fault.excEnable == 0 && fault.excFlags == 2 && fault.pendingResume && fault.resumeMisaligned && fault.ext.deadline.isNone do
    throw "missed TIM certified as ordinary"
  let some diag := injectRemoteInstr fault fault.wallClock (.csr 17 excAddr)
    | throw "EXC diagnostic"
  unless diag.tcsMem[17] == 2 && diag.pendingResume && diag.resumeMisaligned do
    throw "EXC read repaired timing"
  let some second := injectRemoteInstr diag diag.wallClock (.csr 18 excAddr)
    | throw "second EXC read"
  unless second.tcsMem[18] == 0 && second.excFlags == 0 && second.pendingResume &&
      second.resumeMisaligned && (stepInstr second (.nop .next)).isNone do
    throw "EXC history or destructive read"
  let some rewritten := injectRemoteInstr second second.wallClock mask | throw "rewrite RSM"
  unless rewritten.pendingResume && rewritten.resumeMisaligned do throw "RSM cleared fault"
  let dirty := {start with pendingResume := true}
  for k in [4,5] do
    let seq := load ++ [mask] ++ List.replicate k (.nop .next) ++ [.nop .hold]
    if (fetch dirty seq).isSome then throw "pending-only split wait"
    if (fetch {rewritten with pc := 0} seq).isSome then throw "certified dirty timer"
    let some clean := fetch {start with rsm := 4} seq | throw "clean split timer"
    unless clean.wallClock == 30 && !clean.pendingResume do throw "clean timing"
  for pre in [[mask], [mask,.nop .pause], [.nop .hold], [hold]] do
    if (fetch dirty (pre ++ load ++ [hold])).isSome then throw "dirty rearm"
  if (fetch dirty [.clo rsmAddr 0 .next,.nop .hold]).isSome then throw "dirty shutdown"
  for n in [10,29] do
    let seq := [mask,.nop .pause,.chi timAddr 0,.clo timAddr (BitVec.ofNat 20 n) .next,hold]
    let some clean := fetch {start with rsm := 0x100002} seq | throw "clean handoff"
    unless clean.wallClock == n+9 && clean.rsm == 4 && clean.ext.deadline.isNone &&
        !clean.pendingResume && !clean.resumeMisaligned do throw "handoff timing"

def check : Except String Unit := do
  pending (B := MasterState) {ext.board := {}}
  pending (B := RwgState .f1) {ext.board := {}}

end Tests.CsrHigh
