import RTMQ.Analysis.Fragment.Resources
import RTMQ.Analysis.Fragment.Timing
import RTMQ.Analysis.Fragment.State
import Tests.Fragments.Reference

namespace Tests.Fragments.Contracts
open RTMQ.Fragment

private def zero : Outputs := ⟨0,0,#v[0,0],none⟩
private def known : Facts rack := fun _ => some zero
private def unknown : Facts rack := fun _ => none

open CatSeq RTMQ.IR RTMQ.Lowering

private def window (program : ProgramM rack Unit) : Except String Timing := do
  let (c,.island m,env) ← (ProgramM.lower program *> CompileM.currentAnchor).runRTProgram
    | throw "unexpected control path"
  let some scan := IslandChecker.checkPoint .loopFixed3Word m
      (fun i => ⟨(env i).functions,entry i,(env i).callerWidth⟩) | throw "fragment replay"
  for i in List.finRange rack.boards.size do
    let plan := (scan.planAt i rfl).code
    let some block := (plan.blocks 0)[0]? | throw "missing test segment"
    let _ ← Resources.summarize (m.sites i) (entry i) (scan.runAt i rfl).2.exit plan.boundary block.body
  Timing.ofIsland m c.b (fun i => (scan.planAt i rfl).code.boundary)

private def timing : IO Unit := do
  let before ← IO.ofExcept (window prepare)
  let after ← IO.ofExcept (window readout)
  for w in [2·us,5·us] do
    let b ← IO.ofExcept (window (body w))
    for t in [before,b,after] do IO.ofExcept t.check
    unless b.earliestIssue == some 200 && b.latestEffect == some (250 + w.cycles) &&
        b.next (before.next 0) == 1250 + w.cycles.toNat do
      throw (IO.userError s!"unexpected body window {repr b}")
  let early ← IO.ofExcept (window crossing)
  let late ← IO.ofExcept (window (lag 1·us do marker.high))
  unless early.earliestIssue == some (-50) && !early.clean && !late.clean &&
      !({before with cooldownUntil := before.duration+1} : Timing).clean do
    throw (IO.userError "accepted cross-cut work")

open RTMQ.Spec

private def resources : IO Unit := do
  let prior : Resources := ⟨0,4,{}, {},false⟩
  let busy := {prior with ports.toneReady := .replicate 4 (.fixed 14)}
  let next := {prior with ports.firstTone := .replicate 4 (some (0,0))}
  unless busy.compatible next 14 && !(busy.compatible next 13) &&
      !(prior.compatible {next with stk := 32} 14) &&
      !(participants rack #[prior,next]).isOk do throw (IO.userError "fleet resource checks")
  unless (registers [.glo 5 1,.amk ttlAddr (.reg 5) (.reg 1) .next]).isOk &&
      !(registers [.glo 30 1]).isOk &&
      !(registers [.amk ttlAddr (.reg 5) (.reg 1) .next]).isOk do
    throw (IO.userError "fragment register dependency")
  let s := entry 1
  let b := s.ext.board
  let tones := b.tones.set 1 (b.tones[1].set 0 0x02000000)
  let captured := b.captured.set 0 (some (Vector.ofFn fun j => tones[j][0]))
  unless settled (.rwg .f1) s &&
      !settled (.rwg .f1) {s with ext.board := {b with tones}} &&
      !settled (.rwg .f1) {s with ext.board := {b with tones,captured}} do
    throw (IO.userError "pending staging or derivative escaped a cut")

private def compilation : IO Unit := do
  for (label,program,ticks) in [("prepare",prepare,750),("short",body 2·us,1000),
      ("long",body 5·us,1750),("readout",readout,750)] do
    let (result,obj) ← IO.ofExcept (compileFragment label entry (program *> pure (label,ticks)))
    unless result == (label,ticks) do throw (IO.userError "lost fragment result")
    unless obj.name == label && obj.payload.time.duration == ticks &&
        !(obj.payload.board 2).resources.touchesOutputs &&
        (obj.payload.board 2).requires.isNone do throw (IO.userError "fragment payload")
    for i in List.finRange rack.boards.size do
      let code := (obj.payload.board i).block
      unless code.term == .fallthrough 1 && !code.body.isEmpty do
        throw (IO.userError "lost continuation or idle participant")
  for bad in [crossing, (Source.Inbox.mk (0 : BoardId rack) 1).arrived.await, (lag 1·us do marker.high)] do
    if (compileFragment "bad" entry bad).isOk then throw (IO.userError "accepted unsafe cut")

def check : IO Unit := do
  compilation
  resources
  timing
  let writer : StateContract rack := ⟨unknown, fun i =>
    if i.val == 0 then .write {zero with latch := 256} else .preserve⟩
  let reader : StateContract rack := ⟨fun i => if i.val == 0 then some zero else none,
    fun _ => .preserve⟩
  let updated ← IO.ofExcept (writer.apply known)
  unless updated 0 == some {zero with latch := 256} && updated 1 == known 1 &&
      (reader.apply known).isOk && !(reader.apply unknown).isOk && !(reader.apply updated).isOk do
    throw (IO.userError "fragment state or frame contract")

end Tests.Fragments.Contracts
