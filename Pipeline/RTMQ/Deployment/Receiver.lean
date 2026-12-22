import Pipeline.RTMQ.Deployment.Table
import Pipeline.RTMQ.Deployment.Transport
import Conversion.CatSeqToRTMQ.Control.Shell

namespace CatSeq.DeploymentPlan
open Source RTMQ RTMQ.IR RTMQ.Spec RTMQ.Assembly RTMQ.Lowering

structure ReceiverConfig (r : Rig) where
  placements : List (Memory.Placement r)
  boot : Code Unit
  fault : Code Unit

structure ServiceTime where
  call : Scheduling.CallTiming
  phase : Nat
  reentry : Nat
  ready : Nat
  exactReady : ready = call.rearm reentry
  released : call.release ≤ ready
  deriving DecidableEq

structure Receiver (r : Rig) where
  private mk ::
  table : FunctionTable r
  entry : Entry.Compiled r
  times : Array ServiceTime
  armedPc : Nat

variable {r : Rig}

private def linear : FunctionBody r → Bool
  | .stage _ x | .located _ x => linear x
  | .seq a b => linear a && linear b
  | .wait _ | .emit (.memory _) | .emit (.commitDA8 _) => true
  | _ => false

private def uniform : FunctionBody r → Bool
  | .stage _ x | .located _ x => uniform x
  | .loop k (some _) _ x => k.count?.any (· > 0) && linear x
  | x => linear x

private def prepare (t : FunctionTable r) (cfg : ReceiverConfig r) :
    Except String ((Nat × Array (Entry.Issued × ServiceTime)) × Assembly.Object) := do
  let commands := t.bodies.toArray.map fun b => do
    unless uniform b do throw "receiver needs one uniform observation phase"
    Entry.issue cfg.placements t.link.target (fun _ => throw "open receiver operand")
      (FunctionTable.function b) () ()
  let (⟨start,back,calls⟩,obj) ← ControllerUnit.compile t.link.target (.receiver
    ⟨cfg.boot,t.link.receive,commands,cfg.fault⟩)
  let some armed := obj.blocks[start]? | throw "missing emitted arm"
  let reentry := calls.exitCycles + termCycles back true + codeCycles armed.body +
    termCycles armed.term true
  return ((start,calls.results.map fun t =>
    let call := CallPlan.prepared t.toCallTiming calls.prefixCycles
    (t,⟨call,t.counterSetup,reentry,call.rearm reentry,rfl,call.release_le_rearm reentry⟩)),obj)

/-- Walk the selected table cell through the unique zero-argument CALL
    back to the armed block. No other decisions or cycles are legal on
    this path. The CALL summary owns the transfer and result interlock. -/
private def checkService (obj : Assembly.Object) (start slot : Nat)
    (row : Entry.Issued × ServiceTime) : Except String ServiceTime := do
  let (t,expected) := row
  let getBlock (n : Nat) : Except String LinkBlock := do
    let some block := obj.blocks[n]? | throw "missing dispatch block"
    return block
  let cost (b : LinkBlock) := b.elapsed true
  let arm ← getBlock start
  let .barrierHold next := arm.term | throw "missing armed wait"
  let check ← getBlock next
  let .branchRel _ good _ := check.term | throw "missing command check"
  let dispatch ← getBlock good
  let .indexedAbs _ base count := dispatch.term | throw "missing dispatch"
  unless slot < count do throw "command outside dispatch"
  let mut pc := base+slot
  let mut prefixCost := cost check + cost dispatch
  let mut reentry := cost arm
  let mut called := false
  for _ in [:obj.blocks.size] do
    if pc == start then break
    let b ← getBlock pc
    match b.term with
    | .call _ ret =>
      unless !called && b.body.isEmpty do throw "unexpected receiver call"
      let post ← getBlock ret
      unless cost b + codeCycles post.body == Entry.LocalCall.completion 0 0 0 &&
          post.body.all (fun i => i == .nop .next || i == .nop .pause) do
        throw "changed receiver calling convention"
      called := true
      -- Only the outgoing transfer is outside the CALL summary.
      reentry := reentry + termCycles post.term true
      match post.term with
      | .jumpAbs dest | .jumpRel dest | .fallthrough dest => pc := dest
      | _ => throw "invalid receiver continuation"
    | .jumpAbs dest | .jumpRel dest | .fallthrough dest =>
      if called then reentry := reentry + cost b
      else prefixCost := prefixCost + cost b
      pc := dest
    | _ => throw "invalid receiver path"
  unless called && pc == start do throw "receiver did not rearm"
  let call : Scheduling.CallTiming :=
    {origin := prefixCost + t.origin, duration := t.duration, completion := prefixCost + t.completion}
  unless call == expected.call && reentry == expected.reentry && t.counterSetup == expected.phase do
    throw "linked receiver timing mismatch"
  return expected

def FunctionTable.compile (t : FunctionTable r) (cfg : ReceiverConfig r) :
    Except String (Receiver r) := do
  Memory.checkLayout cfg.placements []
  unless cfg.placements.all (·.obj.owner == t.link.target) do throw "foreign receiver memory"
  let i := t.link.target
  let kind := r.boards[i].kind
  let ((start,calls),obj) ← prepare t cfg
  let some (sym,words) := linkProgram obj.blocks | throw "receiver link failed"
  let image ← obj.finish kind true sym words
  let times ← calls.mapIdxM (checkService obj start)
  let some pc := sym.entryPc[start+1]? | throw "missing receiver resume PC"
  let entry : Entry.Compiled r :=
    ⟨image,⟨.dynamic,false,true⟩,[],i,cfg.placements,[],[]⟩
  return ⟨t,entry,times,pc⟩

end CatSeq.DeploymentPlan
