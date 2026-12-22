import Scheduling.Dialect.Call
import Conversion.CatSeqToRTMQ.Control.Timed
import Conversion.CatSeqToRTMQ.Control.Region

namespace CatSeq.Entry
open Source RTMQ RTMQ.Spec RTMQ.IR RTMQ.Assembly RTMQ.Lowering
variable {r : Rig}

abbrev needs := @ControlIR.userNeeds r (arguments [])

/-- A CALL has its own scope. Entry snapshots cannot leak into its body. -/
def checkLocalReads {region : Region r} (plan : ControlIR.Region needs region)
    (i : BoardId r) : Except String Unit := do
  discard (plan.localReads (checkEntryFlow i) {reads := {owner := some i.val}})

structure Issued extends Scheduling.CallTiming where
  counterSetup : Nat

/-- A timed provider has already been scheduled before its argument and
return copies are attached. Operational frames use the same ControlIR
emitter as the top level, including memory and counted Flex operations. -/
private def bindService (ps : List (Memory.Placement r)) (i : BoardId r) (resolve : Cell r → Code Reg)
    (callee : Callable r params ts) (inputs : Tuple (EntryOperand r) (inputTypes params))
    (outputs : Tuple (EntryOperand r) ts)
    (site : (Invocation.register (Γ := arguments []) callee inputs outputs).Checked) :
    Code (LocalCall.Service r × Wiring r) := do
  let body ← liftM callee.body
  unless (Memory.mailboxes body.region).isEmpty do throw "local CALL cannot own mailboxes"
  let xs ← LocalCall.regs resolve inputs
  let ys ← LocalCall.regs resolve outputs
  let plan ← liftM (body.provider callee.name (some i))
  let (group,cost,setup,lead,wiring,uniform) ← liftM (returningGroup callee.name xs.length fun args => do
    let (out,offset,uniform) ← match plan with
      | .frame grouped uniform => do
        let part := emitRegion (fun _ e _ => nomatch e) (fun e => nomatch e) [] i grouped (ps := params)
        let frame ← part {placements := ps,args}
        pure (← closeSpan frame .drain,0,uniform)
      | .timed segment => do
        let (spent,offset,wires) ← placeSpan i (.returning callee.name segment args)
        pure (({args,spent,history := {wiring := wires}} : Frame r params),offset,true)
    let start := (← get).pending.size
    let values ← (Tuple.fields _ body.outputs).mapM fun ⟨_,x⟩ => operand out x
    return (values.toArray,out.spent + (← costSince start),(out.counterSetup,offset,out.history.wiring,uniform)))
  let frame := LocalCall.RegisterFrame.mk xs ys setup uniform
  return (.bind site group frame cost lead (wiring.toList.map Prod.fst),wiring)

/-- Receiver entry already owns a reserved transfer slot. -/
def issue (ps : List (Memory.Placement r)) (i : BoardId r) (resolve : Cell r → Code Reg)
    (callee : Callable r params ts) (inputs : Tuple (EntryOperand r) (inputTypes params))
    (outputs : Tuple (EntryOperand r) ts) : Code Issued := do
  -- A standalone provider has no enclosing builder invocation.
  let site ← liftM (Invocation.register (Γ := arguments []) callee inputs outputs).bindContract
  let (service,_) ← bindService ps i resolve callee inputs outputs site
  service.emit
  return ⟨service.abi.timing,service.abi.entry.counterSetup⟩

private def serviceFor (i : BoardId r) (s : Frame r) (_ : UserOp r)
    (args : Transport.Registers r) : Code (LocalCall.Service r × Wiring r) :=
  match args with
  | .bind c xs ys site => bindService s.placements i s.resolve c xs ys site

structure Compiled (r : Rig) where
  image : Image
  contract : ControlSummary
  locals : List (Cell r × Reg)
  board : BoardId r
  placements : List (Memory.Placement r)
  mailboxes : List (Inbox r)
  routes : Routes r

/-- Structured control lowers to relocatable blocks. Domain linkage owns
the symbol table, image addresses and machine capacity checks. -/
structure Prepared (r : Rig) where
  object : Assembly.Object
  describe : Image → Compiled r

def prepare {region : Region r} (control : ControlIR.Region needs region)
    (frame : ControlIR.FramePlan region) (i : BoardId r)
    (routes : Routes r := []) (placements : List (Memory.Placement r) := []) :
    Except String (Prepared r) := do
  checkLocalReads control i
  let mail := (Memory.mailboxes region).eraseDups
  Memory.checkLayout placements mail
  let contract ← region.controlSummary checkEffect
  let (exit,obj) ← prepareObject r.boards[i].kind do
    closeSpan (← emitRegion (serviceFor i) id routes i frame {placements, cold := true}) .drain
  return ⟨obj,fun image => ⟨image,contract,exit.locals,i,placements,mail,routes⟩⟩

end CatSeq.Entry
