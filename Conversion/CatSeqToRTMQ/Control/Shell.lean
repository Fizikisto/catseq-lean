import CatSeq.Controller.Coordinator
import CatSeq.Controller.Worker
import Conversion.CatSeqToRTMQ.Control.Entry
import RTMQ.Controller.Emission

namespace CatSeq.ControllerUnit
open Source RTMQ RTMQ.IR RTMQ.Spec RTMQ.Assembly RTMQ.Controller
variable {r : Rig}

/-- Only installation supplies the fixed Experiment entry and release sequence. -/
structure Installation where
  enter : Code Unit
  release : Reg → Code Unit
  record : Reg → Reg → Reg → Reg → Reg → Reg → List Reg → Code Unit

structure ReceiverInstallation where
  boot : Code Unit
  receive : Code Reg
  commands : Array (Code Entry.Issued)
  fault : Code Unit

private inductive Environment where
  | primary (installation : Installation)
  | remote (installation : ReceiverInstallation)

structure ReceiverLoop where
  start : Nat
  back : Lowering.RelocTerm
  dispatch : Dispatch Entry.Issued

private structure State (r : Rig) where
  calls : Option (Dispatch Entry.Issued) := none
  receiverLoop : Option ReceiverLoop := none
  frame : Entry.Frame r := {}
  restart : Option Nat := none
  parked : Option Nat := none

private def selectField (i : BoardId r) : Field r → Except String (Storage.FrameTag × Fin 2)
  | .stopFlag box => do return (← box.slot.coherentTag i,1)
  | .token box => do return (← box.slot.coherentTag i,0)
  | .elapsed box => do return (← box.slot.coherentTag i,1)

private def halt : Code Unit := do
  emit [lowRsm 0]
  finish .haltHold

private def lowerAction (i : BoardId r) (env : Environment) (s : State r)
    (op : Action r) : Code (State r) := do
  let getReg := s.frame.resolve
  match op with
  | .word instr => return {s with frame := ← Entry.localOp i s.frame instr}
  | .reserve dst | .zero dst =>
    unless dst.board == i && (s.frame.locals.lookup dst).isNone do throw "invalid Controller local"
    let reg ← if op matches .zero _ then pure 0 else slot
    return {s with frame := {s.frame with locals := (dst,reg) :: s.frame.locals}}
  | .send out value =>
    let (hi,lo) := Mailbox.Codec.pack value
    publish (← getReg out.destination) out.tag (← getReg hi) (← getReg lo)
  | .readInto box dst =>
    let tag ← liftM (box.slot.coherentTag i)
    let (hi,lo) := Mailbox.Codec.pack dst
    readHalf tag 0 (← getReg hi)
    readHalf tag 1 (← getReg lo)
  | .bindField field handle =>
    let (tag,half) ← liftM (selectField i field)
    let addr := Storage.scratchWord tag half
    return {s with frame := ← Entry.localOp i s.frame (.declare handle (BitVec.ofNat 32 addr.val))}
  | .poll handle dst => scratch (← getReg dst) (← getReg handle)
  | .observe field dst =>
    let (tag,half) ← liftM (selectField i field)
    readHalf tag half (← getReg dst)
  | .bootReceiver =>
    let .remote cfg := env | throw "receiver boot outside receiver"
    cfg.boot
  | .receiveCommand dst =>
    let .remote cfg := env | throw "command input outside receiver"
    let opcode ← cfg.receive
    return {s with frame := {s.frame with locals := (dst,opcode) :: s.frame.locals}}
  | .runReceiver dst =>
    let .remote cfg := env | throw "dispatch outside receiver"
    let calls ← dispatchMap (← getReg dst) cfg.commands (cfg.fault *> halt)
    return {s with calls := some calls}
  | .release opcode =>
    let .primary env := env | throw "release outside primary"
    env.release (← getReg opcode)
  | .runProgram =>
    let .primary env := env | throw "program outside primary"
    env.enter
  | .record serial opcode status result first last clocks =>
    let .primary env := env | throw "task outside primary"
    env.record (← getReg serial) (← getReg opcode) (← getReg status) (← getReg result)
      (← getReg first) (← getReg last) (← clocks.mapM getReg)
  | .restartPoint => return {s with restart := some (← mark)}
  | .warmPark running =>
    let some restart := s.restart | throw "missing Controller restart point"
    let resume := (← here)+1
    warmPark restart (← getReg running)
    return {s with parked := some resume}
  return s

/-- The resident ABI admits only comparison masks, untimed alternatives
and a single publication under an armed mailbox. Clocked operations are
compiled as services. Their code and costs enter through the installation. -/
private def emitter (i : BoardId r) (env : Environment) :
    ControlIR.Emitter r (arguments []) (Action r) (State r) where
  enter := fun _ s => pure s
  flush := pure
  monitor := fun box body sendCode s => do
    unless body matches .emit (.external (.send ..) 0 _) do throw "invalid armed preparation"
    withMonitor (← liftM (box.coherentTag i)) (sendCode s)
  leaf := fun op s => do
    match op with
    | .wait t =>
      unless t.lower == 0 && t.upper == 0 do throw "unexpected timed Controller operation"
    | .emit (.external effect 0 _) => return ← lowerAction i env s effect
    | .emit (.sync cut) => discard (Entry.boundary i s.frame cut)
    | .emit .halt => halt
    | _ => throw "unsupported Controller operation"
    return s
  branch := fun policy test _ no yesCode _ s _ => do
    let .nonzero flag := test | throw "expected comparison mask"
    let .wait t := no | throw "unexpected Controller alternative"
    unless policy == .path && t.lower == 0 && t.upper == 0 do throw "timed Controller alternative"
    whenMask (← s.frame.resolve flag) do discard (yesCode s)
    return s
  iterate := fun kind period setup _ setupCode bodyCode s _ => do
    unless period.isNone do throw "unexpected Controller period"
    match kind with
    | .forever =>
      let .wait t := setup | throw "unexpected Controller loop setup"
      unless t.lower == 0 && t.upper == 0 do throw "timed Controller loop setup"
      let (start,back,next) ← repeatBody (bodyCode s)
      let some calls := next.calls | throw "missing receiver dispatch"
      return {next with receiverLoop := some ⟨start,back,calls⟩}
    | .whileTrue (.nonzero flag) =>
      loopWhile (do
        discard (setupCode s)
        s.frame.resolve flag) do discard (bodyCode s)
      return s
    | _ => throw "unsupported Controller loop"
  select := fun _ _ _ _ _ _ => throw "unsupported Controller selection"

inductive Role where
  | worker (peer : Peer)
  | coordinator (peers : List Peer) (host : Word)

inductive Shell where
  | primary (abi : Protocol) (role : Role) (env : Installation)
  | receiver (env : ReceiverInstallation)

def Shell.Evidence : Shell → Type
  | .primary .. => Unit
  | .receiver .. => ReceiverLoop

private def complete (s : State r) (obj : Assembly.Object) :
    (shell : Shell) → Except String (shell.Evidence × Assembly.Object)
  | .receiver .. => do
    let some loopInfo := s.receiverLoop | throw "missing receiver loop"
    return (loopInfo,obj)
  | .primary .. => do
    let some pc := s.parked | throw "missing warm park"
    return ((),{obj with entries := ("Controller.warmResume",pc) :: obj.entries})

/-- All roles use the same checked region and object assembler. Evidence
is role-specific so a receiver cannot lose its rearm witness. -/
def compile (i : BoardId r) (shell : Shell) :
    Except String (shell.Evidence × Assembly.Object) := do
  let (program,env) : CommandM r Unit × Environment := match shell with
    | .primary abi (.worker peer) env => (worker i abi peer,.primary env)
    | .primary abi (.coordinator peers host) env => (coordinator i abi peers host,.primary env)
    | .receiver env => (receiver i,.remote env)
  let (_,block) ← @Build.run _ _ _ _ program .shell
  let control ← ControlIR.prepare (fun _ => {localState := true}) block
  let (s,obj) ← prepareObject r.boards[i].kind ((emitter i env).assemble control.shell {})
  complete s obj shell

end CatSeq.ControllerUnit
