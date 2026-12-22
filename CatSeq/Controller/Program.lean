import CatSeq.DSL.Entry
import RTMQ.Controller.Protocol

/-! Controller programs use the ordinary source builder, lexical cells and
control regions. Only the installation boundary knows task blocks and registers. -/
namespace CatSeq.ControllerUnit
open Source RTMQ RTMQ.IR RTMQ.Spec RTMQ.Controller
variable {r : Rig}

inductive Message where
  | command | args | decision | receipt | status | state | stop

structure Payload (kind : Message) (α : Type) where
  first : α
  second : α

instance : Mailbox.Codec (Payload k) where
  pack x := (x.first,x.second)
  unpack x := ⟨x.1,x.2⟩
  roundtrip _ := rfl

/-- Installed destinations include the external Host and self. The driver
holds the validated route in a persistent local across iterations. -/
structure BoundOut (r : Rig) (kind : Message) where
  destination : Cell r
  tag : Storage.FrameTag

def inbox (k : Message) (i : BoardId r) (tag : Storage.FrameTag) :
    Mailbox.In r (Payload k) := ⟨⟨i,tag.val⟩⟩

/-- Stop flags and receipts are polled independently of arrival. -/
inductive Field (r : Rig) where
  | stopFlag (box : Mailbox.In r (Payload .stop))
  | token (box : Mailbox.In r (Payload .receipt))
  | elapsed (box : Mailbox.In r (Payload .receipt))

inductive Action (r : Rig) where
  | word (op : LocalOp r)
  | reserve (dst : Cell r)
  | zero (dst : Cell r)
  | send (out : BoundOut r k) (value : Payload k (Cell r))
  | readInto (box : Mailbox.In r (Payload k)) (dst : Payload k (Cell r))
  | bindField (field : Field r) (handle : Cell r)
  | poll (handle dst : Cell r)
  | observe (field : Field r) (dst : Cell r)
  | release (op : Cell r)
  | runProgram
  | record (serial op status result first last : Cell r) (clocks : List (Cell r))
  | bootReceiver
  | receiveCommand (opcode : Cell r)
  | runReceiver (opcode : Cell r)
  | restartPoint
  | warmPark (running : Cell r)

abbrev CommandM (r : Rig) := Build r (arguments []) (Action r)

def action (op : Action r) : CommandM r Unit := Build.add (.emit (.external op 0 {}))

def BoundOut.send (out : BoundOut r k) (value : Payload k (Cell r)) :=
  action (.send out value)

def bindField (i : BoardId r) (name : String) (field : Field r) : CommandM r (Cell r) := do
  let handle := Cell.mk i name
  action (.bindField field handle)
  return handle

def localWord (i : BoardId r) (name : String) (value : Nat := 0) : CommandM r (Cell r) := do
  unless value < 2^32 do Build.fail "Controller word overflow"
  let dst := Cell.mk i name
  action (.word (.declare dst (BitVec.ofNat 32 value)))
  return dst

def temporary (i : BoardId r) (name : String) : CommandM r (Cell r) := do
  let dst := Cell.mk i name
  action (.reserve dst)
  return dst

def controllerAddress (i : BoardId r) (abi : Protocol) : CommandM r (Cell r) := do
  if abi.controller != 0 then return ← localWord i "controller" abi.controller.val
  let addr := Cell.mk i "controller"
  action (.zero addr)
  return addr

def calculate (dst : Cell r) (op : AluOp) (a : Cell r) (b : WordInput r) :=
  action (.word (.binary dst op a b))

def whenSet (flag : Cell r) (body : CommandM r Unit) : CommandM r Unit :=
  ifRT (.nonzero flag) body (pure ()) .path

def whileRunning (running flag : Cell r) (body : CommandM r Unit) : CommandM r Unit :=
  Build.whileDo (.nonzero flag) (calculate flag .neq running (.imm 0)) body

/-- The receiver stays armed across commands. A valid dispatch rejoins
this loop after the selected call. Invalid frames take the fault exit. -/
def receiver (i : BoardId r) : CommandM r Unit := do
  action .bootReceiver
  foreverRT do
    let opcode := Cell.mk i "command"
    action (.receiveCommand opcode)
    action (.runReceiver opcode)

end CatSeq.ControllerUnit
