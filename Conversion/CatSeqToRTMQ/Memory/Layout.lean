import CatSeq.Dialect.Seq.Block
import RTMQ.Contracts.Layout

namespace CatSeq.Source.Memory
open RTMQ RTMQ.IR RTMQ.Spec

inductive Location where
  | dch (byteOffset : Nat)
  | scp (firstFrame : Nat)
  deriving DecidableEq, Repr

structure Placement (r : Rig) where
  obj : Object r
  location : Location
  deriving DecidableEq

def Placement.reserve (p : Placement r) : Except String (BoardId r × Storage.Allocation) := do
  match p.location with
  | .dch a => return (p.obj.owner,.data a p.obj.size)
  | .scp t =>
    unless p.obj.life == .input do throw "SCP buffers require stable inputs"
    return (p.obj.owner,.input t ((p.obj.size+1)/2))

def checkLayout (ps : List (Placement r)) (mail : List (Inbox r)) : Except String Unit := do
  unless (ps.map fun p => (p.obj.owner,p.obj.id)).Nodup do throw "duplicate buffer identity"
  Storage.checkLayout ((← ps.mapM Placement.reserve) ++
    mail.eraseDups.map fun box => (box.owner,.mailbox box.id))

def resolve (ps : List (Placement r)) (i : BoardId r) (obj : Object r) : Except String Location := do
  unless i == obj.owner do throw "remote buffer"
  let some p := ps.find? (·.obj == obj) | throw "missing or incompatible buffer declaration"
  return p.location

/-- DCH addresses count bytes. SCP reads count half frames. Resolve a
    fixed index here and retain the bounded counter for a runtime access. -/
inductive Address (r : Rig) where
  | dch (base : Nat) (counter : Option (Counter r))
  | scp (base : Nat) (counter : Option (Counter r))
  deriving DecidableEq

def address (ps : List (Placement r)) (i : BoardId r) (obj : Object r) (idx : Index r) :
    Except String (Address r) := do
  match ← resolve ps i obj, idx with
  | .dch b, .fixed j => return .dch (b + 4*j) none
  | .dch b, .current c => return .dch b (some c)
  | .scp f, .fixed j => return .scp (2*f + j) none
  | .scp f, .current c => return .scp (2*f) (some c)

def encodeElement : (e : Element) → e.ty.Value → Word
  | .word, x => x
  | .index, x => x.toBitVec
  | .dac, x => x.zeroExtend 32

def mailboxes : Block r Γ E → List (Inbox r)
  | .select s a b c => s.inbox :: (mailboxes a ++ mailboxes b ++ mailboxes c)
  | .seq a b | .choice _ _ a b | .loop _ _ a b | .par a b => mailboxes a ++ mailboxes b
  | .stage _ b | .atTime _ b | .located _ b | .offset _ _ b => mailboxes b
  | .emit (.receive box ..) | .emit (.publish _ box ..) | .emit (.arm box)
  | .emit (.sync (.message box)) => [box]
  | _ => []

end CatSeq.Source.Memory
