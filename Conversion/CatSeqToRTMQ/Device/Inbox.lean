import CatSeq.Dialect.Time
import CatSeq.Dialect.Control.Flow
import CatSeq.Dialect.Device.Inbox
import RTMQ.Contracts.Layout

namespace CatSeq.Source
open RTMQ RTMQ.IR

def EventSource.owner : EventSource r → BoardId r
  | .trigger pin _ | .edge pin .. => pin.board
  | .message box => box.owner

def EventSource.checkOwner (cut : EventSource r) (i : BoardId r) : Except String Unit := do
  unless i == cut.owner do throw "event belongs to another board"
  if cut matches .trigger .. then
    unless r.boards[i].kind = .master do throw "trigger requires local Master"

theorem EventSource.owner_eq {cut : EventSource r} {i : BoardId r}
    (ok : cut.checkOwner i = .ok ()) : i = cut.owner := by
  apply Decidable.byContradiction
  intro h
  simp [checkOwner, h, bind, Except.bind, throw, MonadExcept.throw] at ok

/-- Default layout preserves the slot number. Validate before narrowing. -/
def Inbox.localTag (box : Inbox r) (i : BoardId r) : Except String Storage.FrameTag := do
  unless i == box.owner do throw "remote message wait"
  if h : box.id < Storage.frames r.boards[i].kind then
    have bound : Storage.frames r.boards[i].kind ≤ Storage.frameCount := by
      cases r.boards[i].kind <;> simp [Storage.frames, Storage.frameCount, Spec.Flex.scratchFrames]
    return ⟨box.id, Nat.lt_of_lt_of_le h bound⟩
  throw "message slot exceeds local capacity"

def Inbox.coherentTag (box : Inbox r) (i : BoardId r) : Except String Storage.FrameTag := do
  if let .flex _ := r.boards[i].kind then throw "Flex requires local message lowering"
  box.localTag i

def TriggerStart.resolve (start : TriggerStart) (s : Template.Schema) (release : Option Nat) :
    Except String (Option (Template.Time s × Nat)) := do
  let latency := release.elim (Except.error "startAfter requires known input release latency") Except.ok
  match start with
  | .asap => return none
  | .after d => return some (.fixed d,← latency)
  | .parameter name => return some (← s.duration name,← latency)

/-- Coherent epochs can wait only on a coordinator input or a data frame.
A GPIO edge with a FIFO belongs to the local protocol. -/
inductive CoherentWait where
  | trigger (cfg : TriggerConfig) (start : TriggerStart) (release : Option Nat)
  | message (tag : Storage.FrameTag)

def EventSource.coherent (cut : EventSource r) (leader : BoardId r) :
    Except String CoherentWait := do
  match cut with
  | .edge .. => throw "GPIO edge requires local entry"
  | .trigger pin start =>
    cut.checkOwner leader
    return .trigger pin.config start pin.release
  | .message box => return .message (← box.coherentTag leader)

/-- Unicast data on channel zero. Exclude the current-node wildcard. -/
abbrev Routes (r : Rig) := List (BoardId r × Fin 65535)

def Inbox.destination (box : Inbox r) (routes : Routes r) (sender : BoardId r) :
    Except String (Nat × Storage.FrameTag) := do
  unless (routes.map Prod.fst).Nodup && (routes.map Prod.snd).Nodup do throw "ambiguous routes"
  if sender == box.owner then throw "local loopback unsupported"
  let some node := routes.lookup box.owner | throw "unbound message destination"
  return (node.val, ← box.localTag box.owner)

end CatSeq.Source
