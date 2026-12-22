import CatSeq.Semantics.Pins
import RTMQ.Analysis.Projection
import RTMQ.Replay.ImageReplay

namespace CatSeq.Observation
open RTMQ.IR RTMQ.Spec RTMQ.Lowering

/-- A logical pin command projected to an absolute machine clock using a
    supplied epoch origin. Negative times must be compensated explicitly. -/
structure PinWrite where
  tick : Nat
  pin : Fin 32
  high : Bool
  deriving DecidableEq, Repr

private def insertPin (p : PinWrite) : List PinWrite → List PinWrite
  | [] => [p]
  | x :: xs => if p.tick ≤ x.tick then p :: x :: xs else x :: insertPin p xs

def issueTick (origin : Nat) (time lead : Duration) (delay : Nat) : Int :=
  (origin : Int) + time.cycles - lead.cycles - delay

theorem issueTick_correct (origin : Nat) (time lead : Duration) (delay : Nat) :
    issueTick origin time lead delay + delay + lead.cycles = (origin : Int) + time.cycles := by
  simp [issueTick]

def masterWrites (i : BoardId r) (origin : Nat) (p : ProgramM r α) :
    Except String (Duration × List PinWrite) := do
  let (cursor,commands) ← pinCommands p
  let mut edits := []
  for ⟨time,ch,high⟩ in commands do
    let .master board _ pin := ch.pin | throw "expected a Master pin"
    unless board == i do throw "unexpected Master board"
    let tick := issueTick origin time ch.lead (r.boards[i].issueDelay pin.val)
    if tick < 0 then throw "pin before epoch entry"
    edits := (⟨tick.toNat,pin,high⟩ : PinWrite) :: edits
  return (cursor, edits.foldl (fun xs x => insertPin x xs) [])

structure Latch where
  level : Word
  seen : Word := 0
  out : List ImageReplay.Event := []

def Latch.apply (s : Latch) (w : PinWrite) : Option Latch := do
  let mut seen := s.seen
  let mut out := s.out
  if let prev :: rest := out then
    guard (prev.cycle ≤ w.tick)
    if prev.cycle == w.tick then out := rest else seen := 0
  let bit : Word := 1 <<< w.pin.val
  guard (seen &&& bit == 0)
  let level := if w.high then s.level ||| bit else s.level &&& ~~~bit
  return ⟨level,seen ||| bit,⟨w.tick,.ttl level⟩ :: out⟩

/-- Independently update individual bits. Group simultaneous edits and
    reject duplicate pins. This oracle never reads an emitted mask. -/
def latchTrace (initial : Word) (writes : List PinWrite) : Option (List ImageReplay.Event) := do
  let final ← writes.foldlM Latch.apply {level := initial}
  return final.out.reverse

end CatSeq.Observation
