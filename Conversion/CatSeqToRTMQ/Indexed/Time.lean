import Conversion.CatSeqToRTMQ.Indexed.State
import CatSeq.DSL.MonadProgram.Basic

namespace CatSeq.CompileM
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

def require (condition : Bool) (message : String) : CompileM rig Unit :=
  if condition then pure () else throw message

def currentAnchor : CompileM rig Anchor := return (← get).cursor

def Core.wait (d : Duration) : CompileM rig Unit := do
  require (0 ≤ d.cycles) "negative wait duration"
  modify fun s => {s with cursor := ⟨s.cursor.b + d.cycles⟩, cursorLabel := s.label}

def positiveWidth (d : Duration) : CompileM rig Unit :=
  require (0 < d.cycles) "pulse or ramp duration must be positive"

def withLabel (name : String) (act : CompileM rig α) : CompileM rig α := fun s => do
  let tag := s!"[{name} @ cursor={s.cursor.b}] "
  let (x, t) ← (act {s with label := s.label ++ tag, stageOrigin := s.cursor}).mapError (tag ++ ·)
  let origin := if s.epoch == t.epoch then s.stageOrigin else {}
  return (x, {t with label := s.label, stageOrigin := origin})

/-- A signed shift of the current affine anchor. Only the local timing scope
    is restored on exit, so scheduled operations and their effects survive. -/
def Core.offset (δ : Duration) (act : CompileM rig α) : CompileM rig α := fun s => do
  let (x, t) ← act {s with cursor := ⟨s.cursor.b + δ.cycles⟩, rigid := true, pinned := true}
  return (x, {t with cursor := s.cursor, cursorLabel := s.cursorLabel, rigid := s.rigid, pinned := s.pinned})

def Core.withOffset (δ : Except String Duration) (act : CompileM rig α) : CompileM rig α :=
  match δ with
  | .ok t => Core.offset t act
  | .error e => throw e

def Core.withLead (d : Duration) (act : CompileM rig α) : CompileM rig α :=
  Core.withOffset (MonadProgram.leadOffset d) act

def Core.atTime (t : Duration) (body : CompileM rig α) : CompileM rig α := do
  let origin := (← get).stageOrigin
  let target := {origin with b := origin.b + t.cycles}
  require (0 ≤ t.cycles && Anchor.before (← currentAnchor) target)
    "stage timeline overrun: cursor is past target anchor"
  let pinned := (← get).pinned
  modify fun s => {s with cursor := target, cursorLabel := s.label, pinned := true}
  let x ← body
  modify fun s => {s with pinned}
  return x

end CatSeq.CompileM
