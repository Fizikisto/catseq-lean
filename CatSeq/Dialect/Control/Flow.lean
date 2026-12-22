import CatSeq.Dialect.Device.Inbox
import CatSeq.Dialect.Memory.Buffer
import CatSeq.Dialect.Device.Channel
import CatSeq.Dialect.Param.Cell

namespace CatSeq.Source
open RTMQ.IR

/-- An explicit origin belongs to one cut, never to the input wiring. -/
inductive TriggerStart where
  | asap
  | after (offset : Duration)
  | parameter (name : String)
  deriving DecidableEq

inductive EventSource (r : Rig) where
  | trigger (input : TrigIn r) (start : TriggerStart := .asap)
  | edge (input : TrigIn r) (rising : Bool) (stamp : Option (Cell r))
  | message (inbox : Inbox r)
  deriving DecidableEq

/-- One GPIO edge or one sequenced input frame. The high payload word
advances by one modulo 2^32. Only an accepted message updates generation. -/
structure Selection (r : Rig) where
  pin : TrigIn r
  rising : Bool
  inbox : Inbox r
  generation : Cell r
  deriving DecidableEq

inductive Condition (r : Rig) (Γ : Scope) where
  | flag (x : Expr Γ .bit)
  | gpio (board : BoardId r)
  | nonzero (src : Cell r)
  deriving DecidableEq

/-- A fixed join pads returning paths. A path join resumes on the taken arm. -/
inductive JoinPolicy
  | fixed
  | path
  deriving DecidableEq

/-- Count controls repetitions. A period is a separate constraint on the body. -/
inductive Iteration (r : Rig) (Γ : Scope)
  | counted (count : Nat)
  | indexed (counter : Memory.Counter r)
  | whileTrue (test : Condition r Γ)
  | forever
  deriving DecidableEq

def Iteration.count? : Iteration r Γ → Option Nat
  | .counted n | .indexed ⟨_,_,n⟩ => some n
  | _ => none

end CatSeq.Source
