import CatSeq.Dialect.Control.Flow
import CatSeq.Dialect.Time
import CatSeq.Dialect.Device.Operation

/-! Structured source regions. This source IR keeps stage origins and cursor
movements symbolic. Only compilation inspects ranges and compares branches.
Trace order is source order, including the left arm before the right arm. -/
namespace CatSeq.Source
open RTMQ.IR Template

variable {Γ : Scope} {r : Rig} {E : Type}

/-- Logical resources. Port bandwidth and calibrated issue times are
checked after placement, even for disjoint accesses. -/
inductive Resource (r : Rig) where
  | wire (endpoint : WireEndpoint r)
  | da8 (out : DA8Out r)
  | buffer (owner : BoardId r) (id : Nat)
  | mailbox (owner : BoardId r) (id : Nat)
  | cell (localVar : Cell r)
  | monitor (owner : BoardId r)
  deriving DecidableEq

inductive Extent where
  | all
  | range (first : Nat) (additional : Nat := 0)
  deriving DecidableEq

inductive AccessMode where
  | read | write | exclusive
  deriving DecidableEq

structure Effect (r : Rig) where
  resource : Resource r
  mode : AccessMode
  extent : Extent := .all

  deriving DecidableEq

/-- Collect every potential execution site before projection. Keep raw
    snapshot owners until checked against the rig, never wrap a Nat into Fin.
    The target of a publish is a delivery dependency, not an execution site. -/
structure ExecutionUse (r : Rig) where
  boards : List Nat := []
  deliveries : List (BoardId r) := []
  effects : List (Effect r) := []
  deriving DecidableEq

/-- Version one is a closed () → () leaf with one Master output, no data accesses
and no frame allocation. The qualified export and the captured pin and duration
identify the specialization. All offsets use the local cycle grid. -/
structure MasterPulse (r : Rig) where
  symbol : Lean.Name
  board : BoardId r
  master : r.boards[board].kind = .master
  pin : Fin 32
  origin : Int
  width : Nat
  completion : Nat
  deriving DecidableEq

namespace MasterPulse
variable {r : Rig} (p : MasterPulse r)

def use : ExecutionUse r :=
  {boards := [p.board.val], effects := [⟨.wire (.output p.board p.pin.val),.write,.all⟩]}

end MasterPulse

structure Span where
  file : String
  startPos : Nat
  endPos : Nat
  deriving DecidableEq

def Span.context (p : Span) (msg : String) := s!"{p.file}:{p.startPos}-{p.endPos}: {msg}"

inductive Event (r : Rig) (Γ : Scope) (E : Type := Empty) where
  | memory (op : Memory.Op r Γ)
  | widthCall (profile : MasterPulse r) (domain : Field) (width : Time Γ.schema) (reentry : Nat)
  | external (effect : E) (duration : Duration) (usage : ExecutionUse r)
  | receive (box : Inbox r) (half : Fin 2) (id : ResultId .word)
  | publish (sender : BoardId r) (box : Inbox r) (hi lo : Expr Γ .word)
  | arm (inbox : Inbox r)
  | sync (cut : EventSource r)
  | loadDA8 (out : DA8Out r) (data : Expr Γ .dac)
  | commitDA8 (writes : List (DA8Out r × Expr Γ .dac))
  | device (op : Op r (Expr Γ))
  | stamp (name : String)
  | branch (test : Condition r Γ)
  | selectStart (sources : Selection r)
  | dynamicBranch (test : Condition r Γ)
  | loopStart (kind : Iteration r Γ)
  | loopEnd
  | halt
  | alternate
  | join
  deriving DecidableEq

def Event.edge (c : TtlOut r) (high : Bool) : Event r Γ E := .device (.ttl c (.lit high))

structure Trace (r : Rig) (Γ : Scope) (α : Type) (E : Type := Empty) where
  cursor : α
  events : List (Event r Γ E × α) := []

def Trace.eval (t : Trace r Γ (Time Γ.schema) E) (b : Binding Γ.schema) : Trace r Γ Duration E :=
  ⟨t.cursor.eval b, t.events.map fun (e, atTick) => (e, atTick.eval b)⟩

inductive Block (r : Rig) (Γ : Scope) (E : Type := Empty) where
  | wait (dt : Time Γ.schema)
  | emit (event : Event r Γ E)
  | pulse (ch : TtlOut r) (width : Time Γ.schema)
  | seq (first second : Block r Γ E)
  | located (span : Span) (body : Block r Γ E)
  | stage (name : String) (body : Block r Γ E)
  | atTime (dt : Time Γ.schema) (body : Block r Γ E)
  | offset (early : Bool) (dt : Time Γ.schema) (body : Block r Γ E)
  | par (left right : Block r Γ E)
  | loop (kind : Iteration r Γ) (period : Option Duration) (prepare body : Block r Γ E)
  | select (sources : Selection r) (edge message conflict : Block r Γ E)
  | choice (policy : JoinPolicy) (test : Condition r Γ) (yes no : Block r Γ E)
  deriving DecidableEq

namespace Block

def lead (dt : Time Γ.schema) (body : Block r Γ E) := offset true dt body
def lag (dt : Time Γ.schema) (body : Block r Γ E) := offset false dt body

end Block
end CatSeq.Source
