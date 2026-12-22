/-! A finite problem in one static epoch. The conversion assigns dense
operation indices and supplies its own type of exclusive resource. -/
namespace Scheduling

/-- Inclusive bounds in ticks from the epoch origin. -/
structure Window where
  earliest : Nat
  latest : Nat
  deriving Repr, DecidableEq

def Window.exact (tick : Nat) : Window := ⟨tick,tick⟩

/-- Name a point relative to an operation's anchor, e.g. sample or ready.
Keep negative offsets signed even when resolving against a concrete start. -/
structure Point where
  op : Nat
  offset : Int := 0
  deriving Repr, DecidableEq

structure Bound where
  point : Point
  window : Window
  deriving Repr

/-- The source point must occur at or before the destination point. -/
structure Dependency where
  src : Point
  dst : Point
  deriving Repr

/-- Exclusive half-open interval [acquire, release). Endpoints may refer
to different operations, e.g. a value held until a later commit. -/
structure Claim (ρ : Type) where
  resource : ρ
  acquire : Point
  release : Point
  deriving Repr

structure Problem (ρ : Type) where
  operations : Array Window
  bounds : List Bound := []
  dependencies : List Dependency := []
  claims : List (Claim ρ) := []
  deriving Repr

/-- One anchor per operation, in the original order. A candidate supplies
no resources, dependencies or timing constraints. -/
structure Solution where
  starts : Array Nat
  deriving Repr, DecidableEq

def Solution.time? (s : Solution) (p : Point) : Option Int :=
  s.starts[p.op]?.map fun t => (t : Int) + p.offset

/-- Check references and local interval syntax. Contradictions between
well-formed constraints are a separate feasibility question. -/
def Problem.wellFormed (p : Problem ρ) : Bool :=
  let valid (x : Point) := x.op < p.operations.size
  let ordered (w : Window) := w.earliest ≤ w.latest
  p.operations.all (fun w => decide (ordered w)) &&
  p.bounds.all (fun b => decide (valid b.point ∧ ordered b.window)) &&
  p.dependencies.all (fun d => decide (valid d.src ∧ valid d.dst)) &&
  p.claims.all (fun c => decide (valid c.acquire ∧ valid c.release ∧
    (c.acquire.op = c.release.op → c.acquire.offset < c.release.offset)))

end Scheduling
