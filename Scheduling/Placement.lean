import Scheduling.Atomic

namespace Scheduling

inductive Failure where
  | malformed
  | rejected
  | searchExhausted
  deriving Repr, DecidableEq

namespace Placement

/-- Stable least-slack list placement. A beam of one is greedy. Extra
states keep alternatives at the edges of free intervals. -/
structure Strategy where
  direction : Direction := .early
  alternatives : Nat := 0

/-- Signed throughout propagation so an impossible upper bound cannot
silently saturate to zero. All references were checked by wellFormed. -/
private abbrev Windows := Array (Int × Int)

private def narrow (ws : Windows) (i : Nat) (lo hi : Int) : Windows :=
  ws.modify i fun (a,b) => (max a lo,min b hi)

/-- Propagate a.offset + start[a] + gap ≤ b.offset + start[b] both ways. -/
private def constrain (ws : Windows) (a b : Point) (gap : Int) : Windows :=
  let (lo,hi) := ws[a.op]!
  let (l,h) := ws[b.op]!
  let delta := a.offset + gap - b.offset
  let ws := narrow ws a.op (-a.offset) (min hi (h - delta))
  narrow ws b.op (max l (lo + delta)) h

private def propagate (p : Problem ρ) (ws : Windows) : Option Windows := do
  let mut current := ws
  for _ in [:ws.size] do
    let mut next := current
    for d in p.dependencies do
      next := constrain next d.src d.dst 0
    for c in p.claims do
      next := constrain next c.acquire c.release 1
    if next == current then break
    current := next
  guard (current.all fun (a,b) => a ≤ b)
  return current

private def fixed (ws : Windows) (i : Nat) : Bool :=
  ws[i]!.1 == ws[i]!.2

private def time (ws : Windows) (p : Point) : Int :=
  ws[p.op]!.1 + p.offset

private def calendar (p : Problem ρ) (ws : Windows) : List (Claim ρ) :=
  p.claims.filter fun c => fixed ws c.acquire.op && fixed ws c.release.op

private def fits [DecidableEq ρ] (ws : Windows) : List (Claim ρ) → Bool
  | [] => true
  | a :: rest =>
    rest.all (fun b => decide (a.resource ≠ b.resource) ||
      time ws a.release ≤ time ws b.acquire ||
      time ws b.release ≤ time ws a.acquire) && fits ws rest

/-- Candidate changes occur at window endpoints and exact resource
boundaries. Both sides matter when a future operation needs the first hole. -/
private def candidates [DecidableEq ρ] (p : Problem ρ) (ws : Windows) (i : Nat)
    (dir : Direction) : List Int := Id.run do
  let (lo,hi) := ws[i]!
  let busy := calendar p ws
  let mut times := [lo,hi]
  for c in p.claims do
    if c.acquire.op != i && c.release.op != i then continue
    for b in busy do
      if c.resource ≠ b.resource then continue
      let after := time ws b.release - c.acquire.offset
      let prior := time ws b.acquire - c.release.offset
      if c.acquire.op == i && lo < after && after < hi then times := after :: times
      if c.release.op == i && lo < prior && prior < hi then times := prior :: times
  let sorted := times.mergeSort
  return (if dir == .early then sorted else sorted.reverse).eraseDups

private def extendBeam [DecidableEq ρ] (p : Problem ρ) (strategy : Strategy)
    (beam : Array Windows) (i : Nat) : Array Windows := Id.run do
  let mut out := #[]
  for ws in beam do
    if fixed ws i then
      out := out.push ws
    else
      for t in candidates p ws i strategy.direction do
        if let some next := propagate p (ws.set! i (t,t)) then
          if fits next (calendar p next) then out := out.push next
        if out.size > strategy.alternatives then return out
    if out.size > strategy.alternatives then break
  return out

private def search [DecidableEq ρ] (p : Problem ρ) (strategy : Strategy) :
    Except Failure Solution := do
  let mut ws : Windows := p.operations.map fun w => (w.earliest,w.latest)
  for b in p.bounds do
    ws := narrow ws b.point.op (b.window.earliest - b.point.offset)
      (b.window.latest - b.point.offset)
  let some initial := propagate p ws | throw .searchExhausted
  unless fits initial (calendar p initial) do throw .searchExhausted
  let mut beam := #[initial]
  let slack (i : Nat) := initial[i]!.2 - initial[i]!.1
  for i in (List.range ws.size).mergeSort (fun a b => slack a ≤ slack b) do
    if fixed initial i then continue
    beam := extendBeam p strategy beam i
    if beam.isEmpty then throw .searchExhausted
  let some best := beam[0]? | throw .searchExhausted
  return ⟨best.map fun w => w.1.toNat⟩

/-- Admission for arbitrary candidate generators. Only the executable
search and the decision remain after proof erasure. -/
def checked [DecidableEq ρ] (p : Problem ρ) (propose : Unit → Except Failure Solution) :
    Except Failure (Certified p) := do
  unless p.wellFormed do throw .malformed
  let s ← propose ()
  if h : feasible p s then return ⟨s,feasible_sound h⟩
  throw .rejected

def solve [DecidableEq ρ] (p : Problem ρ) (strategy : Strategy := {}) :
    Except Failure (Certified p) :=
  checked p fun _ => search p strategy

end Placement
end Scheduling
