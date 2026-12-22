import CatSeq.Artifact
import Conversion.CatSeqToRTMQ.Indexed.MasterPulse

namespace CatSeq.Source.MasterPulse
open RTMQ.IR
variable {r : Rig}

/-- One canonical record per closed specialization. The profile fixes the
signature, edge values, frame, state requirements and resource rules.
Both calibration components belong to the specialization. -/
def record (p : MasterPulse r) : String :=
  let b := r.boards[p.board]
  String.intercalate "|" ["IC1", "master-pulse()", p.symbol.toString, toString p.board.val,
    toString p.pin.val, toString p.width, toString p.origin, toString p.completion,
    toString b.trigSkew, toString (b.outputDelay p.pin.val)]

/-- Hash a canonical sequence of Unicode scalar values as big-endian words.
This identifies a public contract, never an executable. -/
def contractId (p : MasterPulse r) : String :=
  Artifact.sha256Hex (p.record.toList.toArray.map fun c => BitVec.ofNat 32 c.toNat)

private def numeral (s : String) : Except String Nat :=
  match s.toNat? with
  | none => .error "expected natural number"
  | some n => .ok n

private def index (size : Nat) (s : String) : Except String (Fin size) := do
  let n ← numeral s
  if h : n < size then return ⟨n,h⟩
  throw "board or pin out of bounds"

/-- Check before narrowing a board or pin to Fin. Canonical re-encoding
also checks calibration, the spelling of numbers and qualified names. -/
def decode (r : Rig) (line : String) : Except String (MasterPulse r) := do
  let ["IC1","master-pulse()",name,i,k,w,t,n,_,_] := line.splitOn "|"
    | throw "unknown ABI revision, signature or record format"
  let symbol := name.toName
  unless validExport symbol do
    throw "expected qualified name"
  let board ← index r.boards.size i
  let pin ← index 32 k
  if h : r.boards[board].kind = .master then
    let p : MasterPulse r := ⟨symbol,board,h,pin,← numeral t,← numeral w,← numeral n⟩
    unless p.record == line && p.calibrated do throw "invalid timing or incompatible profile"
    return p
  throw "requires Master"

def sameSpecialization (p q : MasterPulse r) : Bool :=
  p.symbol == q.symbol && p.board == q.board && p.pin == q.pin && p.width == q.width

/-- Resolve only an exact public identity. Different captured pins or
widths can legitimately share the qualified definition name. -/
def resolve (r : Rig) (records : List String) (symbol : Lean.Name) (id : String) :
    Except String (MasterPulse r) := do
  let mut seen : List (MasterPulse r) := []
  for line in records do
    let p ← decode r line
    if seen.any p.sameSpecialization then throw "duplicate or ambiguous export"
    seen := p :: seen
  let [p] := seen.filter (fun q => q.symbol == symbol && q.contractId == id)
    | throw "missing, stale or ambiguous import"
  return p

end CatSeq.Source.MasterPulse
