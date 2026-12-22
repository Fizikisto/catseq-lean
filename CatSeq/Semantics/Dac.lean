import CatSeq.Semantics.Pins

namespace CatSeq.Observation
open RTMQ.IR Source Template
variable {r : Rig}

/-- The modeled output is the latched code, not the SPI input register. -/
structure DacWrite (r : Rig) where
  board : BoardId r
  lane : Fin 16
  tick : Int
  code : BitVec 20
  deriving DecidableEq

/-- A stable next-generation frame and an edge cannot both win.
Arrival ordering and alignment belong to the delivery contract. -/
inductive SelectionResult where
  | edge | message | conflict
  deriving DecidableEq

def selectResult (edge : Bool) (generation : BitVec 32) (message : Option (BitVec 32)) :
    Option SelectionResult :=
  match edge,message with
  | false,none => none
  | true,none => some .edge
  | false,some next => some (if next == generation + 1 then .message else .conflict)
  | true,some _ => some .conflict

private def straight : Block r Γ E → Bool
  | .wait _ | .emit (.commitDA8 _) => true
  | .seq x y => straight x && straight y
  | .located _ x | .stage _ x => straight x
  | _ => false

/-- Interpret a rigid continuation from the cut. One literal lane per
commit avoids any assumption about inter-bank ordering or skew. -/
def dacWrites (p : ProgramM r Unit) (origin : Nat) : Option (List (DacWrite r)) := do
  let (_,src) ← p.run.toOption
  guard (straight src)
  let b ← (Schema.empty.bind []).toOption
  let ref := src.reference b 0 0
  ref.events.mapM fun (e,t) => do
    let .commitDA8 [(out,.lit v)] := e | none
    guard (0 ≤ t.cycles)
    return ⟨out.board,out.lane,origin + t.cycles,v⟩

end CatSeq.Observation
