import CatSeq.Dialect.Param.Identity

namespace CatSeq.Source

/-- Definitions visible at a source point. Fix the owner for a local entry. An occurrence
inside a fork, choice or loop cannot define a value in the parent scope. -/
structure ReadScope where
  owner : Option Nat := none
  visible : List ReadKey := []

namespace ReadScope

def localTo (s : ReadScope) (board : Nat) : Except String Unit := do
  if let some i := s.owner then
    unless board == i do throw "remote operation in local dataflow"

def define (s : ReadScope) (ty : Ty) (owner serial : Nat) : Except String ReadScope := do
  s.localTo owner
  let key := ReadKey.mk ty owner serial
  if s.visible.contains key then throw "duplicate local definition"
  return {s with visible := key :: s.visible}

def useKey (s : ReadScope) (key : ReadKey) : Except String Unit := do
  unless s.visible.contains key do throw "snapshot has no dominating local definition"

end ReadScope
end CatSeq.Source
