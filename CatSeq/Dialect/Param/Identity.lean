namespace CatSeq.Source

inductive Ty where
  | duration | frequency | amplitude | phase | index
  | ftw | ap0 | pof | dac | bit | word
  deriving DecidableEq, Repr

/-- Structural identity of a read within one source region. A tick alone
cannot distinguish successive observations. -/
structure ResultId (t : Ty) where
  owner : Nat
  serial : Nat
  deriving DecidableEq, Repr

/-- A key retains the type when definitions of different types share a scope. -/
structure ReadKey where
  ty : Ty
  owner : Nat
  serial : Nat
  deriving DecidableEq, Repr

def ResultId.key (id : ResultId t) : ReadKey := ⟨t,id.owner,id.serial⟩

end CatSeq.Source
