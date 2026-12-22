import CatSeq.Dialect.Param.Identity

namespace Conversion
open CatSeq.Source

/-- One environment per source scope. Targets choose the representation of a value. -/
structure Bindings (value : Type) where
  entries : List (ReadKey × value) := []

namespace Bindings
variable (env : Bindings value) (key : ReadKey)

def resolve : Except String value := do
  let some v := env.entries.lookup key | throw "undefined snapshot"
  return v

def bind (v : value) : Except String (Bindings value) := do
  unless (env.entries.lookup key).isNone do throw "duplicate snapshot"
  return ⟨(key,v) :: env.entries⟩

theorem resolve_bind (v : value) (next : Bindings value)
    (h : env.bind key v = .ok next) : next.resolve key = .ok v := by
  cases e : env.entries.lookup key with
  | some _ => simp only [bind, e] at h; contradiction
  | none =>
    simp only [bind, e] at h
    cases h
    simp [resolve, List.lookup]
    rfl

end Bindings
end Conversion
