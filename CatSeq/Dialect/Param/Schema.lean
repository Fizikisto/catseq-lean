import CatSeq.Units
import CatSeq.Dialect.Param.Affine

namespace CatSeq.Template
open RTMQ.IR

/-- Values cross the binding boundary in CatSeq units. Durations are already
on the 4 ns grid. Convert external times with Duration.checkedNs or ofPs?.
Phase intervals use increasing POF order and never wrap through zero. -/
inductive Value where
  | duration (d : Duration)
  | frequency (f : Freq)
  | amplitude (a : Amp)
  | phase (p : Phase)
  | index (n : UInt32)
  deriving DecidableEq, Repr

inductive Kind where
  | duration | frequency | amplitude | phase | index
  deriving DecidableEq, Repr

def Value.kind : Value → Kind
  | .duration _ => .duration
  | .frequency _ => .frequency
  | .amplitude _ => .amplitude
  | .phase _ => .phase
  | .index _ => .index

/-- Keep frequencies in microhertz until the destination is known. -/
def Value.scalar : Value → Int
  | .duration d => d.cycles
  | .frequency f => f.uHz
  | .amplitude a => a.toAp0.toNat
  | .phase p => p.toPof.toNat
  | .index n => n.toNat

theorem Value.inject {a b : Value} (kind : a.kind = b.kind)
    (scalar : a.scalar = b.scalar) : a = b := by
  cases a <;> cases b <;> simp_all [Value.kind,Value.scalar]
  all_goals rename_i x y; cases x; cases y; simp_all <;> apply BitVec.eq_of_toNat_eq <;> omega

structure Field where
  name : String
  lower : Value
  upper : Value
  deriving DecidableEq

structure Schema where
  private mk ::
  fields : List Field
  unique : (fields.map Field.name).Nodup
  typed : ∀ i : Fin fields.length, fields[i].lower.kind = fields[i].upper.kind
  ordered : ∀ i : Fin fields.length, fields[i].lower.scalar ≤ fields[i].upper.scalar

def Schema.empty : Schema := ⟨[], by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- One duration field in grid ticks, for checked timing and image families. -/
def Schema.ticks (first span : Nat) : Schema :=
  let f : Field := ⟨"ticks",.duration ⟨first⟩,.duration ⟨first+span⟩⟩
  have one (i : Fin [f].length) : i = 0 := by
    apply Fin.ext
    have : i.val < 1 := i.isLt
    change i.val = 0
    omega
  ⟨[f], by simp, by intro i; rw [one i]; rfl, by
    intro i
    rw [one i]
    change (first : Int) ≤ first + (span : Int)
    omega⟩

private def validate (fields : List Field) : Except String { s : Schema // s.fields = fields } := do
  -- Same blank-name test as trimAscii, reducible for static schema proofs.
  if fields.any (·.name.toList.all Char.isWhitespace) then
    throw "empty parameter name"
  if unique : (fields.map Field.name).Nodup then
    if typed : ∀ i : Fin fields.length, fields[i].lower.kind = fields[i].upper.kind then
      if ordered : ∀ i : Fin fields.length, fields[i].lower.scalar ≤ fields[i].upper.scalar then
        return ⟨⟨fields, unique, typed, ordered⟩, rfl⟩
      else throw "reversed parameter range"
    else throw "parameter bounds have different units"
  else throw "duplicate parameter declaration"

def Schema.create (fields : List Field) : Except String Schema :=
  Subtype.val <$> validate fields

abbrev Schema.Index (s : Schema) := Fin s.fields.length

def Schema.box (s : Schema) (i : s.Index) : Interval :=
  ⟨s.fields[i].lower.scalar, s.fields[i].upper.scalar, s.ordered i⟩

/-- Complete, schema-ordered snapshot. Binding has no connection to a previous shot. -/
structure Binding (s : Schema) where
  private mk ::
  values : Vector Value s.fields.length
  typed : ∀ i : s.Index, values[i].kind = s.fields[i].lower.kind
  valid : Affine.Contains s.box (fun i => values[i].scalar)

/-- Canonical witness for folding operands with no binding dependencies. -/
def Schema.lowerBinding (s : Schema) : Binding s :=
  ⟨Vector.ofFn (fun i => s.fields[i].lower), by simp, by
    intro i
    simpa [Schema.box] using s.ordered i⟩

private def checked (s : Schema) (values : Vector Value s.fields.length) :
    Except String (Binding s) := do
  if typed : ∀ i : s.Index, values[i].kind = s.fields[i].lower.kind then
    if valid : ∀ i : s.Index, (s.box i).lo ≤ values[i].scalar ∧ values[i].scalar ≤ (s.box i).hi then
      return ⟨values, typed, valid⟩
    else throw "parameter outside declared range"
  else throw "parameter assignment has wrong units"

def Schema.bind (s : Schema) (args : List (String × Value)) : Except String (Binding s) := do
  unless (args.map Prod.fst).Nodup do throw "duplicate parameter assignment"
  for (name, _) in args do
    unless s.fields.any (·.name == name) do throw s!"unknown parameter '{name}'"
  let values ← Vector.ofFnM (n := s.fields.length) fun i => do
    let name := s.fields[i].name
    let some (_, v) := args.find? (·.1 == name) | throw s!"missing parameter '{name}'"
    return v
  checked s values

def Schema.index (s : Schema) (name : String) : Except String s.Index :=
  match s.fields.findFinIdx? (·.name == name) with
  | some i => .ok i
  | none => .error s!"unknown parameter '{name}'"

/-- A Host calculation may be nonlinear or partial. A time it produces is
one bounded input to the schedule. Its declared range is checked at binding
and is independent of the method used to compute the value. -/
structure Derived (inputs : Schema) where
  field : Field
  compute : Binding inputs → Except String Value

/-- A fixed mapping from checked experiment parameters to template operands.
The output schema can be scheduled before the first shot. -/
structure Projection (inputs : Schema) where
  private mk ::
  outputs : Schema
  private computations : Vector (Binding inputs → Except String Value) outputs.fields.length

def Schema.project (s : Schema) (ds : List (Derived s)) : Except String (Projection s) := do
  let outputs ← validate (ds.map Derived.field)
  have size : outputs.val.fields.length = ds.length := by rw [outputs.property, List.length_map]
  return ⟨outputs.val, .ofFn fun i => (ds[i.val]'(size ▸ i.isLt)).compute⟩

def Projection.eval (p : Projection s) (input : Binding s) : Except String (Binding p.outputs) := do
  let values ← Vector.ofFnM (n := p.outputs.fields.length) fun i =>
    (p.computations[i] input).mapError (fun e => s!"{p.outputs.fields[i].name}: {e}")
  checked p.outputs values

end CatSeq.Template
