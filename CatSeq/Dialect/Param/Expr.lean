import CatSeq.Dialect.Param.Identity
import CatSeq.Dialect.Param.Schema

/-! Typed source operands. The scope fixes shot fields and the ordered list
of realtime definitions in scope at a use site. No physical resource is a
value that can be substituted by a binding. -/
namespace CatSeq.Source
open RTMQ.Spec Template

abbrev Ty.Value : Ty → Type
  | .duration => Duration
  | .frequency => Freq
  | .amplitude => Amp
  | .phase => Phase
  | .index => UInt32
  | .bit => Bool
  | .ftw | .word => Word
  | .ap0 | .pof | .dac => BitVec 20

def fieldType : Kind → Ty
  | .duration => .duration
  | .frequency => .frequency
  | .amplitude => .amplitude
  | .phase => .phase
  | .index => .index

def fieldValue : (v : Template.Value) → (fieldType v.kind).Value
  | .duration d => d
  | .frequency f => f
  | .amplitude a => a
  | .phase p => p
  | .index n => n

inductive Origin where
  | argument | measurement | result
  deriving DecidableEq, Repr

structure Local where
  name : String
  origin : Origin
  type : Ty
  deriving DecidableEq, Repr

structure Scope where
  schema : Schema
  locals : List Local := []

abbrev Scope.Index (Γ : Scope) := Fin Γ.locals.length

/-- A reference carries an index, so shadowing cannot redirect a resolved use. -/
structure Ref (Γ : Scope) (t : Ty) where
  index : Γ.Index
  typed : Γ.locals[index].type = t

def Scope.resolve (Γ : Scope) (name : String) (t : Ty) : Except String (Ref Γ t) := do
  let some i := Γ.locals.findFinIdx? (·.name == name)
    | throw s!"unbound realtime value '{name}'"
  if h : Γ.locals[i].type = t then return ⟨i,h⟩
  else throw s!"wrong type for realtime value '{name}'"

structure Input (s : Schema) (t : Ty) where
  index : s.Index
  typed : fieldType s.fields[index].lower.kind = t

def Input.read (x : Input s t) (b : Binding s) : t.Value :=
  cast (congrArg Ty.Value ((congrArg fieldType (b.typed x.index)).trans x.typed))
    (fieldValue b.values[x.index])

/-- A singleton declaration determines the full physical value in every
legal snapshot, independently of all other fields. -/
theorem Input.fixed (x : Input s t) (b : Binding s)
    (same : s.fields[x.index].lower = s.fields[x.index].upper) :
    x.read b = cast (congrArg Ty.Value x.typed) (fieldValue s.fields[x.index].lower) := by
  have bounds := b.valid x.index
  simp only [Schema.box,← same] at bounds
  have eq := Value.inject (b.typed x.index) (Int.le_antisymm bounds.2 bounds.1)
  unfold read
  apply eq_of_heq
  exact (cast_heq _ _).trans ((by rw [eq] : HEq (fieldValue b.values[x.index])
    (fieldValue s.fields[x.index].lower)).trans (cast_heq _ _).symm)

/-- Physical conversion uses the existing checked encoders. Raw machine
words never acquire a physical unit by coercion. -/
inductive Encode : Ty → Ty → Type where
  | ftw (passFactor : Nat) : Encode .frequency .ftw
  | ap0 : Encode .amplitude .ap0
  | pof : Encode .phase .pof
  | dacLow : Encode .index .dac

def Encode.apply : Encode a t → a.Value → Except String t.Value
  | .ftw pass, f => match f.toFtw? pass with
    | some w => .ok w
    | none => .error "invalid pass factor or frequency outside Nyquist range"
  | .ap0, a => .ok a.toAp0
  | .pof, p => .ok p.toPof
  | .dacLow, n => .ok (n.toBitVec.truncate 20)

/-- Physical arithmetic is exact in ticks and microhertz. Encoded
frequency arithmetic deliberately wraps modulo 2^32. -/
inductive Binary : Ty → Ty → Ty → Type where
  | addTime : Binary .duration .duration .duration
  | subTime : Binary .duration .duration .duration
  | addFreq : Binary .frequency .frequency .frequency
  | scaleFreq : Binary .index .frequency .frequency
  | addIndex : Binary .index .index .index
  | subFtw : Binary .ftw .ftw .ftw
  | addFtw : Binary .ftw .ftw .ftw
  | scaleFtw : Binary .index .ftw .ftw
  | trimFtw : Binary .ftw .index .ftw

def Binary.apply : Binary a b t → a.Value → b.Value → t.Value
  | .addTime, x, y => x + y
  | .subTime, x, y => x - y
  | .addFreq, x, y => x + y
  | .scaleFreq, n, f => Freq.ofUHz (n.toNat * f.uHz)
  | .addIndex, x, y => x + y
  | .subFtw, x, y => x - y
  | .addFtw, x, y => x + y
  | .scaleFtw, n, w => n.toBitVec * w
  | .trimFtw, w, n => w - n.toBitVec

def Binary.supportsRealtime : Binary a b t → Bool
  | .addIndex | .subFtw | .addFtw | .scaleFtw | .trimFtw => true
  | .addTime | .subTime | .addFreq | .scaleFreq => false

inductive Expr (Γ : Scope) : Ty → Type where
  | lit (v : t.Value) : Expr Γ t
  | input (x : Input Γ.schema t) : Expr Γ t
  /-- Nonzero selects the first index. Both alternatives are pure. -/
  | select (flag yes no : Expr Γ .index) : Expr Γ .index
  | result (id : ResultId t) : Expr Γ t
  | ref (x : Ref Γ t) : Expr Γ t
  | encode (op : Encode a t) (arg : Expr Γ a) : Expr Γ t
  | binary (op : Binary a b t) (lhs : Expr Γ a) (rhs : Expr Γ b) : Expr Γ t

namespace Expr

variable {Γ : Scope} {t : Ty}

def parameter (Γ : Scope) (name : String) (t : Ty) : Except String (Expr Γ t) := do
  let i ← Γ.schema.index name
  if h : fieldType Γ.schema.fields[i].lower.kind = t then return .input ⟨i,h⟩
  else throw s!"wrong type for shot parameter '{name}'"

abbrev Locals (Γ : Scope) := (i : Γ.Index) → Except String Γ.locals[i].type.Value

def eval (b : Binding Γ.schema) (env : Locals Γ) {t : Ty} : Expr Γ t → Except String t.Value
  | .lit v => .ok v
  | .input x => .ok (x.read b)
  | .select flag yes no => do
    let test ← flag.eval b env
    let a ← yes.eval b env
    let c ← no.eval b env
    return if test != 0 then a else c
  | .result _ => .error "read result requires realtime execution"
  | .ref x => cast (congrArg (fun u => Except String u.Value) x.typed) (env x.index)
  | .encode op a => do op.apply (← a.eval b env)
  | .binary op x y => do return op.apply (← x.eval b env) (← y.eval b env)

def host (x : Expr Γ t) (b : Binding Γ.schema) : Except String t.Value :=
  x.eval b fun i => .error s!"realtime value '{Γ.locals[i].name}' unavailable on Host"

/-- Substitute one checked snapshot. No callback or re-resolution by name
is needed. The target schema can be empty, while local references survive. -/
def specialize (b : Binding Γ.schema) (s : Schema) {t : Ty} : Expr Γ t → Expr {Γ with schema := s} t
  | .lit v => .lit v
  | .input x => .lit (x.read b)
  | .select f x y => .select (f.specialize b s) (x.specialize b s) (y.specialize b s)
  | .result id => .result id
  | .ref x => .ref ⟨x.index,x.typed⟩
  | .encode op x => .encode op (x.specialize b s)
  | .binary op x y => .binary op (x.specialize b s) (y.specialize b s)

theorem specialize_eval (x : Expr Γ t) (b : Binding Γ.schema) (s : Schema)
    (b' : Binding s) (env : Locals Γ) :
    eval (Γ := {Γ with schema := s}) b' env (x.specialize b s) = x.eval b env := by
  induction x with
  | select f x y hf hx hy => simp only [specialize, eval, hf, hx, hy]
  | encode op x ih => simp only [specialize, eval, ih]
  | binary op x y ihx ihy => simp only [specialize, eval, ihx, ihy]
  | _ => rfl

/-- A fold needs a successful value for every environment. In particular a
constant condition does not excuse a failing operand of a strict select. -/
private def constant? {t : Ty} (x : Expr Γ t) :
    Option { v : t.Value // ∀ b env, x.eval b env = .ok v } :=
  match x with
  | .lit v => some ⟨v,fun _ _ => rfl⟩
  | .input i =>
    if h : Γ.schema.fields[i.index].lower = Γ.schema.fields[i.index].upper then
      some ⟨cast (congrArg Ty.Value i.typed) (fieldValue Γ.schema.fields[i.index].lower),
        fun b _ => by rw [eval,i.fixed b h]⟩
    else none
  | .result _ | .ref _ => none
  | .encode op a => do
    let ⟨v,h⟩ ← a.constant?
    match e : op.apply v with
    | .error _ => none
    | .ok w => return ⟨w,by intro b env; rw [eval,h]; exact e⟩
  | .binary op a c => do
    let ⟨v,h⟩ ← a.constant?
    let ⟨w,k⟩ ← c.constant?
    return ⟨op.apply v w,by intro b env; rw [eval,h,k]; rfl⟩
  | .select f a c => do
    let ⟨i,g⟩ ← f.constant?
    let ⟨v,h⟩ ← a.constant?
    let ⟨w,k⟩ ← c.constant?
    return ⟨if i != 0 then v else w,by intro b env; rw [eval,g,h,k]; rfl⟩

def fold (x : Expr Γ t) : Expr Γ t :=
  match x.constant? with
  | some v => .lit v.val
  | none => x

theorem fold_fixed (x : Input Γ.schema t)
    (h : Γ.schema.fields[x.index].lower = Γ.schema.fields[x.index].upper) :
    (Expr.input (Γ := Γ) x).fold =
      .lit (cast (congrArg Ty.Value x.typed) (fieldValue Γ.schema.fields[x.index].lower)) := by
  rw [fold,constant?,dite_eq_left h]

theorem fold_eval (x : Expr Γ t) (b : Binding Γ.schema) (env : Locals Γ) :
    x.fold.eval b env = x.eval b env := by
  unfold fold
  split
  · rename_i v _
    exact (v.property b env).symm
  · rfl

inductive Availability where
  | fixed | shot | realtime
  deriving DecidableEq, Repr

def Availability.join : Availability → Availability → Availability
  | .realtime, _ | _, .realtime => .realtime
  | .shot, _ | _, .shot => .shot
  | .fixed, .fixed => .fixed

/-- Check the operation at the stage where all operands first exist.
Realtime arithmetic uses machine indices and encoded tuning words. -/
def analyze {t : Ty} : Expr Γ t → Except String Availability
  | .lit _ => .ok .fixed
  | .input _ => .ok .shot
  | .ref _ | .result _ => .ok .realtime
  | .select f x y => do return ((← f.analyze).join (← x.analyze)).join (← y.analyze)
  | .encode .dacLow x => x.analyze
  | .encode _ arg => do
    let stage ← arg.analyze
    if stage == .realtime then throw "physical conversion requires a Host value"
    return stage
  | .binary op lhs rhs => do
    let stage := (← lhs.analyze).join (← rhs.analyze)
    if stage == .realtime && !op.supportsRealtime then
      throw "unsupported realtime physical arithmetic"
    return stage

theorem ftw_eval (x : Expr Γ .frequency) (pass : Nat) (b : Binding Γ.schema)
    (env : Locals Γ) (f : Freq) (hx : x.eval b env = .ok f) (w : Word) :
    (encode (.ftw pass) x).eval b env = .ok w ↔ f.toFtw? pass = some w := by
  rw [eval, hx]
  change Encode.apply (.ftw pass) f = .ok w ↔ _
  simp only [Encode.apply]
  cases f.toFtw? pass <;> simp

theorem ap0_eval (x : Expr Γ .amplitude) (b : Binding Γ.schema)
    (env : Locals Γ) (v : Amp) (hx : x.eval b env = .ok v) :
    (encode .ap0 x).eval b env = .ok v.toAp0 := by
  rw [eval, hx]
  rfl

theorem pof_eval (x : Expr Γ .phase) (b : Binding Γ.schema)
    (env : Locals Γ) (v : Phase) (hx : x.eval b env = .ok v) :
    (encode .pof x).eval b env = .ok v.toPof := by
  rw [eval, hx]
  rfl

end Expr
deriving instance DecidableEq for Ref, Input, Binary, Encode
instance (t : Ty) : DecidableEq t.Value := by cases t <;> infer_instance
deriving instance DecidableEq for Expr

end CatSeq.Source
