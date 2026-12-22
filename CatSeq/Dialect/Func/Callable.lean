import CatSeq.Dialect.Seq.Block

namespace CatSeq.Source
open RTMQ.IR Template

abbrev Parameters := List (String × Ty)
abbrev inputTypes : Parameters → List Ty
  | [] => []
  | (_,t) :: ps => t :: inputTypes ps

def arguments (params : Parameters) : Scope :=
  ⟨.empty, params.map fun (name,t) => ⟨name,.argument,t⟩⟩

/-- Product notation at the API boundary, preserving the role of each slot. -/
abbrev Tuple (V : Ty → Type) : List Ty → Type
  | [] => Unit
  | [t] => V t
  | t :: u :: ts => V t × Tuple V (u :: ts)

def Tuple.fields {V : Ty → Type} : (ts : List Ty) → Tuple V ts → List (Σ t, V t)
  | [], _ => []
  | [t], x => [⟨t,x⟩]
  | t :: u :: ts, (x,xs) => ⟨t,x⟩ :: fields (u :: ts) xs

def Tuple.mapM [Monad m] {V W : Ty → Type} (f : ∀ {t}, V t → m (W t)) :
    (ts : List Ty) → Tuple V ts → m (Tuple W ts)
  | [], _ => pure ()
  | [_], x => f x
  | _ :: u :: ts, (x,xs) => do return (← f x, ← mapM f (u :: ts) xs)

def Tuple.map {V W : Ty → Type} (f : ∀ {t}, V t → W t) (ts : List Ty) (xs : Tuple V ts) :
    Tuple W ts :=
  Id.run (Tuple.mapM (m := Id) (W := W) f ts xs)

private theorem Tuple.eval_map {V : Ty → Type}
    (f : ∀ {t}, V t → Expr Γ t) (b : Binding Γ.schema) (env : Expr.Locals Γ)
    (g : ∀ {t}, V t → Except String t.Value)
    (h : ∀ {t} (x : V t), (f x).eval b env = g x)
    (ts : List Ty) (xs : Tuple V ts) :
    Tuple.mapM (W := Ty.Value) (Expr.eval b env) ts (Tuple.map f ts xs) =
      Tuple.mapM (W := Ty.Value) g ts xs := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ts with
    | nil => exact h xs
    | cons u ts =>
      obtain ⟨a,as⟩ := xs
      change Tuple.mapM _ (t :: u :: ts) (f a, Tuple.map f _ as) = _
      simp only [Tuple.mapM, h, ih]

class Returns (Γ : Scope) (α : Type) (ts : outParam (List Ty)) where
  pack : α → Tuple (Expr Γ) ts

instance : Returns Γ Unit [] := ⟨id⟩
instance : Returns Γ (Expr Γ t) [t] := ⟨id⟩
instance [Returns Γ α (u :: ts)] : Returns Γ (Expr Γ t × α) (t :: u :: ts) :=
  ⟨fun (x,xs) => (x,Returns.pack (Γ := Γ) xs)⟩

structure Body (r : Rig) (Γ : Scope) (results : List Ty) where
  region : Block r Γ
  outputs : Tuple (Expr Γ) results

/-- A source signature identifies argument and result slots. Implementations
can share a display name, which is insufficient for linking or caching. -/
structure Signature (r : Rig) (params : Parameters) (results : List Ty) where
  name : String

structure Callable (r : Rig) (params : Parameters) (results : List Ty)
    extends Signature r params results where
  body : Except String (Body r (arguments params) results)

def resultsScope (ts : List Ty) : Scope :=
  ⟨.empty, ts.zipIdx.map fun (t,i) => ⟨s!"ret{i}",.result,t⟩⟩

/-- The caller owns expressions in its own scope. No provider is needed
to specialize them, including when realtime slots remain live. -/
structure CallSite (r : Rig) (Γ : Scope) (params : Parameters) (results : List Ty) where
  signature : Signature r params results
  inputs : Tuple (Expr Γ) (inputTypes params)

namespace CallSite
variable (c : CallSite r Γ ps ts)

def values (b : Binding Γ.schema) (env : Expr.Locals Γ) :
    Except String (Tuple Ty.Value (inputTypes ps)) :=
  Tuple.mapM (W := Ty.Value) (Expr.eval b env) _ c.inputs

def specialize (b : Binding Γ.schema) : CallSite r {Γ with schema := .empty} ps ts :=
  ⟨c.signature,Tuple.map (W := Expr {Γ with schema := .empty})
    (fun x => (x.specialize b .empty).fold) _ c.inputs⟩

theorem specialize_values (b : Binding Γ.schema) (b' : Binding Schema.empty) (env : Expr.Locals Γ) :
    (c.specialize b).values b' env = c.values b env := by
  apply Tuple.eval_map
  intro t x
  rw [Expr.fold_eval, Expr.specialize_eval]

end CallSite

/-- An attached call packages the provider separately. Only the empty
caller scope can enter the immediate ABI. -/
structure Request (r : Rig) (params : Parameters) (results : List Ty)
    (Γ : Scope := arguments []) where
  private mk ::
  site : CallSite r Γ params results
  provider : Except String (Body r (arguments params) results)

def Callable.requestExpr (f : Callable r ps ts) (xs : Tuple (Expr Γ) (inputTypes ps)) :
    Request r ps ts Γ :=
  ⟨⟨f.toSignature,xs⟩,f.body⟩

def Request.specialize (c : Request r ps ts Γ) (b : Binding Γ.schema) :
    Request r ps ts {Γ with schema := .empty} :=
  ⟨c.site.specialize b,c.provider⟩

def Request.callee (c : Request r ps ts Γ) : Callable r ps ts :=
  ⟨c.site.signature,c.provider⟩

def Request.values (c : Request r ps ts) :=
  c.site.values Schema.empty.lowerBinding fun i => Fin.elim0 i

def requestIn (Γ : Scope) (f : Callable r params results) (xs : Tuple Ty.Value (inputTypes params)) :
    Request r params results Γ :=
  f.requestExpr (Tuple.map (W := Expr Γ) Expr.lit _ xs)

abbrev request (f : Callable r ps ts) := requestIn (arguments []) f

theorem request_values (f : Callable r ps ts) (xs : Tuple Ty.Value (inputTypes ps)) :
    (request f xs).values = .ok xs := by
  refine (Tuple.eval_map (V := Ty.Value) (Γ := arguments []) Expr.lit Schema.empty.lowerBinding
    (fun i => Fin.elim0 i) (fun x => .ok x) (by intros; rfl) _ xs).trans ?_
  generalize inputTypes ps = us at xs ⊢
  induction us with
  | nil => rfl
  | cons t ts ih =>
    cases ts with
    | nil => rfl
    | cons u ts =>
      obtain ⟨a,as⟩ := xs
      rw [Tuple.mapM]
      rw [ih]
      rfl

/-- The point interpreter supplies the same ordered slots used by projection.
The check happens where an existential list is recovered as a typed environment. -/
def locals (Γ : Scope) (xs : List (Σ t, Ty.Value t)) : Expr.Locals Γ := fun i => do
  let some ⟨t,x⟩ := xs[i.val]? | throw "unbound slot"
  if h : t = Γ.locals[i].type then return h ▸ x
  else throw "slot type disagrees with signature"

def Request.evaluate (c : Request r params results) : Except String (List (Σ t, Ty.Value t)) := do
  let b ← Schema.empty.bind []
  let env := locals (arguments params) (Tuple.fields _ (← c.values))
  (Tuple.fields _ (← c.callee.body).outputs).mapM fun ⟨t,x⟩ => do
    return ⟨t, ← x.eval b env⟩

/-- Closed cross-domain service. The Controller binds the public identity
to one command number. The call site has no receiver body or GPIO operands. -/
structure CommandImport (r : Rig) where
  symbol : Lean.Name
  board : BoardId r
  code : Fin 16
  duration : Duration
  use : ExecutionUse r
  contractId : String
  deriving DecidableEq

end CatSeq.Source

namespace CatSeq
open RTMQ.IR Source

/-- The entry ABI passes encoded words in local cells. -/
def EntryOperand (r : Rig) : Ty → Type
  | .index | .word | .dac | .bit => Cell r
  | _ => Empty

/-- The ABI exposes the same ordered cells to effect analysis, source
scope checking and target register selection. -/
def EntryOperand.cells {ts : List Ty} (xs : Tuple (EntryOperand r) ts) : List (Cell r) :=
  (Tuple.fields ts xs).map fun ⟨t,x⟩ => match t, x with
    | .index, c | .bit, c | .word, c | .dac, c => c
    | .frequency, h | .amplitude, h | .phase, h | .duration, h
    | .ftw, h | .ap0, h | .pof, h => nomatch h

/-- Placement and repetition are static parts of an invocation. Every
actual argument enters through the checked tuple of the declared callee. -/
inductive Source.Invocation (r : Rig) (Γ : Scope := arguments []) where
  | command (service : CommandImport r)
  | imported (pulse : MasterPulse r)
  | wired (request : Request r ps ts Γ)
  | compute (board : BoardId r) (request : Request ⟨#[]⟩ ps ts Γ)
  | periods (callee : Callable r [] []) (count : Nat) (period : Duration)
  | register (callee : Callable r ps ts) (args : Tuple (EntryOperand r) (inputTypes ps))
      (results : Tuple (EntryOperand r) ts)

end CatSeq
