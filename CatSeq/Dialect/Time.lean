import CatSeq.Dialect.Param.Schema

/-! Template time analysis

Use `Schema.create` to declare bounded physical inputs. A Host calculation such
as a reciprocal or calibration table can supply a duration via `Schema.project`.
Build symbolic times once from the output schema. At each point, bind the
input values and evaluate the projection before evaluating any time.

Bounds are exact for the declared box. Distinct projected fields are treated
as independent, so a join that needs a correlation between them can fail.
Repeated uses of the same field do retain their correlation. The projection
is evaluated on the Host and carries no board-execution guarantee.

Source.Timeline uses these comparisons for scoped timing. CompileM's single-index
path and the existing machine scheduler still consume their original types.
-/

namespace CatSeq.Template
open RTMQ.IR

/-- A time can depend on duration columns only. The schema index prevents
accidental evaluation with a different template of the same arity. -/
structure Time (s : Schema) where
  private mk ::
  ticks : Affine s.fields.length
  deriving DecidableEq

variable {s : Schema}

def Time.input (i : s.Index) (_ : s.fields[i].lower.kind = .duration) : Time s := ⟨.input i⟩

def Schema.duration (s : Schema) (name : String) : Except String (Time s) := do
  let i ← s.index name
  if h : s.fields[i].lower.kind = .duration then return .input i h
  else throw s!"'{name}' is not a duration"

namespace Time

def fixed (d : Duration) : Time s := ⟨.constant d.cycles⟩

instance : Add (Time s) := ⟨fun x y => ⟨x.ticks + y.ticks⟩⟩
instance : Sub (Time s) := ⟨fun x y => ⟨x.ticks - y.ticks⟩⟩
instance : HMul Int (Time s) (Time s) := ⟨fun k x => ⟨k * x.ticks⟩⟩
instance : HAdd (Time s) Duration (Time s) := ⟨fun x d => x + fixed d⟩
instance : HSub (Time s) Duration (Time s) := ⟨fun x d => x - fixed d⟩

def eval (x : Time s) (b : Binding s) : Duration :=
  ⟨x.ticks.eval (fun i => b.values[i].scalar)⟩

def lower (x : Time s) : Duration := ⟨x.ticks.eval (x.ticks.minimizer s.box)⟩
def upper (x : Time s) : Duration := ⟨x.ticks.eval (x.ticks.maximizer s.box)⟩

theorem eval_bounds (x : Time s) (b : Binding s) :
    x.lower ≤ x.eval b ∧ x.eval b ≤ x.upper :=
  x.ticks.eval_bounds s.box b.valid

def before (x y : Time s) : Bool := Affine.before s.box x.ticks y.ticks

theorem before_sound {x y : Time s} (h : x.before y = true) (b : Binding s) :
    x.eval b ≤ y.eval b :=
  (Affine.before_iff _ _ _).mp h _ b.valid

/-- Accept ties, including a tie at just one endpoint, whenever a single
branch realizes the maximum on the full box. -/
def join (x y : Time s) : Except String (Time s) :=
  if x.before y then .ok y
  else if y.before x then .ok x
  else .error "crossing template frontiers"

theorem join_sound {x y z : Time s} (h : x.join y = .ok z) (b : Binding s) :
    (z.eval b).cycles = max (x.eval b).cycles (y.eval b).cycles := by
  unfold join at h
  split at h
  · cases h
    exact (Int.max_eq_right (before_sound ‹_› b)).symm
  · split at h
    · cases h
      exact (Int.max_eq_left (before_sound ‹_› b)).symm
    · contradiction

/-- Intermediate candidates can cross even when one event dominates every
other event throughout the box. Check the final candidate against all inputs. -/
def maximum (label : String) (base : Time s) (xs : List (Time s)) : Except String (Time s) :=
  let winner := xs.foldl (fun a b => if a.before b then b else a) base
  if (base :: xs).all (·.before winner) then .ok winner
  else .error s!"crossing {label} bounds"

theorem maximum_sound {label : String} {base winner : Time s} {xs : List (Time s)}
    (ok : maximum label base xs = .ok winner) (b : Binding s) :
    ((base :: xs).map (fun x => (x.eval b).cycles)).max? = some (winner.eval b).cycles := by
  unfold maximum at ok
  dsimp only at ok
  split at ok
  · rename_i checked
    cases ok
    apply List.max?_eq_some_iff.mpr
    constructor
    · apply List.mem_map.mpr
      refine ⟨_, ?_, rfl⟩
      apply List.foldlRecOn (motive := fun x => x ∈ base :: xs) xs
      · simp
      · intro a ha x hx
        split
        · exact List.mem_cons.mpr (.inr hx)
        · exact ha
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact before_sound (List.all_eq_true.mp checked x hx) b
  · contradiction

end Time

@[simp] theorem Time.eval_add (x y : Time s) (b : Binding s) :
    (x + y).eval b = x.eval b + y.eval b := by
  exact congrArg Duration.mk (Affine.eval_add x.ticks y.ticks _)

@[simp] theorem Time.eval_sub (x y : Time s) (b : Binding s) :
    (x - y).eval b = x.eval b - y.eval b := by
  exact congrArg Duration.mk (Affine.eval_sub x.ticks y.ticks _)

@[simp] theorem Time.eval_fixed (d : Duration) (b : Binding s) :
    (Time.fixed d).eval b = d := by simp [eval, fixed]

end CatSeq.Template
