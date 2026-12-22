import CatSeq.Dialect.Seq.Block

namespace CatSeq.Source
open RTMQ.IR Template

/-- Closed intervals include the first element. Unknown indices touch
the entire object. -/
def Extent.overlaps : Extent → Extent → Bool
  | .range a n, .range b m => a ≤ b+m && b ≤ a+n
  | _, _ => true

theorem Extent.range_overlap (a n b m : Nat) :
    overlaps (.range a n) (.range b m) = true ↔
      ∃ i, a ≤ i ∧ i ≤ a+n ∧ b ≤ i ∧ i ≤ b+m := by
  simp only [overlaps, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨max a b, by omega⟩
  · rintro ⟨i, h⟩
    omega

def Effect.conflicts (a b : Effect r) : Bool :=
  a.resource == b.resource && (a.mode != .read || b.mode != .read) &&
    (a.mode == .exclusive || b.mode == .exclusive || a.extent.overlaps b.extent)

theorem Effect.reads_compatible (res : Resource r) (a b : Extent) :
    conflicts ⟨res,.read,a⟩ ⟨res,.read,b⟩ = false := by simp [conflicts]

theorem Effect.symmetric (a b : Effect r) : a.conflicts b = b.conflicts a := by
  have h : a.extent.overlaps b.extent = b.extent.overlaps a.extent := by
    cases a.extent <;> cases b.extent <;> simp [Extent.overlaps, Bool.and_comm]
  rw [Bool.eq_iff_iff]
  simp only [conflicts, h, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  grind

variable {Γ : Scope} {r : Rig} {E : Type}

private def extent : Memory.Index r → Extent
  | .fixed i => .range i
  | .current c => .range 0 (c.count-1)

def Event.effects : Event r Γ E → List (Effect r)
  | .widthCall p .. => p.use.effects
  | .external _ _ use => use.effects
  | .device op =>
    let a := op.access
    a.reads.map (fun w => ⟨.wire w,.read,.all⟩) ++
    a.wires.map (fun w => ⟨.wire w,.write,.all⟩)
  | .commitDA8 writes => writes.map fun (out,_) => {resource := .da8 out, mode := .write}
  | .loadDA8 out _ => [{resource := .da8 out, mode := .write}]
  | .memory (.load b i _) => [⟨.buffer b.owner b.id,.read,extent i⟩]
  | .memory (.store b i _) => [⟨.buffer b.owner b.id,.write,extent i⟩]
  | .receive box .. => [{resource := .mailbox box.owner box.id, mode := .read}]
  | .publish _ box .. => [{resource := .mailbox box.owner box.id, mode := .write}]
  | .selectStart s => [{resource := .monitor s.pin.board, mode := .exclusive},
      {resource := .mailbox s.inbox.owner s.inbox.id, mode := .exclusive}]
  | .arm box | .sync (.message box) => [{resource := .monitor box.owner, mode := .exclusive}]
  | .sync (.edge pin ..) | .sync (.trigger pin _) => [{resource := .monitor pin.board, mode := .exclusive}]
  | _ => []

/-- Snapshot operands in evaluation order. Pure conversions preserve their dependencies. -/
def Expr.snapshots {t : Ty} : Expr Γ t → List ReadKey
  | .result id => [id.key]
  | .select f x y => f.snapshots ++ x.snapshots ++ y.snapshots
  | .encode _ x => x.snapshots
  | .binary _ x y => x.snapshots ++ y.snapshots
  | .input _ | .ref _ | .lit _ => []

instance : Append (ExecutionUse r) := ⟨fun a b =>
  ⟨a.boards ++ b.boards,a.deliveries ++ b.deliveries,a.effects ++ b.effects⟩⟩

namespace ExecutionUse
variable {r : Rig} {Γ : Scope}

def atBoard (i : BoardId r) : ExecutionUse r := {boards := [i.val]}
private def reads (x : Expr Γ t) : ExecutionUse r := {boards := x.snapshots.map (·.owner)}

private def test : Condition r Γ → ExecutionUse r
  | .flag x => reads x
  | .nonzero cell => atBoard cell.board
  | .gpio i => atBoard i

private def iteration : Iteration r Γ → ExecutionUse r
  | .indexed c => atBoard c.owner
  | .whileTrue t => test t
  | .counted _ | .forever => {}

private def index : Memory.Index r → ExecutionUse r
  | .current c => atBoard c.owner
  | .fixed _ => {}

private def selection (s : Selection r) : ExecutionUse r :=
  {boards := [s.pin.board.val,s.inbox.owner.val,s.generation.board.val]}

def device (op : Op r (Expr Γ)) : ExecutionUse r :=
  let collect : StateM (List Nat) (Op r (Expr Γ)) := op.mapM fun x => do
    modify (· ++ x.snapshots.map (·.owner))
    return x
  {boards := op.board.val :: (collect.run []).2}

private def sites : Event r Γ E → ExecutionUse r
  | .device op => device op
  | .widthCall p .. => atBoard p.board
  | .external _ _ use => {use with effects := []}
  | .memory (.load obj i _) => atBoard obj.owner ++ index i
  | .memory (.store obj i x) => atBoard obj.owner ++ index i ++ reads x
  | .receive box _ id => {boards := [box.owner.val,id.owner]}
  | .publish i box x y => {boards := [i.val], deliveries := [box.owner]} ++ reads x ++ reads y
  | .arm box | .sync (.message box) => atBoard box.owner
  | .sync (.edge pin _ stamp) => {boards := pin.board.val :: stamp.toList.map (·.board.val)}
  | .sync (.trigger pin _) => atBoard pin.board
  | .loadDA8 c x => atBoard c.board ++ reads x
  | .commitDA8 xs => {boards := xs.flatMap fun (c,x) => c.board.val :: (reads (r := r) x).boards}
  | .branch t | .dynamicBranch t => test t
  | .loopStart k => iteration k
  | .selectStart s => selection s
  | .stamp _ | .loopEnd | .halt | .alternate | .join => {}

def wires (u : ExecutionUse r) := u.effects.filterMap fun a =>
  match a.resource with | .wire w => some w | _ => none

def event (e : Event r Γ E) : ExecutionUse r := {sites e with effects := e.effects}

def region : Block r Γ E → ExecutionUse r
  | .wait _ => {}
  | .pulse c _ => event (.edge c true : Event r Γ E)
  | .emit e => event e
  | .located _ x | .stage _ x | .atTime _ x | .offset _ _ x => region x
  | .par x y | .seq x y => region x ++ region y
  | .choice _ t x y => test t ++ region x ++ region y
  | .select s x y z => event (.selectStart s : Event r Γ E) ++ region x ++ region y ++ region z
  | .loop (.counted 0) .. => {}
  | .loop k _ prep x => iteration k ++ region prep ++ region x

end ExecutionUse

namespace Block

def checkEffects (left right : List (Effect r)) : Except String Unit := do
  let mut sharedWire := false
  for a in left do
    for b in right do
      if a.conflicts b then
        match a.resource with
        | .wire _ =>
          if a.mode == .read || b.mode == .read then throw "parallel PDM switch and flow control"
          sharedWire := true
        | .monitor _ => throw "parallel waits share a monitor"
        | .da8 _ => throw "parallel loads share a DA8 output"
        | .cell .. | .buffer .. | .mailbox .. => throw "parallel accesses overlap"
  if sharedWire then throw "parallel writes share an endpoint"


/-- The checker defers wire diagnostics to preserve error priority. A
successful scan ending with a clear flag must have stayed clear. -/
private theorem clear_pass {P : α → Prop} {f : α → Bool → Except String (ForInStep Bool)}
    {xs : List α} {flag : Bool}
    (step : ∀ a b result, f a b = .ok result →
      ∃ next, result = .yield next ∧ (next = false → b = false ∧ P a))
    (ok : forIn xs flag f = .ok false) : flag = false ∧ ∀ a ∈ xs, P a := by
  induction xs generalizing flag with
  | nil => simpa [Pure.pure, Except.pure] using ok
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    cases h : f x flag with
    | error => rw [h] at ok; contradiction
    | ok result =>
      obtain ⟨next,rfl,clear⟩ := step x flag result h
      rw [h] at ok
      obtain ⟨zero,rest⟩ := ih (flag := next) ok
      exact ⟨(clear zero).1, List.forall_mem_cons.mpr ⟨(clear zero).2,rest⟩⟩

private theorem pass_ok {x : Except String α} {f : α → Except String β} {y : β}
    (ok : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

def Compatible (left right : List (Effect r)) : Prop :=
  ∀ a ∈ left, ∀ b ∈ right, a.conflicts b = false

theorem checkEffects_sound {left right : List (Effect r)}
    (ok : checkEffects left right = .ok ()) : Compatible left right := by
  unfold checkEffects at ok
  obtain ⟨flag,pass,done⟩ := pass_ok ok
  cases flag
  · refine (clear_pass (P := fun a => ∀ b ∈ right, a.conflicts b = false) ?_ pass).2
    intro a initial result row
    obtain ⟨final,scan,finish⟩ := pass_ok row
    cases finish
    refine ⟨final,rfl,?_⟩
    rintro rfl
    refine clear_pass (P := fun b => a.conflicts b = false) ?_ scan
    intro b prev out pair
    by_cases h : a.conflicts b
    · simp only [h, ite_true] at pair
      cases ha : a.resource <;> rw [ha] at pair
      · dsimp only at pair
        split at pair
        · contradiction
        · cases pair
          exact ⟨true,rfl,by simp⟩
      all_goals contradiction
    · simp only [h] at pair
      cases pair
      exact ⟨prev,rfl,fun z => ⟨z,Bool.eq_false_iff.mpr h⟩⟩
  · contradiction

end Block
end CatSeq.Source
