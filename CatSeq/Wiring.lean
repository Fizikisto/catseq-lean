import Lean.Elab.Deriving.Basic
import Lean.PrettyPrinter.Delaborator
import Std.Data.TreeMap
import CatSeq.Dialect.Device.Channel

namespace CatSeq
open RTMQ.Spec RTMQ.IR

/-- Unlike logical `PairwiseDisjoint`, count GPIO input and output on one pad
    as the same endpoint. RF mark pins are included by `Bundle.endpoints`. -/
def PhysicalDisjoint (eps : List (WireEndpoint r)) : Prop :=
  eps.Pairwise fun x y => x.physicalKey ≠ y.physicalKey

private def uniqueFrom (seen : Std.TreeMap Nat Unit) : List (WireEndpoint r) → Bool
  | [] => true
  | ep :: eps =>
    let step := seen.containsThenInsertIfNew ep.physicalKey ()
    !step.1 && uniqueFrom step.2 eps

def hasUniqueEndpoints (eps : List (WireEndpoint r)) : Bool := uniqueFrom ∅ eps

private theorem uniqueFrom_sound {eps : List (WireEndpoint r)} {seen : Std.TreeMap Nat Unit}
    (h : uniqueFrom seen eps = true) :
    PhysicalDisjoint eps ∧ ∀ ep ∈ eps, seen.contains ep.physicalKey = false := by
  induction eps generalizing seen with
  | nil => simp [PhysicalDisjoint]
  | cons x xs ih =>
    simp only [uniqueFrom, Std.TreeMap.containsThenInsertIfNew_fst,
      Std.TreeMap.containsThenInsertIfNew_snd, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨rest, fresh⟩ := ih h.2
    simp only [Std.TreeMap.contains_insertIfNew, Bool.or_eq_false_iff] at fresh
    refine ⟨List.pairwise_cons.mpr ⟨?_, rest⟩, ?_⟩
    · intro y hy eq
      have bad := (fresh y hy).1
      simp [eq] at bad
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · exact h.1
      · exact (fresh y mem).2

/-- Master GPIO direction is shared by all eight pins in a byte. -/
def WireEndpoint.masterByte : WireEndpoint r → Option (BoardId r × Nat × Bool)
  | .input b (.gpio p _) => if r.boards[b].kind = .master then some (b, p / 8, true) else none
  | .output b p => if r.boards[b].kind = .master then some (b, p / 8, false) else none
  | _ => none

def ConsistentMasterDirections (eps : List (WireEndpoint r)) : Prop :=
  ∀ x ∈ eps, ∀ y ∈ eps, ∀ b byte i j,
    x.masterByte = some (b, byte, i) → y.masterByte = some (b, byte, j) → i = j

private abbrev Directions := Std.TreeMap Nat Bool

private def directionsFrom (seen : Directions) : List (WireEndpoint r) → Except String Directions
  | [] => .ok seen
  | ep :: eps =>
    match ep.masterByte with
    | none => directionsFrom seen eps
    | some (b, byte, input) =>
      let key := (WireEndpoint.output b byte).key
      match seen[key]? with
      | none => directionsFrom (seen.insert key input) eps
      | some prev =>
        if prev = input then directionsFrom seen eps
        else .error s!"Master GPIO byte direction conflict: board {b.val}, byte {byte}"

private def checkMasterDirections (eps : List (WireEndpoint r)) : Except String Unit :=
  (directionsFrom ∅ eps).map fun _ => ()

private theorem directionsFrom_sound {eps : List (WireEndpoint r)} {seen out : Directions}
    (h : directionsFrom seen eps = .ok out) :
    (∀ (k : Nat) v, seen[k]? = some v → out[k]? = some v) ∧
    ∀ x ∈ eps, ∀ b byte i, x.masterByte = some (b, byte, i) →
      out[(WireEndpoint.output b byte).key]? = some i := by
  induction eps generalizing seen with
  | nil => simp [directionsFrom] at h; subst out; simp
  | cons x xs ih =>
    rw [directionsFrom] at h
    cases hx : x.masterByte with
    | none =>
      simp only [hx] at h
      exact ⟨(ih h).1, by simpa [hx] using (ih h).2⟩
    | some info =>
      obtain ⟨b, byte, i⟩ := info
      simp only [hx] at h
      split at h
      next absent =>
        obtain ⟨keep, tail⟩ := ih h
        constructor
        · intro k v hv
          apply keep
          rw [Std.TreeMap.getElem?_insert]
          split
          next eq => simp at eq; rw [eq] at absent; simp [hv] at absent
          next => exact hv
        · simp only [List.forall_mem_cons, hx, Option.some.injEq, Prod.mk.injEq]
          exact ⟨by rintro _ _ _ ⟨rfl, rfl, rfl⟩; apply keep; simp, tail⟩
      next prev hit =>
        split at h
        next eq =>
          subst prev
          refine ⟨(ih h).1, ?_⟩
          simp only [List.forall_mem_cons, hx, Option.some.injEq, Prod.mk.injEq]
          exact ⟨by rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact (ih h).1 _ _ hit, (ih h).2⟩
        next => contradiction

/-- Lifecycle operations coalesce identical contracts, except duplicate GPIO
    inputs. Strict wiring verification checks every occurrence before deduplication. -/
def dedupAtoms (atoms : List (BundleAtom r)) : Except String (List (BundleAtom r)) := do
  let mut seen : Std.TreeMap Nat (BundleAtom r) := ∅
  let mut unique := []
  for atom in atoms do
    if let some prev := seen.get? atom.endpointKey then
      if let .readOnly (.input board (.gpio pin _)) := atom then
        throw s!"duplicate GPIO input: board {board.val}, pin {pin}"
      if atom != prev then throw "conflicting contracts on a physical endpoint"
    else
      seen := seen.insert atom.endpointKey atom
      unique := atom :: unique
  let eps := unique.flatMap BundleAtom.endpoints
  checkMasterDirections eps
  unless hasUniqueEndpoints eps do
    throw "overlapping output pins"
  return unique.reverse

class Bundle (rig : outParam Rig) (B : Type) where
  leaves : B → List (BundleAtom rig)
  /-- Relative field paths in declaration or selection order. A bare atom has an empty path. -/
  namedLeaves : B → List (String × BundleAtom rig)
  erase_names (b : B) : (namedLeaves b).map Prod.snd = leaves b

private abbrev Bundle.atom (f : B → BundleAtom r) : Bundle r B :=
  ⟨fun b => [f b], fun b => [("", f b)], fun _ => rfl⟩

instance : Bundle r (TtlOut r) := Bundle.atom .ttlOut

instance : Bundle r (RfChan r) := Bundle.atom .rfChan

instance : Bundle r (RfBank r n) where
  leaves bank := (List.finRange n).map fun k => .rfChan (bank.lane k)
  namedLeaves bank := (List.finRange n).map fun k => (s!"[{k.val}]", .rfChan (bank.lane k))
  erase_names _ := by rw [List.map_map]; rfl

instance : Bundle r (ServoOut r) := Bundle.atom .servoOut

instance : Bundle r (DacOut r) := Bundle.atom .dacOut

instance : Bundle r (TrigIn r) := Bundle.atom fun c => .readOnly (.input c.board c.source)

def Bundle.under [Bundle r B] (field : String) (b : B) : List (String × BundleAtom r) :=
  (namedLeaves b).map fun (path, atom) =>
    (if path.isEmpty || path.startsWith "[" then field ++ path else field ++ "." ++ path, atom)

theorem Bundle.erase_under [Bundle r B] (field : String) (b : B) :
    (under field b).map Prod.snd = leaves b := by
  rw [under, List.map_map]
  exact erase_names b

instance [Bundle r A] [Bundle r B] : Bundle r (A × B) where
  leaves p := Bundle.leaves p.1 ++ Bundle.leaves p.2
  namedLeaves p := Bundle.under "fst" p.1 ++ Bundle.under "snd" p.2
  erase_names _ := by simp only [List.map_append, Bundle.erase_under]

instance [Bundle r B] : Bundle r (List B) where
  leaves := List.flatMap Bundle.leaves
  namedLeaves bs := bs.zipIdx.flatMap fun p => Bundle.under s!"[{p.2}]" p.1
  erase_names bs := by
    simp only [List.map_flatMap, Bundle.erase_under]
    generalize 0 = start
    induction bs generalizing start with
    | nil => rfl
    | cons b bs ih => simp only [List.zipIdx_cons, List.flatMap_cons, ih]

abbrev Bundle.via [Bundle r A] (view : B → A) : Bundle r B :=
  ⟨Bundle.leaves ∘ view, Bundle.namedLeaves ∘ view, fun b => Bundle.erase_names (view b)⟩

def Bundle.endpoints [Bundle r B] (b : B) := (Bundle.leaves b).flatMap BundleAtom.endpoints

def Bundle.verifyDisjoint [Bundle r B] (b : B) :=
  let eps := endpoints b
  hasUniqueEndpoints eps && (checkMasterDirections eps).isOk

theorem Bundle.verifyDisjoint_sound [Bundle r B] {b : B} (ok : verifyDisjoint b = true) :
    PhysicalDisjoint (endpoints b) ∧ ConsistentMasterDirections (endpoints b) := by
  obtain ⟨unique, dirs⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨(uniqueFrom_sound unique).1, ?_⟩
  unfold checkMasterDirections at dirs
  cases h : directionsFrom ∅ (endpoints b) with
  | error => simp [h, Except.map, Except.isOk, Except.toBool] at dirs
  | ok out =>
    intro x hx y hy board byte i j xi yj
    have assigned := (directionsFrom_sound h).2
    exact Option.some.inj ((assigned x hx _ _ _ xi).symm.trans (assigned y hy _ _ _ yj))

namespace BundleDeriving
open Lean Meta Elab Command

syntax "bundle_via" "[" ("." ident),+ "]" : term

private def bundleTerm (fields : Array Ident) : MacroM Term := do
  let mut body ← `([])
  let mut named ← `([])
  for f in fields.reverse do
    let label := Syntax.mkStrLit f.getId.toString
    body ← `(Bundle.leaves b.$f ++ $body)
    named ← `(Bundle.under $label b.$f ++ $named)
  `({ leaves := fun b => $body
      namedLeaves := fun b => $named
      erase_names := by intro b; simp only [List.map_append, Bundle.erase_under, List.map_nil] })

macro_rules
  | `(bundle_via [ $[.$fields:ident],* ]) => bundleTerm fields

structure Shape where
  rig : Term
  target : Term
  params : Array Ident
  paramTypes : Array Term
  fields : Array Ident
  patchFields : Array Ident
  patchTypes : Array Term

/-- Resolve the out-parameter from the same instances used by the generated code.
    Inherited projections are traversed in declaration order, without parent duplicates. -/
def inspect (name : Name) (selected : Option (Array Name))
    (patch? : Option (Name × Name) := none) :
    CommandElabM Shape := liftTermElabM do
  let env ← getEnv
  unless isStructure env name do throwError "expected a structure, got {name}"
  let structureType ← mkConstWithFreshMVarLevels name
  forallTelescope (← inferType structureType) fun args _ => do
    let params ← args.mapM fun x => return mkIdent (← x.fvarId!.getUserName)
    let paramTypes ← args.mapM fun x => do PrettyPrinter.delab (← inferType x)
    let target := mkAppN structureType args
    let targetStx ← `(@$(mkCIdent name) $params*)
    withLocalDeclD `self target fun self => do
      let rigType := mkConst ``Rig
      let param? ← args.findM? fun x => do isDefEq (← inferType x) rigType
      let rig ← param?.elim (mkFreshExprMVar rigType) pure
      let fields := selected.getD (getStructureFieldsFlattened env name false)
      let mut patchFields := #[]
      let mut patchTypes := #[]
      for field in fields do
        let ty ← inferType (← mkProjection self field)
        let readOnly := (← whnf ty).isAppOf ``TrigIn
        let patch := if readOnly then none else patch?
        let cls := (patch.map Prod.fst).getD ``Bundle
        let fieldRig ← mkFreshExprMVar rigType
        let some inst ← synthInstance? (mkApp2 (mkConst cls) fieldRig ty)
          | throwError (m!"{name}.{field} has no compatible {cls} instance; " ++
              "use derive_bundle to select wiring fields")
        unless ← isDefEq rig (← instantiateMVars fieldRig) do
          throwError "{name}.{field} belongs to a different Rig"
        if let some (_, projection) := patch then
          let patchTy := mkApp3 (mkConst projection) rig ty inst
          patchTypes := patchTypes.push (← PrettyPrinter.delab (← whnf patchTy))
          patchFields := patchFields.push (mkIdent field)
      let inferred ← instantiateMVars rig
      if inferred.isMVar then
        throwError "cannot infer Rig for {name}: add a (rig : Rig) parameter"
      let rigStx ← PrettyPrinter.delab inferred
      return ⟨rigStx, targetStx, params, paramTypes, fields.map mkIdent, patchFields, patchTypes⟩

private def deriveLeaves (name : Name) (selected : Option (Array Name) := none) :
    CommandElabM Unit := do
  let s ← inspect name selected
  let body ← liftMacroM (bundleTerm s.fields)
  let params := s.params
  let types := s.paramTypes
  elabCommand <| ← `(instance $[{$params : $types}]* : Bundle $(s.rig) $(s.target) := $body)

elab "derive_bundle" ty:ident "[" fs:("." ident),+ "]" : command => do
  let name ← resolveGlobalConstNoOverload ty
  deriveLeaves name (some (fs.getElems.map fun f => f.raw[1].getId))

initialize
  registerDerivingHandler ``Bundle fun names => do
    for name in names do deriveLeaves name
    return true

end BundleDeriving

end CatSeq
