import CatSeq.Wiring
import CatSeq.DSL.Pulses

namespace CatSeq
open RTMQ.Spec RTMQ.IR

class PatchableBundle (r : outParam Rig) (B : Type) where
  Patch : Type
  applyPatch : {V : Source.Ty → Type} → {m : Type → Type} → [MonadDevice r V m] → B → Patch → m Unit

def Bundle.set [p : PatchableBundle r B] [MonadDevice r V m] (b : B) (patch : p.Patch) : m Unit :=
  p.applyPatch b patch

instance : PatchableBundle r (TtlOut r) where
  Patch := Bool
  applyPatch c v := MonadDevice.emitStatic (.ttl c v)

instance : PatchableBundle r (RfChan r) where
  Patch := TonePatch
  applyPatch := RfChan.update

instance : PatchableBundle r (RfBank r n) where
  Patch := Array TonePatch
  applyPatch := RfBank.updateArray

instance : PatchableBundle r (DacOut r) where
  Patch := BitVec 20
  applyPatch c v := MonadDevice.emitStatic (.dac c v)

namespace BundleDeriving
open Lean Meta Elab Command

initialize patchLiteralAttr : TagAttribute ←
  registerTagAttribute `bundle_patch_literal "Allow an optional patch to use a structure literal."

/-- In a generated patch every field is optional. Supply the payload's expected
    type to unannotated nested record, array and numeric literals. Typed values
    and explicit options use ordinary Lean elaboration. -/
@[term_elab Lean.Parser.Term.structInst]
def elabPatchLiteral : Term.TermElab := fun stx expected? => do
  let `({ $[$srcs?,* with]? $fields,* $[..%$ell?]? $[: $ty?]? }) := stx
    | throwUnsupportedSyntax
  let type ← patchRecordType expected? srcs?
  let some name := type.getAppFn.constName? | throwUnsupportedSyntax
  unless patchLiteralAttr.hasTag (← getEnv) name do throwUnsupportedSyntax
  let fields ← fields.getElems.mapM fun field => do
    let `(Parser.Term.structInstField| $id:ident := $value) := field | return ⟨field⟩
    let record := value.raw.isOfKind ``Parser.Term.structInst ||
      (value.raw.isOfKind choiceKind && value.raw.getArgs.any (·.isOfKind ``Parser.Term.structInst))
    if record || value.raw.isOfKind ``«term#[_,]» || value.raw.isNatLit?.isSome then
      `(Parser.Term.structInstField| $id:ident := some $value)
    else return ⟨field⟩
  let record ← `({ $[$srcs?,* with]? $fields,* $[..%$ell?]? $[: $ty?]? })
  Term.StructInst.elabStructInst record (some type)

private def derivePatch (name : Name) : CommandElabM Unit := do
  let s ← inspect name none (some (``PatchableBundle, ``PatchableBundle.Patch))
  let params := s.params
  let types := s.paramTypes
  let fields := s.patchFields
  let patchTypes := s.patchTypes
  let relative := (privateToUserName name).replacePrefix (← getCurrNamespace) .anonymous
  let patchName := mkIdent (relative ++ `Patch)
  let setter := mkIdent (relative ++ `set)
  elabCommand <| ← `(@[bundle_patch_literal] structure $patchName $[($params : $types)]* where
    $[($fields : Option $patchTypes := none)]*)
  let patchTy ← `($patchName $params*)
  let mut updates ← `(pure ())
  for f in fields.reverse do
    updates ← `(do
      if let some value := p.$f then Bundle.set b.$f value
      $updates:term)
  elabCommand <| ← `(instance $[{$params : $types}]* :
      PatchableBundle $(s.rig) $(s.target) where
    Patch := $patchTy
    applyPatch b p := $updates)
  elabCommand <| ← `(abbrev $setter $[{$params : $types}]* {m : Type → Type}
      {V : Source.Ty → Type} [MonadDevice $(s.rig) V m] (b : $(s.target)) (p : $patchTy) : m Unit := Bundle.set b p)

initialize
  registerDerivingHandler ``PatchableBundle fun names => do
    for name in names do derivePatch name
    return true

end BundleDeriving

end CatSeq
