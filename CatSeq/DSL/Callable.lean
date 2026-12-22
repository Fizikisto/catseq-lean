import CatSeq.Analysis.LocalDataflow
import CatSeq.DSL.Builder

namespace CatSeq.Source
open RTMQ.IR Template

/-- A leaf has no nested provider or caller-owned register frame. Admission
must preserve every event and control node, including order and metadata. -/
def Event.asUser : Event r Γ → UserEvent r Γ
  | .external e .. => nomatch e
  | .memory op => .memory op
  | .widthCall p d w gap => .widthCall p d w gap
  | .receive b i id => .receive b i id
  | .publish i b h l => .publish i b h l
  | .arm b => .arm b
  | .sync s => .sync s
  | .loadDA8 c x => .loadDA8 c x
  | .commitDA8 xs => .commitDA8 xs
  | .device op => .device op
  | .stamp n => .stamp n
  | .branch cond => .branch cond
  | .selectStart s => .selectStart s
  | .dynamicBranch cond => .dynamicBranch cond
  | .loopStart k => .loopStart k
  | .loopEnd => .loopEnd
  | .halt => .halt
  | .alternate => .alternate
  | .join => .join

def Block.asUser : Block r Γ → UserBlock r Γ
  | .wait d => .wait d
  | .emit e => .emit e.asUser
  | .pulse c d => .pulse c d
  | .seq x y => .seq x.asUser y.asUser
  | .located pos x => .located pos x.asUser
  | .stage n x => .stage n x.asUser
  | .atTime t x => .atTime t x.asUser
  | .offset h t x => .offset h t x.asUser
  | .par x y => .par x.asUser y.asUser
  | .loop k dt x y => .loop k dt x.asUser y.asUser
  | .select s x y z => .select s x.asUser y.asUser z.asUser
  | .choice p t x y => .choice p t x.asUser y.asUser

def Event.leaf (e : UserEvent r Γ) : Except String { y : Event r Γ // y.asUser = e } :=
  match e with
  | .external op .. => throw (ControlIR.leafError op)
  | .memory op => .ok ⟨.memory op,rfl⟩
  | .widthCall p d w gap => .ok ⟨.widthCall p d w gap,rfl⟩
  | .receive b i id => .ok ⟨.receive b i id,rfl⟩
  | .publish i b h l => .ok ⟨.publish i b h l,rfl⟩
  | .arm b => .ok ⟨.arm b,rfl⟩
  | .sync s => .ok ⟨.sync s,rfl⟩
  | .loadDA8 c x => .ok ⟨.loadDA8 c x,rfl⟩
  | .commitDA8 xs => .ok ⟨.commitDA8 xs,rfl⟩
  | .device op => .ok ⟨.device op,rfl⟩
  | .stamp n => .ok ⟨.stamp n,rfl⟩
  | .branch cond => .ok ⟨.branch cond,rfl⟩
  | .selectStart s => .ok ⟨.selectStart s,rfl⟩
  | .dynamicBranch cond => .ok ⟨.dynamicBranch cond,rfl⟩
  | .loopStart k => .ok ⟨.loopStart k,rfl⟩
  | .loopEnd => .ok ⟨.loopEnd,rfl⟩
  | .halt => .ok ⟨.halt,rfl⟩
  | .alternate => .ok ⟨.alternate,rfl⟩
  | .join => .ok ⟨.join,rfl⟩

def Block.leaf (p : UserBlock r Γ) : Except String { y : Block r Γ // y.asUser = p } :=
  match p with
  | .wait d => .ok ⟨.wait d,rfl⟩
  | .emit e => do
    let e' ← e.leaf
    return ⟨.emit e'.val, by rw [Block.asUser, e'.property]⟩
  | .pulse c d => .ok ⟨.pulse c d,rfl⟩
  | .seq x y => do
    let x' ← x.leaf
    let y' ← y.leaf
    return ⟨.seq x'.val y'.val, by rw [Block.asUser, x'.property, y'.property]⟩
  | .located pos x => do
    let x' ← x.leaf
    return ⟨.located pos x'.val, by rw [Block.asUser, x'.property]⟩
  | .stage n x => do
    let x' ← x.leaf
    return ⟨.stage n x'.val, by rw [Block.asUser, x'.property]⟩
  | .atTime t x => do
    let x' ← x.leaf
    return ⟨.atTime t x'.val, by rw [Block.asUser, x'.property]⟩
  | .offset h t x => do
    let x' ← x.leaf
    return ⟨.offset h t x'.val, by rw [Block.asUser, x'.property]⟩
  | .par x y => do
    let x' ← x.leaf
    let y' ← y.leaf
    return ⟨.par x'.val y'.val, by rw [Block.asUser, x'.property, y'.property]⟩
  | .loop k dt x y => do
    let x' ← x.leaf
    let y' ← y.leaf
    return ⟨.loop k dt x'.val y'.val, by rw [Block.asUser, x'.property, y'.property]⟩
  | .select s x y z => do
    let x' ← x.leaf
    let y' ← y.leaf
    let z' ← z.leaf
    return ⟨.select s x'.val y'.val z'.val, by rw [Block.asUser, x'.property, y'.property, z'.property]⟩
  | .choice p t x y => do
    let x' ← x.leaf
    let y' ← y.leaf
    return ⟨.choice p t x'.val y'.val, by rw [Block.asUser, x'.property, y'.property]⟩

/-- Check scoped operands at definition. Scheduling is a consumer decision. -/
def define (name : String) (params : Parameters)
    (action : Builder r (arguments params) α) [Returns (arguments params) α results] :
    Callable r params results :=
  ⟨⟨name⟩, (do
    if params.length > 8 then throw "at most eight realtime arguments"
    if results.length > 4 then throw "at most four realtime results"
    unless (params.map Prod.fst).Nodup do throw "duplicate realtime argument"
    let (out, source) ← action.run
    let block := (← source.leaf).val
    let body := Body.mk block (Returns.pack (Γ := arguments params) out)
    discard body.checkDataflow
    return body).mapError (fun e => s!"[{name}] {e}")⟩

private def resultRefs (Γ : Scope) (i : Nat) : (ts : List Ty) → Except String (Tuple (Expr Γ) ts)
  | [] => pure ()
  | [t] => do return Expr.ref (← Γ.resolve s!"ret{i}" t)
  | t :: u :: ts => do
    let x := Expr.ref (← Γ.resolve s!"ret{i}" t)
    return (x, ← resultRefs Γ (i+1) (u::ts))

structure Continuation (r : Rig) (params : Parameters) (results : List Ty) (α : Type) where
  callee : Callable r params results
  body : Builder r (resultsScope results) α

/-- Results are operands available to the continuation only. They are
never supplied to the caller as Host values. -/
def Callable.thenDo (c : Callable r params results)
    (k : ∀ {Γ : Scope}, Tuple (Expr Γ) results → Builder r Γ α) :
    Continuation r params results α :=
  ⟨c, ⟨fun ctx => do (k (← resultRefs _ 0 results)).fromContext ctx⟩⟩

end CatSeq.Source
