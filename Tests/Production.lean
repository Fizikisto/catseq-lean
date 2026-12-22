import Lean

/-! ADR 30. Check the transitive kernel graph at permanent stage boundaries.
An opaque wrapper, a generated constructor or a compiler replacement is an
edge too. Parameter checks also visit proof bodies. -/
open Lean
namespace Production

abbrev Graph := Std.HashMap Name (Array Name)

def downstream (reverse : Graph) (roots : NameSet) : NameSet := Id.run do
  let mut work := roots.toList
  let mut seen := roots
  while let dep :: tail := work do
    work := tail
    for caller in reverse.getD dep #[] do
      unless seen.contains caller do
        seen := seen.insert caller
        work := caller :: work
  return seen

def graph (env : Environment) (modules : Array (Name × Array ConstantInfo))
    (valuesOnly := false) : Graph := Id.run do
  let mut reverse : Graph := {}
  let replacements := (Compiler.CSimp.ext.getState env).map
  for (_, constants) in modules do
    for info in constants do
      -- Stage ownership includes type and constructor dependencies.
      -- The family guard follows executable and proof *values*. Reading a
      -- field of a dependent certificate does not run its checked producer.
      let mut deps := #[info.name]
      if valuesOnly then
        if let some body := info.value? (allowOpaque := info matches .opaqueInfo _) then
          deps := body.getUsedConstants
      else
        if info matches .thmInfo _ then continue
        deps := info.getUsedConstantsAsSet.toArray.push info.name
      if let some target := Compiler.getImplementedBy? env info.name then
        deps := deps.push target
      if let some rewrite := replacements.find? info.name then
        deps := deps.push rewrite.toDeclName
      for dep in deps do
        reverse := reverse.insert dep ((reverse.getD dep #[]).push info.name)
  return reverse

/-- The raw target control constructors are used by RTProgram machine
fixtures. A production lowering cannot re-enter them even through a wrapper. -/
private def targetOnly := [
  `CatSeq.CompileM.constBranch, `CatSeq.CompileM.repeatUntil,
  `CatSeq.CompileM.resyncBarrier, `CatSeq.CompileM.masterCall,
  `CatSeq.SubM.countLoop, `CatSeq.CompileM.Core.atTime]

private abbrev Modules := Array (Name × Array ConstantInfo)

private def inspect (env : Environment) (modules : Modules)
    (sites : List (Name × Name)) (raw : List Name)
    (boundaries : List (Name × List Name)) (selection : Name) : Except String Unit := do
  let reverse := graph env modules
  for (caller,target) in sites do
    let roots := reverse.fold (fun ns dep _ =>
      if target == privateToUserName dep then ns.insert dep else ns) ({} : NameSet)
    let reached := downstream reverse roots
    for helper in reached do
      if roots.contains helper || privateToUserName helper == caller then continue
      for user in reverse.getD helper #[] do
        if privateToUserName user == caller then
          throw s!"{caller} reaches {target} indirectly via {helper}"
  let users := downstream reverse (NameSet.ofList raw)
  for n in users do
    unless raw.any (fun t => (privateToUserName t).isPrefixOf (privateToUserName n)) do
      throw s!"production reaches raw machine control via {n}"
  for (family, stages) in boundaries do
    let roots := reverse.fold (fun ns dep _ =>
      if family.isPrefixOf (privateToUserName dep) then ns.insert dep else ns) ({} : NameSet)
    let closure := downstream reverse roots
    for (mod,constants) in modules do
      if (`Pipeline.RTMQ.Deployment).isPrefixOf mod then
        if stages.contains mod then continue
      else if stages.any (·.isPrefixOf mod) then continue
      for info in constants do
        -- Point.Executes quantifies over BoardSelection.Input to state the
        -- shared device history. Only a proposition may use it here.
        if mod == `Pipeline.RTMQ.Observation.PointDevices && family == selection &&
            info.type.getForallBody.isProp then continue
        if closure.contains info.name then throw s!"{mod} reaches {family} through {info.name}"

private def stages : List (Name × List Name) := [
      (`CatSeq.CompileM,[`Conversion.CatSeqToRTMQ.Indexed,`Conversion.CatSeqToRTMQ.Control,
        `Pipeline.RTMQ.Concrete,`Pipeline.RTMQ.Domain,`Pipeline.RTMQ.Observation,`Pipeline.RTMQ.Experiment,
        `Pipeline.RTMQ.Parameters,`Pipeline.RTMQ.Deployment.Compile,`Pipeline.RTMQ.Deployment.Placement,
        `Pipeline.RTMQ.Deployment.Publication,`Pipeline.RTMQ.Deployment.Receiver,`Pipeline.RTMQ.Fragment,`Pipeline.RTMQ.Bootstrap,
        `Pipeline.RTMQ.Exports]),
      (`CatSeq.SubM,[`Conversion.CatSeqToRTMQ.Device,`Conversion.CatSeqToRTMQ.Func,
        `Conversion.CatSeqToRTMQ.Indexed,`Conversion.CatSeqToRTMQ.Control,
        `Pipeline.RTMQ.Concrete,`Pipeline.RTMQ.Domain,`Pipeline.RTMQ.Experiment,
        `Pipeline.RTMQ.Parameters,`Pipeline.RTMQ.Deployment.Compile,`Pipeline.RTMQ.Deployment.Placement,
        `Pipeline.RTMQ.Deployment.Publication,`Pipeline.RTMQ.Deployment.Receiver,`Pipeline.RTMQ.Fragment,`Pipeline.RTMQ.Bootstrap,
        `Pipeline.RTMQ.Exports]),
      (`CatSeq.Source.BoardSelection,[`Conversion.CatSeqToRTMQ.Schedule,`Conversion.CatSeqToRTMQ.Host,
        `Pipeline.RTMQ.Host,`Pipeline.RTMQ.Onboard])]

def verify (env : Environment) (sites : List (Name × Name)) : Except String Unit := do
  let mut modules := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`CatSeq,`Scheduling,`RTMQ,`Conversion,`Pipeline].contains mod.getRoot then
      modules := modules.push (mod,data.constants)
  inspect env modules sites targetOnly stages `CatSeq.Source.BoardSelection

-- Count occurrences in the syntax tree. A set of referenced constants
-- cannot distinguish two calls with identical arguments.
private def count (n : Name) : Expr → Nat
  | .const k _ => if privateToUserName k == n then 1 else 0
  | .app f a => count n f + count n a
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => count n b
  | .letE _ _ v b _ => count n v + count n b
  | _ => 0

-- A variable referenced only by dead let bindings contributes no value.
private def live (i : Nat) : Expr → Bool
  | .bvar k => i == k
  | .letE _ _ v b _ => live (i+1) b || (live 0 b && live i v)
  | .app f a => live i f || live i a
  | .lam _ _ b _ => live (i+1) b
  | .mdata _ b | .proj _ _ b => live i b
  | _ => false

private def receives (k : Expr) :=
  match k.consumeMData with
  | .lam _ _ body _ => live 0 body
  | f => f.isAppOf ``Prod.snd || f.isAppOf ``Prod.fst

def once (env : Environment) (n : Name) (body : Expr) : Bool :=
  count n body == 1 && (body.find? fun e => Id.run do
    if let .letE _ _ v b _ := e then return !live 0 b && count n v > 0
    unless e.isApp do return false
    let .app _ left := e.appFn! | return false
    if e.isAppOfArity ``Bind.bind 6 || e.isAppOfArity ``Except.bind 5 then
      return count n left > 0 && !receives e.appArg!
    if e.isAppOfArity ``SeqRight.seqRight 6 then return count n left > 0
    if e.isAppOfArity ``Functor.map 6 || e.isAppOfArity ``Except.map 5 then
      return count n e.appArg! > 0 && !receives left
    if let some m := Meta.isMatcherAppCore? env e then
      -- Require explicit bind at these seams. Matching the status alone
      -- leaves no syntactic evidence that the success payload was consumed.
      return (e.getAppArgs.extract (m.numParams+1) (m.numParams+1+m.numDiscrs)).any
        (fun v => count n v > 0)
    return false).isNone

namespace Probe
private def source := true
private opaque wrapper : Bool := source
private def indirect := wrapper
private def build (x : Nat) : Except String Nat := .ok x
private def used (x : Nat) := do return (← build x)+1
private def discarded (x : Nat) := do
  let _ ← build x
  return x
private def alias (x : Nat) := do
  let r ← build x
  let _ := r
  return x
private def seqRight (x : Nat) := build x *> pure x
private def direct (x : Nat) := (build x).bind (fun _ => .ok x)
private def mapped (x : Nat) := (build x).map (fun _ => x)
private def functor (x : Nat) := Functor.map (fun _ => x) (build x)
private def constK (x : Nat) := Bind.bind (build x) (Function.const Nat (pure x))
private def status (x : Nat) : Except String Nat :=
  match build x with | .ok _ => .ok x | .error e => .error e
private def twice (x : Nat) := do return (← build x)+(← build x)
private def fabricated (x : Nat) : Except String Nat := .ok x
private opaque wrapped (x : Nat) : Except String Nat := build x
private def duplicate (x : Nat) := do return (← build x)+(← wrapped x)
private structure Payload where
  value : Bool
private structure Envelope where
  payload : Payload
private def touch (_ : Envelope) := true
private def claim (x : Payload) : Prop := x.value = true

run_cmd do
  let env ← getEnv
  for n in [``used,``discarded,``alias,``seqRight,``direct,``mapped,``functor,``constK,``status,``twice,``fabricated] do
    let some body := (← getConstInfo n).value? | throwError "missing fixture"
    unless once env (privateToUserName ``build) body == (n == ``used) do
      throwError "producer guard failed at {n}"
  let infos ← #[``source,``wrapper,``indirect,``build,``wrapped,``duplicate,``Payload,``Payload.mk,
    ``Envelope,``Envelope.mk,``touch,``Lean.Expr.foldConsts,``List.map].mapM getConstInfo
  let some impl := Compiler.getImplementedBy? env ``Lean.Expr.foldConsts
    | throwError "missing native replacement fixture"
  let fixtures := #[ (`Test,infos) ]
  let payload := privateToUserName ``Payload
  let check := inspect env fixtures
  let site := (privateToUserName ``duplicate,privateToUserName ``build)
  unless (check [] [] [] payload).isOk && !(check [site] [] [] payload).isOk do
    throwError "missed indirect duplicate"
  for raw in [``source,impl,``List.mapTR] do
    if (check [] [raw] [] payload).isOk then throwError "raw wrapper escaped via {raw}"
  let blocked := [(payload, [`Test])]
  for (family,allowed) in stages do
    if family == `CatSeq.CompileM || family == `CatSeq.SubM then
      for mod in [`Pipeline.RTMQ.Deployment.Installation,`Pipeline.RTMQ.Deployment.Receiver.New] do
        if (inspect env (fixtures.push (mod,#[← getConstInfo ``touch])) [] []
            [(payload,`Test :: allowed)] payload).isOk then throwError "deployment escaped through {mod}"
  let leak ← getConstInfo ``touch
  let prop ← getConstInfo ``claim
  let point := `Pipeline.RTMQ.Observation.PointDevices
  for (mod,c,want) in [(point,prop,true),(point,leak,false),(`Other,prop,false)] do
    let actual := inspect env (fixtures.push (mod,#[c])) [] [] blocked payload
    unless actual.isOk == want do throwError "incorrect stage verdict for {mod} {c.name}"
  let rev := graph env fixtures
  let users := downstream rev (NameSet.ofList [``Payload])
  unless users.contains ``Envelope && users.contains ``touch &&
      (Expr.proj ``Payload 0 (.bvar 0)).getUsedConstants.contains ``Payload do
    throwError "missing constructor or projection dependency"

end Probe
end Production
