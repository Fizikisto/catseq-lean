import RTMQ.Dialect.Schedule.RigidIsland
import RTMQ.Conversion.FuncToMachine.FuncCode
import RTMQ.Conversion.FuncToMachine.LocalTiming

namespace RTMQ.Observation
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

abbrev LocalEffect := Nat → IslandObservation → IslandObservation

private def projectable : (k : BoardKind) → BoardOp k → Bool
  | .master,.ttlWrite .. | .rwg _,.rwgStage .. | .rwg _,.rwgCommit .. | .rwg _,.ttlWrite ..
  | .rwg _,.pdmWrite .. | .rsp,.extDio .. | .rsp,.dacInp .. | .rsp,.servo .. | .rsp,.extDds .. | .rsp,.extAdc .. => true
  | _,_ => false

private def projection (k : BoardKind) (offset : Nat) : PeripheralSemantics k LocalEffect where
  step op previous := do
    guard (projectable k op)
    return (fun issue obs => projectOp k (issue+offset) (previous issue obs) op,none)
  toneWrite idx addr word previous := do
    let n := addr.toNat-pofAddr.toNat
    if h : n < 11 then
      let row : Fin 11 := ⟨n,h⟩
      return fun issue obs =>
        let out := previous issue obs
        {out with rf := out.rf.map fun rf =>
          {rf with tones := rf.tones.set row (rf.tones[row].set idx word)}}
    else none

private abbrev Evaluation := ReferenceState LocalEffect → Option (ReferenceState LocalEffect)

/-- Freeze issue offsets during registration. Binding arguments only runs
the resulting reference operations, without allocation or block lookup. -/
private def projectBlock (fn : RTFunc k) (b : RTBlock k) (start : Nat) (alloc : AllocState) :
    Option Evaluation := do
  let mut steps := #[]
  let mut placement := alloc
  for item in LocalTiming.plan fn b.body do
    let stmt := item.1
    placement ← LocalTiming.step fn placement item
    -- Projectable outputs end in the issue instruction. Reads with
    -- trailing interlocks have no LocalEffect and projection rejects them.
    let io := projection k (start + placement.cycles - 1)
    steps := steps.push (fun state => referenceStmt io state stmt)
  return fun state => steps.foldlM (fun s step => step s) state

private def transfer (s : ReferenceState LocalEffect) (e : BlockEdge) :
    Option (ReferenceState LocalEffect) := do
  let args ← e.args.mapM s.registers.operand
  return {s with registers.args := Vector.ofFn fun i => args[i.val]?}

abbrev Effect := List Word → Option LocalEffect

private def initial (arity locals : Nat) (args : List Word) : Option (ReferenceState LocalEffect) := do
  guard (arity == args.length)
  return {registers := ⟨Vector.ofFn (fun i => args[i.val]?),Array.replicate locals none⟩
          peripheral := fun _ obs => obs}

private def armEffect (fn : RTFunc k) (blocks : Array LinkBlock)
    (start : Nat) (taken : Bool) (edge : BlockEdge) : Option Evaluation := do
  let block ← fn.blocks[edge.target]?
  let head ← blocks[1]?
  let trampoline ← blocks[if taken then 3 else 2]?
  let arm ← blocks[if taken then 4 else 5]?
  let armStart := start + head.elapsed taken + trampoline.elapsed taken
  let branch ← projectBlock fn block armStart {}
  let .goto next := block.term | none
  let tail ← projectBlock fn (← fn.blocks[next.target]?) (armStart + arm.elapsed taken) {}
  return fun state => do
    let t ← branch (← transfer state edge)
    tail (← transfer t next)

/-- Specialize reference semantics to the provider's allocation and paths.
Live inputs still require an explicit observation contract. -/
def compileEffect (fn : RTFunc k) (code : FuncCode k) : Option Effect := do
  let first ← fn.blocks[0]?
  let enter := initial first.params.val fn.locals
  if let some loop := code.periodic? then
    let head ← projectBlock fn first PeriodicCode.firstIssue {}
    let steady ← projectBlock fn (← fn.blocks[1]?) 0 {}
    let tail ← projectBlock fn (← fn.blocks[2]?) 0 {}
    let firstCycle := PeriodicCode.firstIssue + codeCycles loop.entryWords
    let count := loop.count
    let period := loop.period
    return fun args => do
      let state ← enter args
      let a ← head state
      let b ← steady state
      let c ← tail state
      return fun issue obs =>
        let after := count.fold (fun j _ acc =>
          b.peripheral (issue+firstCycle+j*period) acc) (a.peripheral issue obs)
        c.peripheral (issue+firstCycle+count*period) after
  let start := CallABI.entry fn.leaf
  let alloc := if fn.leaf then ({} : AllocState) else ({} : AllocState).wait 2
  let head ← projectBlock fn first start alloc
  if code.isoBody?.isSome then
    return fun args => do return (← head (← enter args)).peripheral
  let d ← code.diamond?
  let .branch cond y n := first.term | none
  let yes ← armEffect fn d.blocks start true y
  let no ← armEffect fn d.blocks start false n
  return fun args => do
    let s ← head (← enter args)
    let branch := if (← s.registers.read cond) != 0 then yes else no
    return (← branch s).peripheral

end RTMQ.Observation
