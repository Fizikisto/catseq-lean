import RTMQ.Assembly.Builder

namespace RTMQ.Assembly
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

def mark : Code Nat := do
  finish (.fallthrough ((← here)+1))
  here

/-- Fill the one-time entry gap and the two waits around a commitment.
Neither the loop label nor any branch target changes. -/
def fillLoopGaps (head edge : Nat) (entryPad before after : List Instr) : Code Unit :=
  modify fun state =>
    let blocks := state.blocks.modify (head-1) fun b => {b with body := b.body ++ entryPad}
    let pending := state.pending.extract 0 edge ++ before.toArray ++
      state.pending.extract edge ++ after.toArray
    {state with blocks,pending}

def patchEdge (index : Nat) (edge : RelocTerm) : Code Unit :=
  modify fun s => {s with blocks := s.blocks.modify index fun b => {b with term := edge}}

/-- A compact decision has a full comparison mask. A padded decision
uses identical entry and exit transfers. -/
inductive Decision where
  | mask
  | padded

namespace Decision

def test (d : Decision) (condition : Reg) (site : Nat) : RelocTerm :=
  .skipIf condition site (d matches .padded)

theorem balanced (flag : Reg) (site a b : Nat) :
    termCycles (padded.test flag site) true + termCycles (.jumpAbs a) true =
    termCycles (padded.test flag site) false + termCycles (.jumpAbs b) false := rfl

end Decision

private def splitMask (d : Decision) (condition : Reg) : Code Nat := do
  let i ← here
  finish (d.test condition i)
  finish (.jumpAbs 0)
  return i + 1

/-- The callbacks own deadline padding and state joins. The assembler owns
all labels including the two extra transfers for a balanced decision. -/
def choose (d : Decision) (condition : Reg)
    (yes no : Nat → Nat → Code α) : Code (α × α) := do
  let site ← here
  let alternative ← splitMask d condition
  let edge := RelocTerm.jumpAbs (site+3)
  let exitCost := termCycles edge true
  let balanced := d matches .padded
  if balanced then finish edge
  let enter := termCycles (d.test condition site) true + if balanced then exitCost else 0
  let left ← yes enter exitCost
  let skip ← here
  finish (.jumpAbs 0)
  patchEdge alternative (.jumpAbs (← here))
  let right ← no (termCycles (d.test condition site) false + exitCost) (if balanced then exitCost else 0)
  if balanced then finish (.jumpAbs ((← here)+1))
  else discard mark
  patchEdge skip (.jumpAbs (← here))
  return (left,right)

-- Only the predicate skip is relative; its displacement is independent of body size.
def whenMask (condition : Reg) (body : Code α) : Code α := do
  let skip ← splitMask .mask condition
  let result ← body
  patchEdge skip (.jumpAbs (← mark))
  return result

/-- Carry static metadata from the header into the body and out of
the loop without adding a machine transfer. -/
def loopWhileWith (test : Code (Reg × α)) (body : α → Code β) : Code β := do
  let start ← mark
  let (flag,info) ← test
  whenMask flag do
    let result ← body info
    finish (.jumpAbs start)
    return result

def loopWhile (test : Code Reg) (body : Code Unit) : Code Unit :=
  loopWhileWith (do return (← test,())) fun _ => body

def repeatBody (body : Code α) :
    Code (Nat × RelocTerm × α) := do
  let start ← mark
  let result ← body
  let back := RelocTerm.jumpAbs start
  finish back
  return (start,back,result)

end RTMQ.Assembly
