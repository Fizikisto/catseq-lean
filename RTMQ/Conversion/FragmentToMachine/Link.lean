import RTMQ.Conversion.FragmentToMachine.Object
import RTMQ.Linking.Relocation

namespace RTMQ.Fragment
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

abbrev Entry (r : Rig) := (i : BoardId r) → IslandChecker.State r.boards[i].kind

structure Boundary (r : Rig) where
  elapsed : Nat
  facts : Facts r
  previous : BoardId r → Resources
  period : Nat

variable {r : Rig}

def initial (entry : Entry r) : Except String (Boundary r) := do
  let some first := (List.finRange r.boards.size).head? | throw "empty fragment rig"
  for i in List.finRange r.boards.size do
    let s := entry i
    unless s.pc == 0 && s.wallClock == (entry first).wallClock && s.wallClock == s.fetchAt && s.ext.deadline.isNone &&
        s.holdAt.isNone && !s.pendingResume && !s.resumeMisaligned && s.toCoreState.excClean &&
        s.chiStaged.isNone && s.gloStaged.isNone && settled r.boards[i].kind s do
      throw s!"invalid fragment entry on board {i.val}"
  return ⟨0,fun i => some (outputs _ (entry i).ext.board),
    fun i => ⟨(entry i).stk,(entry i).rsm,{}, {},false⟩,0⟩

def checkResources (s : Boundary r) (obj : Compiled r) : Except String Unit := do
  let current := fun i => (obj.payload.board i).resources
  for i in List.finRange r.boards.size do
    unless (s.previous i).compatible (current i) s.period do
      throw s!"{obj.name}: incompatible resources on board {i.val}"

def advance (s : Boundary r) (obj : Compiled r) : Except String (Boundary r) := do
  let facts ← obj.payload.contract.apply s.facts
  checkResources s obj
  let current := fun i => (obj.payload.board i).resources
  let t := obj.payload.time
  return ⟨t.next s.elapsed, facts, current, t.duration⟩

structure LinkedBoard where
  symbols : SymTab
  words : Array Word

structure Linked (r : Rig) where
  board : BoardId r → LinkedBoard
  boundary : Boundary r

def blocks (parts : List (Compiled r)) (i : BoardId r) : Array LinkBlock :=
  (parts.zipIdx.map fun (obj,base) =>
    let b := (obj.payload.board i).block
    {b with term := b.term.relocate base}).toArray.push ⟨[],.haltHold⟩

private def place (parts : List (Compiled r)) (exit : Boundary r) : Except String (Linked r) := do
  let mut boards := #[]
  for i in List.finRange r.boards.size do
    let some (symbols,words) := linkProgram (blocks parts i)
      | throw s!"fragment relocation failed on board {i.val}"
    boards := boards.push (⟨symbols,words⟩ : LinkedBoard)
  return ⟨← participants r boards,exit⟩

/-- Consume only compiled sections. Place a single terminal hold after
    all zero-word fallthrough edges, including on idle participants. -/
def link (entry : Entry r) (parts : List (Compiled r)) : Except String (Linked r) := do
  let exit ← parts.foldlM advance (← initial entry)
  place parts exit

/-- One replaceable section. The duration interval constrains admission
    only. Unmentioned output requirements are unconstrained. -/
structure BodyContract (r : Rig) where
  minimum : Nat
  maximum : Nat
  ordered : minimum ≤ maximum
  allowed : BoardId r → Bool
  requires : Facts r := fun _ => none
  ensures : Facts r := fun _ => none

structure SerialTemplate (r : Rig) where
  private mk ::
  before : Compiled r
  contract : BodyContract r
  after : Compiled r
  private cut : Boundary r

/-- Validate the fixed prefix once for this installation entry. The suffix
    may depend on the actual replacement's output facts. -/
def SerialTemplate.create (entry : Entry r) (before : Compiled r) (contract : BodyContract r)
    (after : Compiled r) : Except String (SerialTemplate r) := do
  let cut ← advance (← initial entry) before
  unless Entails cut.facts contract.requires do throw "unmet body precondition"
  return ⟨before,contract,after,cut⟩

structure Filled (r : Rig) where
  image : Linked r
  bodyOrigin : Nat
  suffixOrigin : Nat

def SerialTemplate.fill (t : SerialTemplate r) (body : Compiled r) :
    Except String (Filled r) := do
  let duration := body.payload.time.duration
  unless t.contract.minimum ≤ duration && duration ≤ t.contract.maximum do
    throw s!"{body.name}: duration outside replacement range"
  for i in List.finRange r.boards.size do
    if (body.payload.board i).resources.touchesOutputs && !t.contract.allowed i then
      throw s!"{body.name}: output on reserved board {i.val}"
  let next ← advance t.cut body
  unless Entails next.facts t.contract.ensures do throw s!"{body.name}: unmet body postcondition"
  let exit ← advance next t.after
  let image ← place [t.before,body,t.after] exit
  return ⟨image,t.cut.elapsed,next.elapsed⟩

/-- Independent offline validation. Execute up to the unique terminal
    hold and compare the resulting state with the composed contract. -/
def Linked.verify (image : Linked r) (entry : Entry r) : Except String Unit := do
  for i in List.finRange r.boards.size do
    let words := (image.board i).words
    let some u := runImage words (words.size-1) (entry i)
      | throw s!"fragment replay failed on board {i.val}"
    unless u.pc == words.size-1 && words.back? == some (encode (.nop .hold)) &&
        u.wallClock == (entry i).wallClock + image.boundary.elapsed &&
        u.stk == (entry i).stk && u.rsm == (entry i).rsm &&
        settled r.boards[i].kind u &&
        image.boundary.facts i == some (outputs r.boards[i].kind u.ext.board) do
      throw s!"fragment exit mismatch on board {i.val}"

end RTMQ.Fragment
