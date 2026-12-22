import Scheduling.Periodic
import RTMQ.Conversion.FuncToMachine.Periodic
import RTMQ.Conversion.FuncToMachine.Allocate

namespace RTMQ.PeriodicPlacement
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

structure Issue (k : BoardKind) where
  start : Nat
  stop : Nat
  stmt : RTStmt k
  words : List Instr

def issues (fn : RTFunc k) : Except String (Array (Issue k)) := do
  let some body := fn.blocks[0]? | throw "empty periodic projection"
  let mut timeline := #[]
  let mut alloc : AllocState := {}
  for stmt in body.body do
    let some u := allocStmt fn {alloc with words := #[]} stmt | throw "unallocatable periodic instruction"
    unless stmt matches .waitCycles _ | .waitTimer _ do
      timeline := timeline.push ⟨alloc.cycles,u.cycles,stmt,u.words.toList⟩
    alloc := u
  return timeline

/-- Keep the exact word count beside the selected statements. Only
gaps can change size when cutting a stationary interval. -/
private def slice (xs : Array (Issue k)) (lo hi : Nat) : List (RTStmt k) × Nat := Id.run do
  let mut t := lo
  let mut out := #[]
  let mut words := 0
  for x in Scheduling.Periodic.inWindow Issue.start Issue.stop xs lo hi do
    if x.start > t then
      out := out.push (Gap.statement (x.start-t))
      words := words + (Gap.emit .fixed (x.start-t)).length
    out := out.push x.stmt
    words := words + x.words.length
    t := x.stop
  if hi > t then
    out := out.push (Gap.statement (hi-t))
    words := words + (Gap.emit .fixed (hi-t)).length
  return (out.toList,words)

def portion (xs : Array (Issue k)) (lo hi : Nat) := (slice xs lo hi).1

def loopBody (xs : List (RTStmt k)) : Except String (List (RTStmt k)) :=
  -- An output-only peripheral has no result. Drop its unused virtual
  -- destination before assigning the three private loop registers.
  xs.mapM fun stmt => do
    match stmt with
    | .peripheralPart op _ tmp part => return RTStmt.peripheralPart op (.arg 0) tmp part
    | .selectTone .. | .stageRows .. | .waitTimer .. | .waitCycles .. => return stmt
    | _ => throw "unexpected value-producing instruction in static periodic projection"

/-- Measure the normalized, output-only allocation once. Both the
CALL trims and the stationary cut consume these exact issues. -/
structure Measured (fn : RTFunc k) where
  private mk ::
  rows : Array (Issue k)
  single : fn.blocks.size = 1
  selected : ∃ first ops, fn.blocks[0]? = some first ∧ loopBody first.body = .ok ops ∧
    issues {fn with locals := 0, blocks := #[{first with body := ops}]} = .ok rows

def measure (fn : RTFunc k) : Except String (Measured fn) := do
  if h : fn.blocks.size = 1 then
    let first := fn.blocks[0]'(by omega)
    match sel : loopBody first.body with
    | .error e => throw e
    | .ok ops =>
      match placed : issues {fn with locals := 0, blocks := #[{first with body := ops}]} with
      | .error e => throw e
      | .ok rows => return ⟨rows,h,first,ops,by simp [first,h],sel,placed⟩
  throw "expected a static periodic output sequence"

def Measured.boundarySlack {fn : RTFunc k} (m : Measured fn) (finish : Nat) :=
  (m.rows[0]?.elim finish (·.start), finish - m.rows.back?.elim 0 (·.stop))

private def selectCut (xs : Array (Issue k)) (lo p : Nat) :
    Option ((form : LoopFooter) × {a // Scheduling.Periodic.Safe Issue.start Issue.stop Issue.words
      xs lo p form.cycles a}) := do
  let find := Scheduling.Periodic.find Issue.start Issue.stop Issue.words xs lo p
  if let some a := find LoopFooter.direct.cycles then
    let words := (slice xs a.val (a.val+p-LoopFooter.direct.cycles)).2
    if LoopFooter.fits words then return ⟨.direct,a⟩
  return ⟨.viaJump,← find LoopFooter.viaJump.cycles⟩

/-- Four neighboring source periods suffice to distinguish cold entry, a
    stationary interior and the final drain. The control gap is selected from
    actual free intervals. Its size is independent of the target address. -/
def foldPeriods {fn : RTFunc k} (m : Measured fn) (n p lead finish trimFront trimBack : Nat) : Except String (RTFunc k) := do
  unless 3 ≤ n && n < 2^32 do throw "expected a bounded periodic count"
  let xs := m.rows
  let some ⟨form,cut⟩ := selectCut xs (lead+p) p
    | throw s!"period={p} has no stationary local control window"
  let a := cut.val
  let b := a+p
  let c := b+p
  -- The fourth sample ends at the final commit, without speculative writes.
  return ⟨0,0,#[
    ⟨0,portion xs trimFront a,.goto ⟨1,[]⟩⟩,
    ⟨0,portion xs a (b-form.cycles),.countBack (n-2) p⟩,
    ⟨0,portion xs c (finish-trimBack),.ret []⟩]⟩

/-- Folding retains a cut through the actual allocated issues with
matching instruction words and three non-overlapping control gaps.
This fact does not certify execution of the counted backedge. -/
theorem folded {fn result : RTFunc k} {m : Measured fn} {n p lead finish front back}
    (ok : foldPeriods m n p lead finish front back = .ok result) :
    3 ≤ n ∧ n < 2^32 ∧ fn.blocks.size = 1 ∧ ∃ original ops xs, ∃ form : LoopFooter, ∃ a,
      fn.blocks[0]? = some original ∧ loopBody original.body = .ok ops ∧
      issues {fn with locals := 0,blocks := #[{original with body := ops}]} = .ok xs ∧
      Scheduling.Periodic.Safe Issue.start Issue.stop Issue.words xs (lead+p) p form.cycles a ∧
      result = ⟨0,0,#[
        ⟨0,portion xs front a,.goto ⟨1,[]⟩⟩,
        ⟨0,portion xs a (a+p-form.cycles),.countBack (n-2) p⟩,
        ⟨0,portion xs (a+p+p) (finish-back),.ret []⟩]⟩ := by
  unfold foldPeriods at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok
  case isFalse => contradiction
  rename_i count
  simp at count
  split at ok <;> try contradiction
  rename_i form cut addr
  cases ok
  obtain ⟨original,ops,found,selected,material⟩ := m.selected
  exact ⟨count.1,count.2,m.single,original,ops,m.rows,form,cut.val,found,selected,material,cut.property,rfl⟩

end RTMQ.PeriodicPlacement
