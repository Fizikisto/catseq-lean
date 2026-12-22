import RTMQ.Conversion.FuncToMachine.Allocate

namespace RTMQ.Lowering.LocalTiming
open RTMQ.IR RTMQ.Spec

/-- These statements have no booked edge or externally supplied wait.
A timed block (including a periodic body) closes every statement separately. -/
private def movable : RTStmt k → Bool
  | .constant .. | .alu .. | .operands .. | .result .. | .readScratch ..
  | .loadDch .. | .storeDch .. => true
  | _ => false

private def writes : RTStmt k → Option Value
  | .constant d _ | .alu _ d .. | .result _ d | .readScratch d _ => some d
  | _ => none

/-- Compare the actual TCS locations. DCH always starts with DCF and
scratch starts with either a selector or GLO into reserved register 18. -/
private def independent (fn : RTFunc k) (r : Reg) (next : RTStmt k) : Bool :=
  let free := fun v => allocValue fn v != some r
  match next with
  | .constant dst _ | .result _ dst => free dst
  | .alu _ dst a b => free dst && !RegisterWrite.reads r (allocOperand fn a) (allocOperand fn b)
  | .operands a b => free a && !RegisterWrite.reads r none (allocOperand fn b)
  | .loadDch .. | .storeDch .. | .readScratch .. => true
  | _ => false

def overlap (fn : RTFunc k) (stmt : RTStmt k) (next : Option (RTStmt k)) :=
  ((writes stmt).bind (allocValue fn)).any fun r => next.any (independent fn r)

theorem read_fenced (fn : RTFunc k) (stmt : RTStmt k)
    (dst : Value) (op : AluOp) (a b : Operand) (r : Reg)
    (producer : (writes stmt).bind (allocValue fn) = some r)
    (read : allocOperand fn a = some (.reg r) ∨ allocOperand fn b = some (.reg r)) :
    overlap fn stmt (some (.alu op dst a b)) = false := by
  rcases read with h|h <;> simp [overlap,producer,independent,RegisterWrite.reads,h]

/-- An immediate consumer must see the complete writeback delay. -/
theorem consumer_ready (fn : RTFunc k) (stmt : RTStmt k) (w : RegisterWrite)
    (dst : Value) (op : AluOp) (a b : Operand)
    (producer : (writes stmt).bind (allocValue fn) = some w.target)
    (read : allocOperand fn a = some (.reg w.target) ∨ allocOperand fn b = some (.reg w.target)) :
    codeCycles (w.code (overlap fn stmt (some (.alu op dst a b)))) = w.ready := by
  rw [read_fenced fn stmt dst op a b w.target producer read,(w.charged false).1]
  exact (w.charged false).2

private def annotate (fn : RTFunc k) : List (RTStmt k) → List (RTStmt k × Bool)
  | [] => []
  | x :: xs => (x,overlap fn x xs.head?) :: annotate fn xs

def plan (fn : RTFunc k) (body : List (RTStmt k)) : List (RTStmt k × Bool) :=
  if 1 < fn.locals && fn.leaf && fn.blocks.size == 1 && body.all movable then
    annotate fn body
  else body.map (·, false)

theorem statements (fn : RTFunc k) (body : List (RTStmt k)) :
    (plan fn body).map Prod.fst = body := by
  unfold plan
  split
  · rename_i h
    clear h
    induction body with
    | nil => rfl
    | cons x xs ih => simp only [annotate,List.map_cons,ih]
  · simp [Function.comp_def]

def step (fn : RTFunc k) (s : AllocState) (p : RTStmt k × Bool) :=
  issueStmt fn p.2 s p.1

/-- The only TCS registers touched by the first DCH or scratch preparation
are the constant mask and the reserved address temporary. -/
theorem allocated_separate (fn : RTFunc k) (v : Value) (h : allocValue fn v = some r) :
    r ≠ 1 ∧ r ≠ 18 := by
  cases v with
  | arg i =>
    cases h
    exact (by decide : ∀ j : Fin 8, argReg j ≠ 1 ∧ argReg j ≠ 18) i
  | localSlot i =>
    cases hf : fn.leaf <;>
      simp [allocValue,hf,Option.bind_eq_some_iff,guard,CallABI.leafBase,CallABI.leafSlots] at h <;>
      obtain ⟨_,hi,rfl⟩ := h <;>
      constructor <;> intro eq <;> have e := congrArg BitVec.toNat eq <;>
      simp [BitVec.toNat_ofNat] at e <;> omega

theorem cache_first (h : Dch.words k address op = some xs) :
    xs.head? = some (.amk dcfAddr (.reg 1) (.imm 0) .next) := by
  cases op <;> simp [Dch.words,Option.bind_eq_some_iff,guard] at h
  all_goals grind [Dch.body]

/-- Both operand latches read during the first instruction. The allocated
step therefore emits exactly the standalone sequence on a dependency. -/
theorem operands_fenced (fn : RTFunc k) (stmt : RTStmt k) (s : AllocState)
    (a : Value) (b : Operand) (r : Reg)
    (producer : (writes stmt).bind (allocValue fn) = some r)
    (read : allocValue fn a = some r ∨ allocOperand fn b = some (.reg r)) :
    step fn s (stmt,overlap fn stmt (some (.operands a b))) = allocStmt fn s stmt := by
  rcases read with h|h <;>
    simp [step,overlap,producer,independent,RegisterWrite.reads,h,allocStmt]

/-- A following scalar instruction cannot reclaim the same destination
in the writeback gap, even when two different values alias one slot. -/
theorem destination_fenced (fn : RTFunc k) (stmt next : RTStmt k) (s : AllocState)
    (r : Reg) (producer : (writes stmt).bind (allocValue fn) = some r)
    (conflict : match next with
      | .constant d _ | .result _ d | .alu _ d .. => allocValue fn d = some r
      | _ => False) :
    step fn s (stmt,overlap fn stmt (some next)) = allocStmt fn s stmt := by
  cases next <;> simp only at conflict <;> try contradiction
  all_goals simp [step,overlap,producer,independent,conflict,allocStmt]

theorem alu_fenced (fn : RTFunc k) (stmt : RTStmt k) (s : AllocState)
    (dst : Value) (op : AluOp) (a b : Operand) (r : Reg)
    (producer : (writes stmt).bind (allocValue fn) = some r)
    (read : allocOperand fn a = some (.reg r) ∨ allocOperand fn b = some (.reg r)) :
    step fn s (stmt,overlap fn stmt (some (.alu op dst a b))) = allocStmt fn s stmt := by
  rw [read_fenced fn stmt dst op a b r producer read]
  rfl


private theorem direct (fn : RTFunc k) :
    Scheduling.Serial.Direct AllocState.cycles (step fn) AllocState.cost (directCost ·.1) :=
  fun h ok => allocStmt_cost h ok

private def mixed (body : List (RTStmt k)) :=
  body.any (fun stmt => stmt matches .loadDch .. | .storeDch .. | .readScratch .. | .spi24 ..)

def allocate (fn : RTFunc k) (initial : AllocState) (body : List (RTStmt k)) :
    Option AllocState :=
  if mixed body then
    Scheduling.Serial.place AllocState.cycles (step fn)
      AllocState.cost (directCost ·.1) (direct fn) initial (plan fn body)
  else (plan fn body).foldlM (step fn) initial

theorem single_accumulator {fn : RTFunc k} {body : List (RTStmt k)} (one : fn.locals = 1)
    (plain : body.any (fun stmt : RTStmt k => stmt matches .loadDch .. | .storeDch .. |
        .readScratch .. | .spi24 ..) = false) (s : AllocState) :
    allocate fn s body = body.foldlM (allocStmt fn) s := by
  simp [allocate,mixed,plain,plan,one,List.foldlM_map,step,allocStmt]

theorem mixed_ordered {fn : RTFunc k} {s u : AllocState} {body : List (RTStmt k)}
    (hasMemory : mixed body)
    (ok : allocate fn s body = some u) :
    Scheduling.Serial.Ordered AllocState.cycles (step fn)
      AllocState.cost s (plan fn body) u := by
  unfold allocate at ok
  rw [ite_eq_left hasMemory] at ok
  exact Scheduling.Serial.place_sound _ _ _ _ _ ok

end RTMQ.Lowering.LocalTiming

namespace RTMQ.Lowering.LeafSlots
open RTMQ.IR

/-- Backwards live intervals in an arithmetic block. A definition kills
the interval before the operands are read, so a last use can share its
result slot. Parameters stay in the ABI bank. -/
private structure Live where
  slots : List (Nat × Nat) := []
  peak : Nat := 0

private def useValue : Value → StateT Live Option Value
  | .arg i => pure (.arg i)
  | .localSlot i => do
    let s ← get
    if let some r := s.slots.lookup i then return .localSlot r
    let some r := (List.range CallABI.leafSlots).find? (fun r => !s.slots.any (·.2 == r)) | failure
    set (⟨(i,r) :: s.slots,max s.peak (r+1)⟩ : Live)
    return .localSlot r

private def define (dst : Value) : StateT Live Option Value := do
  let .localSlot i := dst | failure
  let r ← useValue dst
  modify fun s => {s with slots := s.slots.filter (·.1 != i)}
  return r

private def readOperand : Operand → StateT Live Option Operand
  | .literal n => pure (.literal n)
  | .value v => return .value (← useValue v)

private def rename : RTStmt k → StateT Live Option (RTStmt k)
  | .constant d w => return .constant (← define d) w
  | .alu op d a b => do
    let d ← define d
    return .alu op d (← readOperand a) (← readOperand b)
  | .operands a b => return .operands (← useValue a) (← readOperand b)
  | .result op d => return .result op (← define d)
  | _ => failure

/-- Run at the virtual IR boundary, before frame selection. No rewrites
across effects, already placed regions, block edges or a ninth live slot. -/
def compact (fn : RTFunc k) : RTFunc k := Id.run do
  if fn.locals ≤ 8 then return fn
  let #[b] := fn.blocks | return fn
  let .ret outputs := b.term | return fn
  let some (vs,live) := (outputs.mapM readOperand).run {} | return fn
  let some (rev,final) := (b.body.reverse.mapM rename).run live | return fn
  if !final.slots.isEmpty then return fn
  return {fn with locals := final.peak, blocks := #[{b with body := rev.reverse, term := .ret vs}]}

end RTMQ.Lowering.LeafSlots
