import RTMQ.Conversion.FuncToMachine.RegisterWrite
import RTMQ.Contracts.RegisterWindow
import RTMQ.Dialect.Func.Expr
import RTMQ.Dialect.Func.RTFunc
import RTMQ.Machine.Words
import RTMQ.Linking.Linker

namespace RTMQ.Assembly
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

/-- The driver deduplicates by exact output expressions. The arithmetic
    compiler uses a fixed index because the destination is supplied at link
    time. Only the four board-independent arithmetic statements can cross. -/
structure ArithmeticFunction where
  name : String
  arity : Fin 9
  values : List RtExpr
  body : RTFunc .master

/-- Relocatable local CALL group. Identity includes all instructions and call edges. -/
structure LocalGroup where
  name : String
  blocks : Array LinkBlock
  peak : Nat

-- The variable-time driver owns a window. Arithmetic subroutines use the
-- normal RTFunc allocator, call ABI and linker, including window isolation.
structure Driver where
  width : Nat := 0
  blocks : Array LinkBlock := #[]
  pending : Array Instr := #[]
  functions : Array ArithmeticFunction := #[]
  arithmeticCalls : List Nat := []
  localGroups : Array LocalGroup := #[]
  localCalls : List (Nat × Nat × Nat) := []

abbrev Code := StateT Driver (Except String)

def slot : Code Reg := do
  let n := (← get).width
  unless n < RegisterWindow.driverWidth do throw "driver window exceeds ABI"
  modify fun s => {s with width := n + 1}
  return BitVec.ofNat 8 (fixedGprLimit+n)

def emit (xs : List Instr) : Code Unit :=
  modify fun s => {s with pending := s.pending ++ xs.toArray}

def assign (d : Reg) (v : Nat) : Code Unit := do
  let load := RegisterWrite.constant d (BitVec.ofNat 32 v)
  -- An initial GLO[/GHI] has no wake or device effect. Fill its TCS
  -- interlock with the single entry write, preserving first-launch times.
  -- Never move a post-HOLD write or cross a block boundary.
  let s ← get
  if s.blocks.isEmpty && s.pending == #[runningRsm] then
    set {s with pending := (load.code true).toArray.push runningRsm}
  else
    emit (load.code false)

def variableReg (v : Nat := 0) : Code Reg := do
  let d ← slot
  assign d v
  return d

def aluWords (op : AluOp) (d a : Reg) (b : RegOrImm8) : List Instr :=
  (RegisterWrite.alu op d (.reg a) b).code false

def alu (op : AluOp) (d a : Reg) (b : RegOrImm8) : Code Unit :=
  emit (aluWords op d a b)

def copy (d a : Reg) := alu .bor d a (.imm 0)

def readCSR (d : Reg) (a : CsrAddr) := emit [.csr d a, .nop .next]

def finish (term : RelocTerm) : Code Unit :=
  modify fun s => {s with blocks := s.blocks.push ⟨s.pending.toList,term⟩, pending := #[]}

def here : Code Nat := return (← get).blocks.size

end RTMQ.Assembly
