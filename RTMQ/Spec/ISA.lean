import RTMQ.Spec.HwProfile
namespace RTMQ.Spec
-- ISA §Type-C and §Type-A encoding tables; immediates contain only the encoded bits.
inductive Flow where | next | hold | pause deriving DecidableEq
inductive RegOrImm8 where | imm (i : BitVec 8) | reg (r : Reg) deriving DecidableEq
inductive AmkMask where | xp (x p : BitVec 4) | reg (r : Reg) deriving DecidableEq
inductive AmkSrc where | xp (x p : BitVec 4) | imm (i : BitVec 8) | csr (a : CsrAddr) | reg (r : Reg) deriving DecidableEq
inductive SfsTarget where | direct (a : BitVec 8) | reg (r : Reg) deriving DecidableEq
inductive MulDivOp where | plo | phi | div | mod deriving DecidableEq
inductive AluOp where
  | and_ | ian | bor | xor_ | sgn | add | sub | cad | csb | neq | equ | lst | lse | shl | shr | rol | sar
  deriving DecidableEq
inductive Instr where
  | chi (rd : CsrAddr) (imm : BitVec 12)
  | clo (rd : CsrAddr) (imm : BitVec 20) (f : Flow)
  | amk (rd : CsrAddr) (r0 : AmkMask) (r1 : AmkSrc) (f : Flow)
  | sfs (sf : CsrAddr) (target : SfsTarget)
  | csr (rd : Reg) (src : CsrAddr)
  | glo (rd : Reg) (imm : BitVec 20)
  | ghi (rd : Reg) (imm : BitVec 12)
  | opl (r0 : Reg) (r1 : RegOrImm8)
  | mulDiv (op : MulDivOp) (rd : Reg)
  | alu (op : AluOp) (rd : Reg) (r0 r1 : RegOrImm8)
  deriving DecidableEq
abbrev Instr.nop (f : Flow) : Instr := .amk 0 (.xp 0 0) (.xp 0 0) f
private def flowCode : Flow → BitVec 4 | .next => 1 | .hold => 2 | .pause => 3
private def operand : RegOrImm8 → BitVec 1 × Reg | .imm i => (0,i) | .reg r => (1,r)
private def maskBits : AmkMask → BitVec 1 × Reg | .xp x p => (0,x ++ p) | .reg r => (1,r)
private def srcBits : AmkSrc → BitVec 2 × BitVec 1 × Reg
  | .xp x p => (0,0,x ++ p) | .imm i => (0,1,i) | .csr a => (1,0,a) | .reg r => (1,1,r)
private def aluCode : AluOp → BitVec 6
  | .and_ => 0 | .ian => 1 | .bor => 2 | .xor_ => 3 | .sgn => 6
  | .add => 12 | .sub => 13 | .cad => 14 | .csb => 15 | .neq => 16 | .equ => 17
  | .lst => 18 | .lse => 19 | .shl => 20 | .shr => 21 | .rol => 22 | .sar => 23
private def mulCode : MulDivOp → Reg | .plo => 0 | .phi => 1 | .div => 2 | .mod => 3
def encode : Instr → Word
  | .chi r i => r ++ 0x800#12 ++ i
  | .clo r i f => r ++ (8 + flowCode f) ++ i
  | .amk r m s f =>
    let (k,a) := maskBits m
    let (t,b,v) := srcBits s
    r ++ (12 + flowCode f) ++ t ++ k ++ b ++ a ++ v
  | .sfs r (.direct a) => r ++ 0x8800#16 ++ a
  | .sfs r (.reg a) => r ++ 0x8900#16 ++ a
  | .csr r a => r ++ 0x1000#16 ++ a
  | .ghi r i => r ++ 0x140#12 ++ i
  | .glo r i => r ++ 2#4 ++ i
  | .opl r s => 0#8 ++ 7#6 ++ 1#1 ++ (operand s).1 ++ r ++ (operand s).2
  | .mulDiv op r => r ++ 0x1C00#16 ++ mulCode op
  | .alu op r a b => r ++ aluCode op ++ (operand a).1 ++ (operand b).1 ++ (operand a).2 ++ (operand b).2

private def readOperand (k : BitVec 1) (r : Reg) : RegOrImm8 := if k == 0 then .imm r else .reg r
private def readAlu : Nat → Option AluOp
  | 0 => some .and_ | 1 => some .ian | 2 => some .bor | 3 => some .xor_ | 6 => some .sgn
  | 12 => some .add | 13 => some .sub | 14 => some .cad | 15 => some .csb | 16 => some .neq
  | 17 => some .equ | 18 => some .lst | 19 => some .lse | 20 => some .shl | 21 => some .shr
  | 22 => some .rol | 23 => some .sar | _ => none
private def unpack (w : Word) : Option Instr := do
  let rd := w.extractLsb' 24 8
  let n := (w.extractLsb' 20 4).toNat
  let f := if n % 4 == 1 then Flow.next else if n % 4 == 2 then Flow.hold else Flow.pause
  let a := w.extractLsb' 8 8
  let b := w.extractLsb' 0 8
  let k := w.extractLsb' 17 1
  let j := w.extractLsb' 16 1
  match n with
  | 9 | 10 | 11 => return .clo rd (w.extractLsb' 0 20) f
  | 13 | 14 | 15 =>
    let m := if k == 0 then AmkMask.xp (a.extractLsb' 4 4) (a.extractLsb' 0 4) else .reg a
    let s := if w.extractLsb' 18 2 == 0 then
               if j == 0 then AmkSrc.xp (b.extractLsb' 4 4) (b.extractLsb' 0 4) else .imm b
             else if j == 0 then .csr b else .reg b
    return .amk rd m s f
  | 8 =>
    match (w.extractLsb' 16 4).toNat with
    | 0 => return .chi rd (w.extractLsb' 0 12)
    | 8 => return .sfs rd (.direct b)
    | 9 => return .sfs rd (.reg b)
    | _ => none
  | 2 => return .glo rd (w.extractLsb' 0 20)
  | _ =>
    match (w.extractLsb' 18 6).toNat with
    | 4 => return .csr rd b
    | 5 => return .ghi rd (w.extractLsb' 0 12)
    | 7 =>
      if k == 1 then return .opl a (readOperand j b)
      let op ← match b.toNat with
        | 0 => some .plo | 1 => some .phi | 2 => some .div | 3 => some .mod | _ => none
      return .mulDiv op rd
    | code => return .alu (← readAlu code) rd (readOperand k a) (readOperand j b)
def decode (w : Word) : Option Instr := do
  let i ← unpack w
  guard (encode i == w)
  return i

local macro "codec_simp" : tactic => `(tactic|
  simp +ground -index (disch := decide) only [ite_true, ite_false, encode, unpack, operand,
    maskBits, srcBits, flowCode, aluCode, mulCode, readOperand, readAlu,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self] <;> rfl)
private theorem unpack_encode (i : Instr) : unpack (encode i) = some i := by
  cases i with
  | amk r m s f => cases f <;> cases m <;> cases s <;> codec_simp
  | alu op r a b => cases op <;> cases a <;> cases b <;> codec_simp
  | clo r i f => cases f <;> codec_simp
  | sfs r t => cases t <;> codec_simp
  | opl r t => cases t <;> codec_simp
  | mulDiv op r => cases op <;> codec_simp
  | _ => codec_simp
theorem decode_encode (i : Instr) : decode (encode i) = some i := by simp [decode, unpack_encode, guard]
end RTMQ.Spec
