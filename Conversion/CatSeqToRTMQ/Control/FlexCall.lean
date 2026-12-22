import CatSeq.DSL.Entry
import RTMQ.Assembly.Arithmetic
import RTMQ.Peripheral.DA8

namespace CatSeq.Entry.FlexCall
open Source RTMQ RTMQ.Spec RTMQ.IR RTMQ.Assembly RTMQ.Lowering

theorem packed_data (x : Word) :
    aluValue .bor (aluValue .shl (aluValue .and_ x ((1 <<< 20) - 1)) 8)
      (AD5791.msbWord (AD5791.dataFrame 0)) =
      AD5791.msbWord (AD5791.dataFrame (x.truncate 20)) := by
  simp only [aluValue, AD5791.dataFrame, AD5791.msbWord]
  change ((x &&& 0xfffff) <<< (8 : Nat)) ||| 0x10000000 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append,BitVec.toNat_shiftLeft,BitVec.toNat_and,BitVec.toNat_or,
    BitVec.toNat_setWidth,BitVec.truncate]
  change (x.toNat &&& (2^20-1)) <<< 8 % 2^32 ||| (1 <<< 20 <<< 8) =
    (1 <<< 20 ||| x.toNat % 2^20) <<< 8 ||| 0
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.or_zero, Nat.shiftLeft_or_distrib, Nat.or_comm]
  have h : (x.toNat % 2^20) <<< 8 < 2^32 := by rw [Nat.shiftLeft_eq]; omega
  rw [Nat.mod_eq_of_lt h]

def pack (dst src mask header : Value) : Array (RTStmt k) := #[
  .alu .and_ dst (.value src) (.value mask),
  .alu .shl dst (.value dst) (.literal 8), .alu .bor dst (.value dst) (.value header)]

def constants (mask header : Value) : Array (RTStmt k) := #[
  .constant mask ((1 <<< 20) - 1), .constant header (AD5791.msbWord (AD5791.dataFrame 0))]

/-- The nested CALL starts all prepared frames in a compact burst. -/
def group (k : BoardKind) (lanes : Array (Fin 16)) : Except String LocalGroup := do
  let count ← bound lanes.size 9
  let mask := Value.localSlot 0
  let header := Value.localSlot 1
  let mut code := constants mask header
  let mut frames := #[]
  let mut loads := #[]
  for (lane,j) in lanes.toList.zipIdx do
    let arg := Value.arg (← bound j 8)
    let x := Value.localSlot (j+2)
    code := code ++ pack x arg mask header
    frames := frames.push (Operand.value x)
    loads := loads.push (RTStmt.spi24 (kind := k) lane DA8.spiControl arg)
  let wrapper : RTFunc k := ⟨2+lanes.size,0,
    #[⟨count,code.toList,.call 1 frames.toList 1⟩,⟨0,[],.ret []⟩]⟩
  let launch : RTFunc k := ⟨0,0,#[⟨count,loads.toList,.ret []⟩]⟩
  let some lib := compileRTFunc #[wrapper,launch] 0 0 RegisterWindow.driverWidth
    | throw "DA8 allocation or link window"
  return ⟨"entry.da8",lib.blocks,lib.stack.peakSpan⟩
where
  bound (n limit : Nat) : Except String (Fin limit) :=
    if h : n < limit then .ok ⟨n,h⟩ else .error "DA8 CALL exceeds ABI"

end CatSeq.Entry.FlexCall
