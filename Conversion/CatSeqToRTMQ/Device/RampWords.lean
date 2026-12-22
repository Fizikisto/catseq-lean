import RTMQ.Conversion.BoardToSchedule.RampMath
import Conversion.CatSeqToRTMQ.Device.SubM

namespace CatSeq.SubM
open RTMQ.Spec RTMQ.IR RTMQ.RampMath

namespace DSL

structure RegisterExpr where
  lower : {k : BoardKind} → SubM k Operand

class RegisterInput (α : Type u) where
  expr : α → RegisterExpr

scoped instance : RegisterInput VReg := ⟨fun v => ⟨pure (.value v)⟩⟩
scoped instance : RegisterInput Nat := ⟨fun n => ⟨do
  if n ≥ 2^32 then throw "register literal exceeds one word"
  wordOperand (BitVec.ofNat 32 n)⟩⟩
scoped instance : RegisterInput UInt32 := ⟨fun w => ⟨wordOperand w.toBitVec⟩⟩
scoped instance : RegisterInput Word := ⟨fun w => ⟨wordOperand w⟩⟩
scoped instance : RegisterInput RegisterExpr := ⟨id⟩

def RegisterExpr.eval (e : RegisterExpr) : SubM k VReg := do
  match ← e.lower with
  | .value v => return v
  | .literal n => constImm (n.signExtend 32)

scoped instance : Coe RegisterExpr (SubM k VReg) := ⟨RegisterExpr.eval⟩

private def binary [RegisterInput α] [RegisterInput β]
    (op : {k : BoardKind} → VReg → Operand → SubM k VReg) (a : α) (b : β) : RegisterExpr :=
  ⟨do return .value (← op (← (RegisterInput.expr a).eval) (← (RegisterInput.expr b).lower))⟩

scoped instance [RegisterInput α] [RegisterInput β] : HAdd α β RegisterExpr := ⟨binary (alu .add)⟩
scoped instance [RegisterInput α] [RegisterInput β] : HSub α β RegisterExpr := ⟨binary (alu .sub)⟩
scoped instance [RegisterInput α] [RegisterInput β] : HMul α β RegisterExpr := ⟨binary mulLo⟩
scoped instance [RegisterInput α] [RegisterInput β] : HAnd α β RegisterExpr := ⟨binary (alu .and_)⟩
scoped instance [RegisterInput α] [RegisterInput β] : HOr α β RegisterExpr := ⟨binary (alu .bor)⟩
scoped instance [RegisterInput α] [RegisterInput β] : HXor α β RegisterExpr := ⟨binary (alu .xor_)⟩
scoped instance [RegisterInput α] [RegisterInput β] : HShiftLeft α β RegisterExpr := ⟨binary (alu .shl)⟩
scoped instance [RegisterInput α] [RegisterInput β] : HShiftRight α β RegisterExpr := ⟨binary (alu .shr)⟩

scoped macro_rules
  | `(doElem| let $x:ident ← $a:term + $b:term) =>
    `(doElem| let $x ← RegisterExpr.eval ($a + $b))
  | `(doElem| let $x:ident ← $a:term - $b:term) =>
    `(doElem| let $x ← RegisterExpr.eval ($a - $b))
  | `(doElem| let $x:ident ← $a:term * $b:term) =>
    `(doElem| let $x ← RegisterExpr.eval ($a * $b))
  | `(doElem| let $x:ident ← $a:term &&& $b:term) =>
    `(doElem| let $x ← RegisterExpr.eval ($a &&& $b))
  | `(doElem| let $x:ident ← $a:term ||| $b:term) =>
    `(doElem| let $x ← RegisterExpr.eval ($a ||| $b))
  | `(doElem| let $x:ident ← $a:term ^^^ $b:term) =>
    `(doElem| let $x ← RegisterExpr.eval ($a ^^^ $b))
  | `(doElem| let $x:ident ← $a:term <<< $b:term) =>
    `(doElem| let $x ← RegisterExpr.eval ($a <<< $b))
  | `(doElem| let $x:ident ← $a:term >>> $b:term) =>
    `(doElem| let $x ← RegisterExpr.eval ($a >>> $b))
  | `(doElem| if $v:term != 0 then $a:doSeq else $b:doSeq) =>
    `(doElem| SubM.ifNonZero $v (do $a) (do $b))
  | `(doElem| if $v:term != 0 then $a:doSeq) =>
    `(doElem| SubM.ifNonZero $v (do $a) (pure ()))

end DSL

private def addHalf (lo hi : VReg) (n : Nat) : SubM k (VReg × VReg) := do
  let low ← add lo (← wordOperand (BitVec.ofNat 32 n))
  let carry ← lt_ low lo
  let high ← add hi (← wordOperand (BitVec.ofNat 32 (n / 2^32)))
  return (low,← sub high carry)

/-- Compare two unsigned double words. The result is the all-ones borrow mask. -/
private def lessPair (a b : VReg × VReg) : SubM k VReg := do
  let hi ← lt_ a.2 b.2
  let tie ← eq_ a.2 b.2
  or_ hi (← and_ tie (← lt_ a.1 b.1))

/-- Round half away from zero. All shift counts are in 1..31. When any possible
    output is nonzero, n ≤ 2*mMax*S, so the threshold fits in two limbs.
    The quotient estimate is at most one below the exact rounded magnitude. -/
def linearSlope (axis : RampAxis) (src dst : VReg) (dt : Duration) : SubM k (Fin 8 × VReg) := do
  let n := dt.cycles.toNat
  let some scale := axis.scale? n | throw "duration or dynamic ramp coefficient outside range"
  let shift := RwgControl.scaleShift scale
  let a := rampScale scale
  if n > 2*(2^axis.width-1)*a then return (scale,← constImm 0)
  let narrow (v : VReg) : SubM k VReg := do
    if axis == .frequency then return v
    and_ v (← wordOperand 0xfffff)
  let x ← narrow src
  let y ← narrow dst
  let neg ← alu (if axis == .frequency then .lst else .csb) y x
  let magnitude ← sub (← xor_ (← sub y x) neg) neg
  let reciprocal := 2^32*a / n
  let (lo,hi) ← wideProduct magnitude (← wordOperand (BitVec.ofNat 32 reciprocal))
  let q ← add hi (← shr lo (.literal 31))
  -- m*S ≥ q*n + ceil(n/2) exactly when the estimate needs one more count.
  let leftLo ← shl magnitude (.literal (BitVec.ofNat 8 shift))
  let leftHi ← shr magnitude (.literal (BitVec.ofNat 8 (32-shift)))
  let (rightLo,high) ← wideProduct q (← wordOperand (BitVec.ofNat 32 n))
  let rightHi ← if n < 2^32 then pure high else do
    add high (← mulLo q (← wordOperand (BitVec.ofNat 32 (n/2^32))))
  let rhs ← addHalf rightLo rightHi ((n+1)/2)
  let borrow ← lessPair (leftLo,leftHi) rhs
  let corrected ← add (← add q (.literal 1)) borrow
  return (scale,← sub (← xor_ corrected neg) neg)

end CatSeq.SubM
