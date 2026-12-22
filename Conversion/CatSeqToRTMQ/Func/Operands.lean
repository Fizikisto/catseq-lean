import Conversion.CatSeqToRTMQ.Func.Regions
import Conversion.CatSeqToRTMQ.Device.LocalSequence
import Conversion.CatSeqToRTMQ.Device.Operand

namespace RTMQ.IR.RtExpr
open RTMQ.Spec CatSeq

def eval (args : Nat → Option Word) : RtExpr → Option Word
  | .arg i => args i.val
  | .word w => some w
  -- Word predicates have no calibrated lane.
  | .frequency _ => none
  | .gpio .. => none
  | .binary op a b => do
    let x ← eval args a
    let y ← eval args b
    return op.elim (x*y) (fun o => aluValue o x y)

/-- Projecting to the input slots actually used by a lane preserves
evaluation, even when unused columns are absent. -/
theorem eval_agree (e : RtExpr) (x y : Nat → Option Word)
    (same : ∀ i ∈ e.inputs, x i.val = y i.val) : e.eval x = e.eval y := by
  induction e with
  | arg i => exact same i (by simp [inputs])
  | binary op a b ih ig =>
    rw [eval,eval,ih (fun i h => same i (by simp [inputs,h])),
      ig (fun i h => same i (by simp [inputs,h]))]
  | _ => rfl

/-- The source condition is an arbitrary UInt32. Normalize it to a mask. -/
def select (condition yes no : RtExpr) : RtExpr :=
  let mask := RtExpr.binary (some .neq) condition (.word 0)
  if no == .word 0 then .binary (some .and_) mask yes
  else if yes == .word 0 then .binary (some .ian) mask no
  else .binary (some .xor_) no (.binary (some .and_) mask (.binary (some .xor_) yes no))

@[local simp] private theorem full_and (x : Word) : 0xffffffff#32 &&& x = x :=
  BitVec.allOnes_and

private theorem blend (x y : Word) : y ^^^ (x ^^^ y) = x := by
  rw [BitVec.xor_comm x,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]

theorem select_value {args : Nat → Option Word} {f x y : RtExpr} {a b c : Word}
    (hf : f.eval args = some a) (hx : x.eval args = some b) (hy : y.eval args = some c) :
    (select f x y).eval args = some (if a != 0 then b else c) := by
  unfold select
  split
  · rename_i h
    cases eq_of_beq h
    cases hy
    by_cases ha : a = 0#32 <;> simp [eval,hf,hx,aluValue,ha,Option.elim]
  split
  · rename_i h
    cases eq_of_beq h
    cases hx
    by_cases ha : a = 0#32 <;> simp [eval,hf,hy,aluValue,ha,Option.elim]
  by_cases ha : a = 0#32 <;> simp [eval,hf,hx,hy,aluValue,ha,Option.elim,blend]

/-- Only an effect-free block may share a cache across its outputs. -/
inductive Frame where
  | projected (args : List (Fin 8))
  | pureBlock

def lowerWith (frame : Frame) (pass : Nat) (e : RtExpr) :
    StateT (List (RtExpr × Operand)) (SubM k) Operand := do
  if frame matches .pureBlock then
    if let some v := (← get).lookup e then return v
  let out ← match e with
    | .arg i => do
      let reg ← match frame with
        | .projected args => do
          let idx := args.idxOf i
          if h : idx < 8 then
            unless idx < args.length do throw "unbound realtime parameter"
            liftM (SubM.param (k := k) ⟨idx,h⟩)
          else throw "argument index exceeds ABI"
        | .pureBlock => liftM (SubM.param (k := k) i)
      pure (Operand.value reg)
    | .word w => liftM (SubM.wordOperand (k := k) w)
    | .frequency f => do
      if frame matches .pureBlock then throw "shared arithmetic requires pure integer operands"
      let w ← liftM (Source.WordMaterializer.encodeValue pass .frequency f)
      liftM (SubM.wordOperand (k := k) w)
    | .gpio i tick => do
      if frame matches .pureBlock then throw "shared arithmetic requires pure integer operands"
      let s ← getThe (SubState k)
      unless s.board == some i do throw "private GPIO value used on another board"
      let some v := s.gpioSamples.lookup tick | throw s!"GPIO sample at {tick} unavailable on this control path"
      pure (.value v)
    | .binary op a b => do
      let lhs ← match ← a.lowerWith frame pass with
        | .value v => pure v
        | .literal n => liftM (SubM.constImm (k := k) (n.signExtend 32))
      let rhs ← b.lowerWith frame pass
      pure (.value (← liftM (op.elim (SubM.mulLo (k := k) lhs rhs) (fun o => SubM.alu o lhs rhs))))
  if frame matches .pureBlock then modify ((e,out) :: ·)
  return out

def reg (e : RtExpr) (args : List (Fin 8)) (pass := 1) : SubM k VReg := do
  match (← (e.lowerWith (.projected args) pass).run []).1 with
  | .value v => return v
  | .literal n => SubM.constImm (n.signExtend 32)

end RTMQ.IR.RtExpr

namespace CatSeq
open RTMQ.Spec RTMQ.IR

def RtInput.lower (args : List (Fin 8)) (pass : Nat) : RtInput α → SubM k (RtVal α)
  | .literal v => pure (.const v)
  | .expr e => RtVal.reg <$> e.reg args pass

def RtAction.board (a : RtAction r) := a.command.board

structure RTDefinition (rig : Rig) where
  name : String
  arity : Fin 9
  outputs : List RtExpr
  regions : CallRegions rig

end CatSeq
