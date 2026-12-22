import RTMQ.Conversion.FuncToMachine.Periodic
import RTMQ.Conversion.FuncToMachine.Diamond

namespace RTMQ.Lowering
open RTMQ.Spec RTMQ.IR

structure IsoBody (kind : BoardKind) where
  words : List Instr
  cycles : Nat
  frame : Option (BitVec 8)
  returns : Fin 5
  summary : BodySummary
  audited : auditCallWords kind frame.isSome words = some summary
  cost : codeCycles words = cycles

@[simp] theorem CallABI.leaf_cost : CallABI.overhead true = 20 := rfl
@[simp] theorem CallABI.window_cost : CallABI.overhead false = 25 := rfl

def IsoBody.overhead (b : IsoBody k) := CallABI.overhead b.frame.isNone

structure FuncCode (kind : BoardKind) where
  blocks : Array LinkBlock
  isoBody? : Option (IsoBody kind)
  signature : RTCallContract
  diamond? : Option (DiamondCode kind) := none
  periodic? : Option (PeriodicCode kind) := none

def FuncCode.constBodyCycles? (c : FuncCode k) := c.signature.constBodyCycles?

def FuncCode.isIsochronous (c : FuncCode k) := c.signature.isIsochronous

def FuncCode.roundtripCycles? (c : FuncCode k) := c.signature.roundtripCycles?

end RTMQ.Lowering
