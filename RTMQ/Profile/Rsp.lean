import RTMQ.Spec.Boards.Rsp

namespace RTMQ.IR
open RTMQ.Spec

/-- A register in the four banked coefficient groups, in manual order. -/
inductive DspRegister where
  | muaInput | gain | offset | clampLow | clampHigh
  | mixA | mixB | mixControl | cnvInput | cnvControl | kernel
  | acuInput | preloadLow | preloadHigh
  deriving DecidableEq, Repr

structure DspSetting where
  reg : DspRegister
  value : Word
  deriving DecidableEq, Repr

inductive ServoAnchor where
  | start | hold | disable | route (word : Word)
  deriving DecidableEq, Repr

def ServoAnchor.value : ServoAnchor → Word
  | .start => 1
  | .hold | .disable => 0
  | .route word => word &&& rspFieldMask rfgInpAddr

namespace RspOp

/-- A zero high value still needs CHI on fields with writable upper bits. -/
def compactLiteral (a : CsrAddr) (v : Word) : Bool :=
  rspFieldMask a >>> 20 == 0 && v >>> 20 == 0

def releaseCycles (route : Word) : Nat :=
  if compactLiteral rfgInpAddr (ServoAnchor.route route).value then 2 else 3

end RspOp
end RTMQ.IR

namespace RTMQ.IR

structure DdsAmplitudeCode where
  bits : BitVec 16
  deriving DecidableEq, Repr

structure FeedbackTarget where
  value : Int
  valid : -524288 ≤ value ∧ value < 524288 := by decide
  deriving DecidableEq, Repr

/-- Semantic requests. No input sample or target instruction budget. -/
inductive ServoIntent where
  | freeze | blank | restoreHeld | pulseStart | resumeFeedback | showLive
  | setStatic (code : DdsAmplitudeCode)
  | setSetpoint (target : FeedbackTarget)
  deriving DecidableEq, Repr

end RTMQ.IR

namespace RTMQ.IR

/-- Both commits remain source deadlines. The paired enable is checked
against the preceding reconnect on the same lane. -/
inductive FeedbackEdge where
  | reconnect
  | commit (intent : ServoIntent)
  deriving DecidableEq, Repr

def RspOp.enableCycles : Nat :=
  if compactLiteral RTMQ.Spec.dgtCfgAddr ServoAnchor.start.value then 2 else 3

end RTMQ.IR
