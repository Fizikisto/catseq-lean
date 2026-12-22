import Conversion.CatSeqToRTMQ.Device.CaptureRole
import Conversion.CatSeqToRTMQ.Device.Timed
import RTMQ.Dialect.Func.Expr
import CatSeq.Dialect.Device.Operation

namespace RTMQ.IR.RtExpr
open RTMQ.Spec CatSeq

def inputs : RtExpr → List (Fin 8)
  | .arg i => [i]
  | .binary _ a b => (a.inputs ++ b.inputs).eraseDups
  | _ => []

def available (board : Nat) : RtExpr → Bool
  | .gpio i _ => i == board
  | .binary _ a b => a.available board && b.available board
  | _ => true

end RTMQ.IR.RtExpr

namespace CatSeq
open RTMQ.Spec RTMQ.IR

inductive RtInput (α : Type) where
  | literal (v : α)
  | expr (e : RtExpr)
  deriving DecidableEq

def RtInput.deps : RtInput α → List RtExpr
  | .expr e => [e]
  | _ => []

/-- Projection operands used only after checking the source signature. -/
abbrev RtOperand : Source.Ty → Type
  | .bit => RtInput UInt32
  | .duration => Duration
  | .word => Word
  | t => RtInput t.Value

instance (t : Source.Ty) : DecidableEq (RtOperand t) := by cases t <;> infer_instance

abbrev RtToneOp := Source.ToneOp RtOperand
abbrev RtCommand (r : Rig) := Source.Op r RtOperand

def RtCommand.dependencies : RtCommand r → List RtExpr
  | .rf _ (.set f a p _) | .rf _ (.stage f a p _) | .rf _ (.stop (some (f,a,p))) =>
    f.deps ++ a.deps ++ p.deps
  | .rf _ (.setFtw f a p _) => f.deps ++ a.deps ++ p.deps
  | .rf _ (.rampFtw f _) => f.deps
  | .rf _ (.smooth f a _) => f.deps ++ a.deps
  | .rf _ (.update p) => p.freq?.toList.flatMap RtInput.deps ++ p.amp?.toList.flatMap RtInput.deps ++
      p.phase?.toList.flatMap RtInput.deps
  | .rf _ (.ramp (.frequency f) _) => f.deps
  | .rf _ (.ramp (.amplitude a) _) => a.deps
  | .rf _ (.ramp (.both f a) _) => f.deps ++ a.deps
  | .ttl _ v => v.deps
  | .dac _ v => v.deps
  | .rf _ .finish | .rf _ (.stop none) | .rf _ (.gate ..) | .servo .. | .feedback .. | .flags .. | .sample .. => []

structure RtAction (r : Rig) extends Source.Access r where
  command : RtCommand r
  deps : List RtExpr
  label : String := ""
  /-- The source deadline remains visible for chronology and decision
  bounds, even if transfer discharges the physical capture. -/
  keep : Bool := true
  deriving DecidableEq


/-- Immutable rows partitioned at source branch boundaries for CALL placement. -/
structure RegionRows (r : Rig) where
  events : Array (Nat × RtAction r) := #[]
  endTick : Nat := 0
  deriving DecidableEq

/-- Alignment, participation and issue selection see the same surviving
rows. Keep the unfiltered array for the source deadline proof. -/
def RegionRows.selected (region : RegionRows r) :=
  region.events.toList.filter fun row => row.2.keep

theorem RegionRows.selected_iff {region : RegionRows r} {row : Nat × RtAction r} :
    row ∈ region.selected ↔ row ∈ region.events.toList ∧ row.2.keep := List.mem_filter

structure BranchRegions (r : Rig) where
  head : RegionRows r
  condition : RtExpr
  yes : RegionRows r
  no : RegionRows r
  deriving DecidableEq

structure CallRegions (r : Rig) extends RegionRows r where
  branch : Option (BranchRegions r) := none
  deriving DecidableEq

end CatSeq

namespace CatSeq.RTDefinition
open RTMQ.IR

structure Region where
  lead : Nat := 0
  finish : Nat := 0
  edges : List (Nat × Nat) := []
  gates : List (Fin 2 × ServoAnchor) := []

end CatSeq.RTDefinition
