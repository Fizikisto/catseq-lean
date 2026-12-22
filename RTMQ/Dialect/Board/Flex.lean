import RTMQ.Spec.Boards.Flex

namespace RTMQ.Flex
open RTMQ.Spec

inductive Segment where
  | index (n : Nat)
  | top

inductive Source where
  | literal (value : Word)
  | register (reg : Reg)

inductive CountForm where
  /-- SFS, CHI 0, CLO. The high write occupies an issue slot. -/
  | fullWord
  /-- SFS, CLO. SFS clears any staged CHI before the low write. -/
  | low20

/-- Straight-line resident writes. All selectors are fixed at build time. -/
inductive Write where
  /-- Write a logical COU bit. Physical pin polarity also depends on IOU. -/
  | cou (pin : Spec.Flex.Pin) (high : Bool)
  | control (lane : Nat) (value : BitVec 18)
  /-- A register source must be ready in the caller's register window. -/
  | segment (lane : Nat) (segment : Segment) (src : Source)
  /-- Launch on an idle lane. The caller owns any completion wait. -/
  | start (lane bits mosiBits : Nat) (form : CountForm)

/-- A frame owns one idle lane until the final data bit. -/
def spi24 (lane : Fin 16) (ctl : BitVec 18) (src : Source) : List Write :=
  [.control lane.val ctl, .segment lane.val .top src, .start lane.val 24 24 .low20]

def spi24Cycles (ctl : BitVec 18) := 24 * 2 * ((ctl &&& 0xfff).toNat + 1)

end RTMQ.Flex
