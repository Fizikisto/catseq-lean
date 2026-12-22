import RTMQ.Profile.Rig

/-! One calibrated issue coordinate, before any island-wide normalization.
Indexed sites already include the path shift. A raw device event includes
its path in the delay. Private GPIO reads have no output path on the board. -/
namespace RTMQ.IR.BoardDescriptor

def issueDelay (b : BoardDescriptor) (channel : Nat) (gpioRead := false) (path := 0) : Nat :=
  b.trigSkew + (if gpioRead then 0 else b.outputDelay channel) + path

def issueOffset (b : BoardDescriptor) (tick : Int) (channel : Nat)
    (gpioRead := false) (path := 0) : Int :=
  tick - b.issueDelay channel gpioRead path

theorem calibrated (b : BoardDescriptor) (tick : Int) (channel path : Nat) (gpioRead : Bool) :
    b.issueOffset tick channel gpioRead path + path + b.trigSkew +
      (if gpioRead then 0 else (b.outputDelay channel : Int)) = tick := by
  cases gpioRead <;> simp [issueOffset, issueDelay] <;> omega

theorem path_shift (b : BoardDescriptor) (tick : Int) (channel path : Nat) (gpioRead : Bool) :
    b.issueOffset (tick - path) channel gpioRead = b.issueOffset tick channel gpioRead path := by
  simp [issueOffset, issueDelay]
  omega

end RTMQ.IR.BoardDescriptor
