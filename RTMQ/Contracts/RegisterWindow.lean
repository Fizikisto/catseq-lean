import RTMQ.Spec.HwProfile

namespace RTMQ.RegisterWindow
open RTMQ.Spec

/-- GPRs 28–31 are reserved across task code. GPR 30 may serve as a
    retry latch in a full RTProgram, which cannot be used as a task. -/
def reservedBase : Reg := 28
def savedLink : Reg := 30
def driverWidth := 120
def taskFloor := fixedGprLimit + driverWidth

theorem fixed_distinct :
    reservedBase ≠ savedLink ∧ reservedBase.toNat < fixedGprLimit ∧ savedLink.toNat < fixedGprLimit := by
  decide

theorem slot_bounds {n : Nat} (h : n < driverWidth) :
    (BitVec.ofNat 8 (fixedGprLimit + n)).toNat = fixedGprLimit + n ∧
    fixedGprLimit + n < taskFloor ∧ taskFloor ≤ tcsCapacity := by
  unfold taskFloor driverWidth fixedGprLimit tcsCapacity at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- At driver STK zero, even the last driver variable precedes the
    lowest task-relative address. The scheduler checks the upper limit. -/
theorem disjoint {n stk : Nat} (slot : n < driverWidth) (task : taskFloor ≤ stk)
    (r : Reg) : fixedGprLimit + n < stk + r.toNat := by
  have := (slot_bounds slot).2.1
  omega

end RTMQ.RegisterWindow
