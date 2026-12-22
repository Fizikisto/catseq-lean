import Std.Tactic.BVDecide

namespace RTMQ.AD5791

/-- AD5791 serial writes: R/W = 0, register address, then the 20-bit payload. -/
def dataFrame (code : BitVec 20) : BitVec 24 := 1#4 ++ code

def controlFrame (control : BitVec 20) : BitVec 24 := 2#4 ++ control

def msbWord (frame : BitVec 24) : BitVec 32 := frame ++ 0#8

theorem msbWord_fields (frame : BitVec 24) :
    (msbWord frame).extractLsb' 8 24 = frame ∧ (msbWord frame).truncate 8 = 0 := by
  unfold msbWord
  bv_decide

theorem data_fields (code : BitVec 20) :
    (msbWord (dataFrame code)).extractLsb' 28 4 = 1 ∧
    (msbWord (dataFrame code)).extractLsb' 8 20 = code := by
  unfold msbWord dataFrame
  bv_decide

theorem control_fields (control : BitVec 20) :
    (msbWord (controlFrame control)).extractLsb' 28 4 = 2 ∧
    (msbWord (controlFrame control)).extractLsb' 8 20 = control := by
  unfold msbWord controlFrame
  bv_decide

end RTMQ.AD5791
