import RTMQ.Peripheral.AD5791
import RTMQ.Spec.Boards.Flex

namespace RTMQ.Dac20

structure Microvolts where
  val : Int
  bounded : -10000000 ≤ val ∧ val ≤ 10000000
  deriving DecidableEq, Repr

def ofMicrovolts (v : Int) : Except String Microvolts :=
  if h : -10000000 ≤ v ∧ v ≤ 10000000 then .ok ⟨v,h⟩
  else .error s!"{v} µV outside [-10000000, 10000000]"

/-- Transfer function for the bipolar, inverted voltage interface. Round ties
    to even before taking the low 20 bits, including at exactly zero volts. -/
def code (v : Microvolts) : BitVec 20 := Id.run do
  let n := (10000000-v.val).toNat * 0xfffff
  let q := n / 20000000
  let r := n % 20000000
  let inc := r > 10000000 || (r == 10000000 && q % 2 == 1)
  return -BitVec.ofNat 20 (q + if inc then 1 else 0)

def frame (v : Microvolts) : BitVec 24 := AD5791.dataFrame (code v)

def msbWord (v : Microvolts) : RTMQ.Spec.Word := AD5791.msbWord (frame v)

end RTMQ.Dac20
