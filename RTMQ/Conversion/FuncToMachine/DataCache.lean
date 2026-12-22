import RTMQ.Machine.Words
import RTMQ.Contracts.Layout
import RTMQ.Conversion.ScheduleToMachine.Wait
import Std.Data.TreeMap.Lemmas

namespace RTMQ.Lowering.Dch
open RTMQ.Spec RTMQ.IR

theorem exact_address (h : Storage.wordAddress k a = some v) :
    v.toNat = a ∧ a % 4 = 0 ∧ a + 4 ≤ Storage.bytes k := by
  simp [Storage.wordAddress,guard,Option.bind_eq_some_iff] at h
  grind

inductive Transfer where
  | load (dst : Reg)
  | store (src : Reg)

/-- Own DCF/DCA/DCD to the last dependent cycle. Each operation
reestablishes word width and zero count. -/
def body (select : List Instr) (op : Transfer) : List Instr :=
  [.amk dcfAddr (.reg 1) (.imm 0) .next] ++ select ++
    match op with
    | .load dst => linearWait dcaReadGap ++ [.csr dst dcdAddr] ++ linearWait tcsGap
    | .store src => [.amk dcdAddr (.reg 1) (.reg src) .next] ++ linearWait csrGap

def words (k : BoardKind) (a : Nat) (op : Transfer) : Option (List Instr) := do
  if let .load r := op then guard (r.toNat ≥ 2)
  return body (writeWord dcaAddr ((← Storage.wordAddress k a).zeroExtend 32)) op

theorem encoded (a : BitVec 20) (op : Transfer) :
    ((body (writeWord dcaAddr (a.zeroExtend 32)) op).map encode).map decode =
      (body (writeWord dcaAddr (a.zeroExtend 32)) op).map some := by
  simp [Function.comp_def,decode_encode]

theorem load_cycles (a : BitVec 20) (r : Reg) :
    codeCycles (body (writeWord dcaAddr (a.zeroExtend 32)) (.load r)) = 14 := by rfl

theorem store_cycles (a : BitVec 20) (r : Reg) :
    codeCycles (body (writeWord dcaAddr (a.zeroExtend 32)) (.store r)) = 7 := by rfl

/-- Local primary port execution after the select, independent of the
incoming cache contents and the instruction producer. -/
theorem load_word (d : DataCache) (h : d.flags = 0) (arm : d.armed = some t)
    (ha : d.base % 4 = 0) :
    d.read (t+1+dcaReadGap) = some (d.word (d.base/4)) := by
  simp [DataCache.read,DataCache.address,DataCache.width,DataCache.count,
    DataCache.mask,h,arm,ha,guard]
  bv_decide

theorem store_word (d : DataCache) (h : d.flags = 0) (arm : d.armed = some t)
    (ha : d.base % 4 = 0) (x : Word) :
    (d.write (t+1) x).map (·.word (d.base/4)) = some x := by
  simp [DataCache.write,DataCache.address,DataCache.width,DataCache.count,
    DataCache.mask,DataCache.word,h,arm,ha,guard]
  bv_decide

end RTMQ.Lowering.Dch
