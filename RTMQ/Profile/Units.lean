import RTMQ.Spec.HwProfile

namespace RTMQ.IR

/-- Unquantized physical frequency, before lane and pass selection. -/
structure Freq where
  uHz : Int
  deriving DecidableEq, Repr

namespace Grid
open RTMQ.Spec

abbrev cycleNs := cyclePs / 1000
abbrev perUs := 1_000_000 / cyclePs
abbrev perMs := perUs * 1000
abbrev perSecond := perMs * 1000

theorem exact : cycleNs * 1000 = cyclePs ∧ perUs * cyclePs = 1_000_000 ∧
    perMs * cyclePs = 1_000_000_000 ∧ perSecond * cyclePs = 1_000_000_000_000 := by decide

end Grid
end RTMQ.IR
