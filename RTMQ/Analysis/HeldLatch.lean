import RTMQ.Analysis.Servo
import RTMQ.Conversion.BoardToSchedule.RspProgress

namespace RTMQ.IR.Feedback
open RTMQ.Spec RTMQ.Lowering

/-- External history contract. A register snapshot does not identify a
completed update. The interval is inclusive at both ends. -/
structure Evidence (h : Sample) (history : Nat → RspState) (valid : Nat → Prop)
    (sample : BitVec 20) (completed freeze untilTick : Nat) : Prop where
  lastValid : valid completed
  beforeStop : completed < freeze
  noRace : ∀ t, completed < t → t ≤ freeze → ¬valid t
  captured : Rsp.bus (history completed) completed (readMua h.lane) = sample
  stable : ∀ t, freeze ≤ t → t ≤ untilTick →
    Rsp.bus (history t) t (readMua h.lane) = sample

private theorem writeTriggered (i : Fin 2) :
    (ServoAnchor.route (readMua i)).value = readMua i ∧ readMua i >>> 28 = 0 := by
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl <;> decide

theorem read_code (x : RspState) (i : Fin 2) (t : Nat) :
    (Rsp.latch x t i (.route (readMua i))).lanes[i] =
      {x.lanes[i] with route := readMua i, parallelData := parallelCode (Rsp.bus x t (readMua i))} := by
  simp [Rsp.latch, Vector.set!]
  rw [(writeTriggered i).1]
  simp only [Rsp.route, (writeTriggered i).2, beq_self_eq_true, ite_true, parallelCode]

theorem blank_code (x : RspState) (i : Fin 2) (t : Nat) :
    (Rsp.latch x t i (.route blank)).lanes[i] =
      {x.lanes[i] with route := blank, parallelData := 0} := by
  simp [Rsp.latch, Vector.set!]
  have h : (ServoAnchor.route blank).value = blank := by decide
  rw [h]
  have hb : Rsp.bus x t blank = 0x80000 := by simp [Rsp.bus, blank]
  simp only [Rsp.route, hb]
  simp [blank]

theorem held_code {h history valid sample completed freeze untilTick}
    (ev : Evidence h history valid sample completed freeze untilTick) {t : Nat}
    (start : freeze ≤ t) (stop : t ≤ untilTick) :
    (Rsp.latch (history t) t h.lane (transaction h.lane .restoreHeld).anchor).lanes[h.lane] =
      {(history t).lanes[h.lane] with route := readMua h.lane, parallelData := parallelCode sample} := by
  simp only [transaction, read_code, ev.stable t start stop]

end RTMQ.IR.Feedback
