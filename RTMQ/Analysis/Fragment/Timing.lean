import RTMQ.Conversion.ScheduleToMachine.IslandScheduler

namespace RTMQ.Fragment
open RTMQ.IR RTMQ.Lowering.IslandScheduler

/-- All local coordinates use the source origin. The physical preparation
    interval can start earlier. Return excludes the standalone halt. -/
structure Timing where
  duration : Nat
  earliestIssue : Option Int
  latestEffect : Option Int
  preparation : Nat
  returnAt : Nat
  cooldownUntil : Nat
  deriving DecidableEq, Repr

namespace Timing

def ofIsland (m : RigidIsland r ⟨0,0⟩) (cursor : Int)
    (boundary : BoardId r → IslandBoundary) : Except String Timing := do
  if cursor < 0 || (m.logicalDuration.eval 0 : Int) < cursor then
    throw "fragment cursor outside the lowered island"
  -- flushIsland shifts negative source events and the cursor together.
  let shift := m.logicalDuration.eval 0 - cursor.toNat
  let mut first := none
  let mut last := none
  let mut ready := 0
  for i in List.finRange r.boards.size do
    for s in m.sites i do
      let effect := (s.desired.eval 0 : Int) - shift
      let issue := effect - r.boards[i].issueDelay s.channel
      first := some (min (first.getD issue) issue)
      last := some (max (last.getD effect) effect)
    for port in List.finRange 4 do
      let b := boundary i
      ready := max ready (max (b.strobeReady[port].eval 0) (b.toneReady[port].eval 0))
  let prep := shift + m.lead
  return ⟨cursor.toNat, first, last, prep, m.duration.eval 0 - prep, ready - prep⟩

/-- First cut policy uses zero-cost fallthrough and no cross-cut work. -/
def clean (t : Timing) : Bool :=
  t.preparation == 0 && t.earliestIssue.all (0 ≤ ·) &&
    t.latestEffect.all (· ≤ (t.duration : Int)) && t.returnAt == t.duration &&
    Scheduling.Boundary.drained t.cooldownUntil t.duration

def check (t : Timing) : Except String Unit := do
  unless t.clean do throw s!"work crosses serial fragment cut: {repr t}"

def next (t : Timing) (origin : Nat) := origin + t.duration

theorem no_padding {t : Timing} (ok : t.clean) (origin : Nat) :
    t.preparation = 0 ∧ origin + t.returnAt = t.next origin ∧
    origin + t.cooldownUntil ≤ t.next origin := by
  simp [clean, Scheduling.Boundary.drained, Scheduling.Boundary.handoff] at ok
  unfold next
  obtain ⟨⟨⟨⟨h,_⟩,_⟩,e⟩,le⟩ := ok
  exact ⟨h, by rw [e], Nat.add_le_add_left le _⟩

theorem suffix_origin (before body : Timing) (origin : Nat) :
    body.next (before.next origin) = origin + (before.duration + body.duration) :=
  Nat.add_assoc _ _ _

end Timing
end RTMQ.Fragment
