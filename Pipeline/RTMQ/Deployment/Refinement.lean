import Pipeline.RTMQ.Deployment.Installation

namespace CatSeq.DeploymentPlan
open RTMQ.IR RTMQ.Assembly.ClockData

variable {r : Rig} {p : DeploymentPlan r} {a : Images p} {generation : Nat}

theorem Admitted.receiver (ad : Admitted a generation) {ch : Channel r} (used : ch ∈ a.channels) :
    ∃ row ∈ ad.observed, row.board = ch.receiver.entry.board ∧ a.accepts generation row := by
  have h : ch.receiver.entry.board ∈ ad.observed.map (·.board) := by
    rw [ad.complete]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨ch,used,rfl⟩)
  obtain ⟨row,mem,id⟩ := List.mem_map.mp h
  exact ⟨row,mem,id,ad.checked row mem⟩

/-- Digital composition, conditional on delivery of the emitted bits and
    on the measured delay envelope. The offset is relative to the aligned
    body, including any bank skew. No claim of physical receipt or settling. -/
theorem Transmission.refines (f : Transmission r) (ad : Admitted a generation)
    (used : f.channel ∈ a.channels) (bits delay offset : Nat)
    (delivered : bits = encodeFrame f.code)
    (lo : f.channel.calibration.earliest ≤ delay) (hi : delay ≤ f.channel.calibration.latest) :
    let rx := f.channel.receiver
    let actual := f.start + f.window.origin + delay + offset
    (∃ row ∈ ad.observed, row.board = rx.entry.board ∧ a.accepts generation row) ∧
    ((decodeFrame bits).bind fun n => rx.table.bodies[n.val]?) = some f.body ∧
    ((decodeFrame bits).bind fun n => rx.times[n.val]?) = some f.service ∧
    f.target + offset ≤ actual + f.channel.calibration.allowEarly ∧
    actual ≤ f.target + offset + f.channel.calibration.allowLate ∧
    f.start + quarter + delay + f.service.call.release ≤ f.start + quarter + delay + f.service.ready ∧
    f.start + quarter + delay + f.service.ready < f.release := by
  have hw := f.window.effect f.valid delay offset lo hi
  rw [delivered,roundtrip]
  refine ⟨ad.receiver used,f.dispatch,f.linked,hw.1,hw.2,
    Nat.add_le_add_left f.service.released _,?_⟩
  unfold release Demand.busy
  rw [f.toDemand.selected.2.2.2]
  omega

/-- A complete valid substitution can pass the codec. A malformed
    frame cannot select any body, even in a full table. -/
theorem FunctionTable.malformed (t : FunctionTable r) (bits : Nat)
    (invalid : ∀ n, bits ≠ encodeFrame n) :
    ((decodeFrame bits).bind fun n => t.bodies[n.val]?) = none := by
  cases h : decodeFrame bits with
  | none => rfl
  | some n => exact (invalid n (valid h)).elim

end CatSeq.DeploymentPlan
