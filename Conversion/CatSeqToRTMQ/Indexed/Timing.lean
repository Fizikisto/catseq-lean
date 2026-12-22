import Conversion.CatSeqToRTMQ.Indexed.Join

namespace CatSeq
open RTMQ.IR

namespace CompileM
variable {r : Rig} (s : SeqState r)

theorem currentPosition_run :
    CompileM.readPosition.run s = .ok (⟨s.epoch, ⟨s.cursor.b⟩⟩, s) := rfl

theorem wait_run (w : Duration) (valid : 0 ≤ w.cycles) :
    (CompileM.Core.wait w).run s = .ok ((), {s with
      cursor := ⟨s.cursor.b + w.cycles⟩, cursorLabel := s.label}) := by
  simp [Core.wait, require, valid]
  <;> rfl

theorem wait_negative (w : Duration) (bad : w.cycles < 0) :
    (CompileM.Core.wait w).run s = .error "negative wait duration" := by
  simp [Core.wait, require, Int.not_le.mpr bad]
  <;> rfl

theorem before_iff {x y : Anchor} : Anchor.before x y = true ↔ x.b ≤ y.b := decide_eq_true_iff

def stageTag (name : String) (a : Anchor) :=
  s!"[{name} @ cursor={a.b}] "

theorem stage_run (name : String) (body : CompileM r α) {x : α} {out : SeqState r}
    (ok : body.run {s with label := s.label ++ stageTag name s.cursor, stageOrigin := s.cursor}
      = .ok (x, out)) :
    (withLabel name body).run s = .ok (x, {out with
      label := s.label,
      stageOrigin := if s.epoch == out.epoch then s.stageOrigin else {}}) := by
  change withLabel name body s = _
  dsimp only [withLabel]
  unfold StateT.run stageTag at ok
  rw [ok]
  rfl

theorem stage_error (name : String) (body : CompileM r α) {msg : String}
    (err : body.run {s with label := s.label ++ stageTag name s.cursor, stageOrigin := s.cursor}
      = .error msg) :
    (withLabel name body).run s = .error (stageTag name s.cursor ++ msg) := by
  change withLabel name body s = _
  dsimp only [withLabel]
  unfold StateT.run stageTag at err
  rw [err]
  rfl

def atTarget (t : Duration) : Anchor := {s.stageOrigin with b := s.stageOrigin.b + t.cycles}

theorem atTime_run (t : Duration) (body : CompileM r α) {x : α} {out : SeqState r}
    (valid : 0 ≤ t.cycles)
    (fits : s.cursor.b ≤ (atTarget s t).b)
    (ok : body.run {s with cursor := atTarget s t, cursorLabel := s.label, pinned := true} =
      .ok (x, out)) :
    (Core.atTime t body).run s = .ok (x, {out with pinned := s.pinned}) := by
  change (Core.atTime t body).run s = _
  have h := before_iff.mpr fits
  simp [atTarget] at h ok
  simp [Core.atTime, require, currentAnchor, valid, h, ok]
  rfl

theorem atTime_reject (t : Duration) (body : CompileM r α)
    (bad : t.cycles < 0 ∨ (atTarget s t).b < s.cursor.b) :
    (Core.atTime t body).run s = .error "stage timeline overrun: cursor is past target anchor" := by
  change (Core.atTime t body).run s = _
  have fail : (decide (0 ≤ t.cycles) && Anchor.before s.cursor (atTarget s t)) = false := by
    rw [← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq, before_iff]
    rintro ⟨valid, fits⟩
    rcases bad with neg | hi
    · omega
    · exact (Int.not_lt.mpr fits) hi
  dsimp only [atTarget] at fail
  simp only [Core.atTime, StateT.run_bind, StateT.run_get, StateT.run_pure, currentAnchor, pure_bind, fail, require]
  <;> rfl

def offsetEntry (δ : Duration) : SeqState r :=
  {s with cursor := ⟨s.cursor.b + δ.cycles⟩, rigid := true, pinned := true}

theorem offset_pointwise (δ : Duration) :
    (offsetEntry s δ).cursor.b = s.cursor.b + δ.cycles := rfl

theorem offset_run (δ : Duration) (body : CompileM r α) {x : α} {out : SeqState r}
    (ok : body.run (offsetEntry s δ) = .ok (x, out)) :
    (Core.offset δ body).run s = .ok (x, {out with
      cursor := s.cursor, cursorLabel := s.cursorLabel, rigid := s.rigid, pinned := s.pinned}) := by
  unfold StateT.run at *
  unfold offsetEntry at ok
  unfold Core.offset
  rw [ok]
  rfl

theorem offset_error (δ : Duration) (body : CompileM r α) {e : String}
    (err : body.run (offsetEntry s δ) = .error e) :
    (Core.offset δ body).run s = .error e := by
  unfold StateT.run at *
  unfold offsetEntry at err
  unfold Core.offset
  rw [err]
  rfl

theorem offset_compose (a b : Duration) (body : CompileM r α) :
    Core.offset a (Core.offset b body) = Core.offset (a + b) body := by
  funext s
  have entry : offsetEntry (offsetEntry s a) b = offsetEntry s (a + b) := by
    change offsetEntry (offsetEntry s a) b = offsetEntry s ⟨a.cycles + b.cycles⟩
    simp [offsetEntry, Int.add_assoc]
  change (Core.offset a (Core.offset b body)).run s = (Core.offset (a + b) body).run s
  cases h : body.run (offsetEntry s (a + b)) with
  | error e =>
    rw [offset_error s _ _ (offset_error _ b body (entry ▸ h)), offset_error s _ _ h]
  | ok pair =>
    obtain ⟨x, out⟩ := pair
    rw [offset_run s _ _ (offset_run _ b body (entry ▸ h)), offset_run s _ _ h]

/-- A wait with no observable action inside the scope adds no time to the island. -/
theorem offset_wait (δ t : Duration) (valid : 0 ≤ t.cycles) :
    (Core.offset δ (CompileM.Core.wait t)).run s = .ok ((), s) := by
  have doneWait := offset_run s δ (CompileM.Core.wait t) (wait_run (offsetEntry s δ) t valid)
  exact doneWait

theorem lead_eq_offset (t : Duration) (body : CompileM r α) (valid : 0 ≤ t.cycles) :
    Core.withLead t body = Core.offset (-t) body := by
  change Core.withLead t body = _
  simp [Core.withLead, MonadProgram.leadOffset, valid, Core.withOffset]

theorem lag_eq_offset (t : Duration) (body : CompileM r α) (valid : 0 ≤ t.cycles) :
    Core.withOffset (MonadProgram.lagOffset t) body = Core.offset t body := by
  change Core.withOffset (MonadProgram.lagOffset t) body = _
  simp [MonadProgram.lagOffset, valid, Core.withOffset]

/-- Opposite shifts cancel, but the rigid, cursor-restoring scope remains. -/
theorem lead_lag (t : Duration) (body : CompileM r α) (valid : 0 ≤ t.cycles) :
    Core.withLead t (Core.withOffset (MonadProgram.lagOffset t) body) = Core.offset 0 body := by
  rw [lead_eq_offset _ _ valid, lag_eq_offset _ _ valid, offset_compose]
  have zero : -t + t = 0 := by
    change Duration.mk (-t.cycles + t.cycles) = Duration.mk 0
    congr 1
    omega
  rw [zero]

theorem lead_run (t : Duration) (body : CompileM r α) {x : α} {out : SeqState r}
    (valid : 0 ≤ t.cycles)
    (ok : body.run {s with
      cursor := ⟨s.cursor.b - t.cycles⟩, rigid := true,
      pinned := true} = .ok (x, out)) :
    (Core.withLead t body).run s = .ok (x, {out with
      cursor := s.cursor, cursorLabel := s.cursorLabel, rigid := s.rigid, pinned := s.pinned}) := by
  rw [lead_eq_offset t body valid]
  simp only [Int.sub_eq_add_neg] at ok
  exact offset_run s (-t) body ok

theorem lag_run (t : Duration) (body : CompileM r α) {x : α} {out : SeqState r}
    (valid : 0 ≤ t.cycles) (ok : body.run (offsetEntry s t) = .ok (x, out)) :
    (Core.withOffset (MonadProgram.lagOffset t) body).run s = .ok (x, {out with
      cursor := s.cursor, cursorLabel := s.cursorLabel, rigid := s.rigid, pinned := s.pinned}) := by
  rw [lag_eq_offset t body valid]
  exact offset_run s t body ok

theorem lead_negative (t : Duration) (body : CompileM r α) (bad : t.cycles < 0) :
    (Core.withLead t body).run s = .error "negative lead" := by
  change (Core.withLead t body).run s = _
  simp [Core.withLead, MonadProgram.leadOffset, Int.not_le.mpr bad, Core.withOffset]
  <;> rfl

theorem lag_negative (t : Duration) (body : CompileM r α) (bad : t.cycles < 0) :
    (Core.withOffset (MonadProgram.lagOffset t) body).run s = .error "negative lag" := by
  change (Core.withOffset (MonadProgram.lagOffset t) body).run s = _
  simp [MonadProgram.lagOffset, Int.not_le.mpr bad, Core.withOffset]
  <;> rfl

end CompileM
end CatSeq
