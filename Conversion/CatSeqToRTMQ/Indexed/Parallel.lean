import Conversion.CatSeqToRTMQ.Indexed.Timing

namespace CatSeq.CompileM.Parallel
open RTMQ.IR

variable {rig : Rig} {s l r out : SeqState rig}

theorem shared_entry (s l : SeqState rig) :
    (fork s).cursor = s.cursor ∧ (rightEntry s l).cursor = s.cursor := ⟨rfl, rfl⟩

theorem shared_claims (s l : SeqState rig) :
    (fork s).rf = {s.rf with uses := {}} ∧ (rightEntry s l).rf = (fork s).rf := ⟨rfl,rfl⟩

theorem frontier_max (x y : Anchor) : (frontier x y).b = max x.b y.b := rfl

theorem frontier_equal (x : Anchor) : frontier x x = x := by
  simp [frontier]

theorem join_ok (h : join s l r = .ok out) :
    Source.Block.checkEffects (clobbers l) (clobbers r) = .ok () ∧
    checkProtection l r = .ok () ∧ checkProtection r l = .ok () ∧
    ∃ rf, l.rf.join r.rf (some s.rf.wiring) = .ok rf ∧
      out = combine s l r rf (frontier l.cursor r.cursor) := by
  cases a : Source.Block.checkEffects (clobbers l) (clobbers r) with
  | error => simp [join, a, Bind.bind, Except.bind] at h
  | ok =>
    cases p : checkProtection l r with
    | error => simp [join, a, p, Bind.bind, Except.bind] at h
    | ok =>
      cases q : checkProtection r l <;>
        simp [join, a, p, q, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      cases hr : l.rf.join r.rf (some s.rf.wiring) <;> simp [hr] at h
      subst out
      simp

theorem join_compatible (h : join s l r = .ok out) :
    Source.Block.Compatible (clobbers l) (clobbers r) ∧
    out.cursor.b = max l.cursor.b r.cursor.b := by
  obtain ⟨checked,_,_,_,_,rfl⟩ := join_ok h
  exact ⟨Source.Block.checkEffects_sound checked,frontier_max _ _⟩

theorem joined_protection (h : join s l r = .ok out) :
    out.rf.supported l.rf.uses ∧ out.rf.supported r.rf.uses := by
  obtain ⟨_,_,_,_,ok,rfl⟩ := join_ok h
  exact (RfClaims.join_compatible ok).2

variable {left : CompileM rig α} {right : CompileM rig β}
  {cl : α → Option β} {cr : β → Option α} {a : α} {b : β}

theorem cancel_left (right : CompileM rig β) (cr : β → Option α)
    (hl : left.run (fork s) = .ok (a, l)) (cancel : cl a = some b) :
    (parWith left right cl cr).run s = .ok ((a, b), s) := by
  unfold StateT.run at *
  simp [Bind.bind, Except.bind, parWith, hl, cancel]
  <;> rfl

theorem cancel_right (hl : left.run (fork s) = .ok (a, l)) (keep : cl a = none)
    (hr : right.run (rightEntry s l) = .ok (b, r)) {a' : α} (cancel : cr b = some a') :
    (parWith left right cl cr).run s = .ok ((a', b), s) := by
  unfold StateT.run at *
  simp [Bind.bind, Except.bind, parWith, hl, keep, hr, cancel]
  <;> rfl


theorem error_left (right : CompileM rig β) (cl : α → Option β) (cr : β → Option α)
    {msg : String} (hl : left.run (fork s) = .error msg) :
    (parWith left right cl cr).run s = .error msg := by
  unfold StateT.run at *
  rw [parWith, hl]
  rfl

theorem error_right (cr : β → Option α) {msg : String}
    (hl : left.run (fork s) = .ok (a, l)) (keep : cl a = none)
    (hr : right.run (rightEntry s l) = .error msg) :
    (parWith left right cl cr).run s = .error msg := by
  unfold StateT.run at *
  simp [Bind.bind, Except.bind, parWith, hl, keep, hr]

theorem uncancelled (hl : left.run (fork s) = .ok (a, l)) (keepL : cl a = none)
    (hr : right.run (rightEntry s l) = .ok (b, r)) (keepR : cr b = none) :
    (parWith left right cl cr).run s = (Prod.mk (a,b) <$> join s l r) := by
  unfold StateT.run at *
  simp [Bind.bind, Except.bind, parWith, hl, keepL, hr, keepR]
  <;> rfl

/-- Pending sites include their due anchors, operations and boundaries. The
    equality is before scheduling, which can coalesce compatible writes. -/
theorem parWith_sound
    (ok : (parWith left right cl cr).run s = .ok ((a,b), out))
    (keepL : cl a = none) (keepR : cr b = none) :
    ∃ l r, left.run (fork s) = .ok (a,l) ∧ right.run (rightEntry s l) = .ok (b,r) ∧
      join s l r = .ok out ∧
      out.cursor.b = max l.cursor.b r.cursor.b ∧
      (∀ i, out.sites i = r.sites i ++ l.sites i ++ s.sites i) ∧
      out.grids = l.grids ++ r.grids ++ s.grids ∧
      out.writes = (s.writes.overlay l.writes).overlay r.writes := by
  cases hl : left.run (fork s) with
  | error => rw [error_left right cl cr hl] at ok; contradiction
  | ok pair =>
    obtain ⟨x, l⟩ := pair
    cases lc : cl x with
    | some => rw [cancel_left right cr hl lc] at ok; cases ok; simp_all
    | none =>
      cases hr : right.run (rightEntry s l) with
      | error => rw [error_right cr hl lc hr] at ok; contradiction
      | ok pair =>
        obtain ⟨y, r⟩ := pair
        cases rc : cr y with
        | some => rw [cancel_right hl lc hr rc] at ok; cases ok; simp_all
        | none =>
          rw [uncancelled hl lc hr rc] at ok
          cases hj : join s l r with
          | error => rw [hj] at ok; cases ok
          | ok u =>
            rw [hj] at ok
            cases ok
            obtain ⟨_, _, _, _, _, eq⟩ := join_ok hj
            refine ⟨l, r, rfl, hr, hj, ?_⟩
            rw [eq]
            exact ⟨frontier_max _ _, fun _ => rfl, rfl, rfl⟩

end CatSeq.CompileM.Parallel
