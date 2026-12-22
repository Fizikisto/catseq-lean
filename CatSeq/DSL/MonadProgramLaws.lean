import CatSeq.DSL.Builder

namespace CatSeq.MonadProgram

variable {m : Type → Type} {α β ε ρ ω : Type}

/- These equations describe the supplied instances. They assume no extra laws
   for a user-defined MonadProgram. In particular no associativity or commutativity
   of output is needed for a single binary join. -/
section Reader
variable [MonadTiming m] (env : ρ) (x : ReaderT ρ m α) (y : ReaderT ρ m β)

theorem reader_position : (currentPosition : ReaderT ρ m LogicalPosition).run env = currentPosition := rfl
theorem reader_wait (t : Duration) :
    (wait t : ReaderT ρ m Unit).run env = wait t := rfl
theorem reader_stage (n : String) : (stage n x).run env = stage n (x.run env) := rfl
theorem reader_at (t : Duration) : (atTime t x).run env = atTime t (x.run env) := rfl
theorem reader_lead (t : Duration) : (lead t x).run env = lead t (x.run env) := rfl
theorem reader_lag (t : Duration) : (lag t x).run env = lag t (x.run env) := rfl
theorem reader_offset (δ : Except String Duration) :
    (withOffset δ x).run env = withOffset δ (x.run env) := rfl
theorem reader_par (l : α → Option β) (h : β → Option α) :
    (par2 x y l h).run env = par2 (x.run env) (y.run env) l h := rfl
end Reader

section Writer
variable [EmptyCollection ω] [Append ω] [MonadTiming m] (x : WriterT ω m α) (y : WriterT ω m β)

theorem writer_position : (currentPosition : WriterT ω m LogicalPosition).run = (do return (← currentPosition, ∅)) := rfl
theorem writer_wait (t : Duration) :
    (wait t : WriterT ω m Unit).run = (do return (← wait t, ∅)) := rfl
theorem writer_stage (n : String) : (stage n x).run = stage n x.run := rfl
theorem writer_at (t : Duration) : (atTime t x).run = atTime t x.run := rfl
theorem writer_lead (t : Duration) : (lead t x).run = lead t x.run := rfl
theorem writer_lag (t : Duration) : (lag t x).run = lag t x.run := rfl
theorem writer_offset (δ : Except String Duration) :
    (withOffset δ x).run = withOffset δ x.run := rfl

theorem writer_par (l : α → Option β) (h : β → Option α) :
    (par2 x y l h).run = (do
      let ((a,w), (b,v)) ← par2 x.run y.run (cancelLog l) (cancelLog h)
      return ((a,b), w ++ v)) := rfl
end Writer

section Except
variable [MonadTiming m] (x : ExceptT ε m α) (y : ExceptT ε m β)

theorem except_position : (currentPosition : ExceptT ε m LogicalPosition).run = (Except.ok <$> currentPosition) := rfl
theorem except_wait (t : Duration) :
    (wait t : ExceptT ε m Unit).run = (Except.ok <$> wait t) := rfl
theorem except_stage (n : String) : (stage n x).run = stage n x.run := rfl
theorem except_at (t : Duration) : (atTime t x).run = atTime t x.run := rfl
theorem except_lead (t : Duration) : (lead t x).run = lead t x.run := rfl
theorem except_lag (t : Duration) : (lag t x).run = lag t x.run := rfl
theorem except_offset (δ : Except String Duration) :
    (withOffset δ x).run = withOffset δ x.run := rfl

theorem except_par (l : α → Option β) (h : β → Option α) :
    (par2 x y l h).run = (do
      let (a,b) ← par2 x.run y.run (cancelError l) (cancelError h)
      return do return (← a, ← b)) := rfl
end Except

theorem currentCursor_eq_position [MonadTiming m] :
    (currentCursor : m Duration) = (LogicalPosition.time <$> currentPosition) := rfl

open RTMQ.IR Source

variable {r : Rig} {Γ : Scope} {E : Type} {ctx : BuildContext r Γ E}
  {p q : Block r Γ E} {a : α} {b : β} {l : α → Option β} {h : β → Option α}

section Logs
variable [EmptyCollection ω] [Append ω] {x : WriterT ω (Build r Γ E) α}
  {y : WriterT ω (Build r Γ E) β} {w v : ω}

/-- The joined source block survives the log projection, followed by its pure return.
    Append follows branch order, independent of the timestamps in each log. -/
theorem writer_join (hx : x.run.fromContext ctx.left.left = .ok ((a,w), p))
    (hy : y.run.fromContext ctx.left.right = .ok ((b,v), q))
    (hl : l a = none) (hh : h b = none) :
    (par2 x y l h).run.fromContext ctx = .ok (((a,b), w ++ v), .seq (.par p q) (.wait (.fixed 0))) := by
  simp only [cancelLog, MonadTiming.par2, Bind.bind, Except.bind,
    Pure.pure, Except.pure, hx, hl, hy, hh]
  rfl

theorem writer_cancel_left (y : WriterT ω (Build r Γ E) β) (h : β → Option α)
    (hx : x.run.fromContext ctx.left.left = .ok ((a,w), p)) (hl : l a = some b) :
    (par2 x y l h).run.fromContext ctx = .ok (((a,b), w ++ ∅), .wait (.fixed 0)) := by
  rw [writer_par, Build.bind_empty _
    (Build.cancel_left (y := y.run) (h := cancelLog h) (l := cancelLog l)
      hx (by simp [cancelLog, hl] : cancelLog l (a,w) = some (b,∅)))]
  rfl

theorem writer_cancel_right (hx : x.run.fromContext ctx.left.left = .ok ((a,w), p))
    (hy : y.run.fromContext ctx.left.right = .ok ((b,v), q))
    (hl : l a = none) {a' : α} (hh : h b = some a') :
    (par2 x y l h).run.fromContext ctx = .ok (((a',b), ∅ ++ v), .wait (.fixed 0)) := by
  rw [writer_par, Build.bind_empty _
    (Build.cancel_right (h := cancelLog h) (l := cancelLog l)
      hx (by simp [cancelLog, hl]) hy (by simp [cancelLog, hh] : cancelLog h (b,v) = some (a',∅)))]
  rfl
end Logs

section Errors
variable {x : ExceptT ε (Build r Γ E) α} {y : ExceptT ε (Build r Γ E) β} {e : ε}

theorem except_left (y : ExceptT ε (Build r Γ E) β) (l : α → Option β) (h : β → Option α)
    (hx : x.run.fromContext ctx.left.left = .ok (.error e, p)) :
    (par2 x y l h).run.fromContext ctx = .ok (.error e, .wait (.fixed 0)) := by
  rw [except_par, Build.bind_empty _
    (Build.cancel_left (y := y.run) (h := cancelError h) (l := cancelError l)
      hx (b := .error e) rfl)]
  rfl

theorem except_right (h : β → Option α)
    (hx : x.run.fromContext ctx.left.left = .ok (.ok a, p)) (hl : l a = none)
    (hy : y.run.fromContext ctx.left.right = .ok (.error e, q)) :
    (par2 x y l h).run.fromContext ctx = .ok (.error e, .wait (.fixed 0)) := by
  rw [except_par, Build.bind_empty _
    (Build.cancel_right (h := cancelError h) (l := cancelError l)
      hx (by simp [cancelError, hl]) hy (replacement := .error e) rfl)]
  rfl
end Errors

/-- With WriterT outside ExceptT a typed failure has no output pair.
    Neither branch supplies a log to the caller, even on a right failure. -/
theorem writer_except_error [EmptyCollection ω] [Append ω]
    (x : WriterT ω (ExceptT ε (Build r Γ E)) α) (y : WriterT ω (ExceptT ε (Build r Γ E)) β)
    {e : ε}
    (err : (par2 x.run y.run (cancelLog l) (cancelLog h)).run.fromContext ctx.left =
      .ok (.error e, .wait (.fixed 0))) :
    (par2 x y l h).run.run.fromContext ctx = .ok (.error e, .wait (.fixed 0)) := by
  rw [writer_par, ExceptT.run_bind, Build.bind_empty _ err]
  rfl

end CatSeq.MonadProgram
