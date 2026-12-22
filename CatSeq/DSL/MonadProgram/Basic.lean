import CatSeq.Units

namespace CatSeq
open RTMQ.IR

/-- Signed logical time relative to the origin of one sequence epoch.
    Positions from different epochs have no shared time origin. -/
structure LogicalPosition where
  epoch : Nat
  time : Duration
  deriving DecidableEq, Repr

/-- Sequence scopes preserve the effects of their body. Parallel cancellation
    discards the fork; a left cancellation also skips the right action. -/
class MonadTiming (m : Type → Type) extends Monad m where
  position : m LogicalPosition
  check : Bool → String → m Unit
  advance : Duration → m Unit
  stage : String → m α → m α
  atTime : Duration → m α → m α
  /-- Pass the checked signed offset through each scope. Invalid durations
      fail during program construction even when the stack also handles typed errors. -/
  withOffset : Except String Duration → m α → m α
  par2 (left : m α) (right : m β)
    (cancelL : α → Option β := fun _ => none)
    (cancelR : β → Option α := fun _ => none) : m (α × β)

namespace MonadProgram
export MonadTiming (stage atTime withOffset par2)
end MonadProgram

def MonadProgram.leadOffset (d : Duration) : Except String Duration :=
  if 0 ≤ d.cycles then .ok (-d) else .error "negative lead"

def MonadProgram.lagOffset (d : Duration) : Except String Duration :=
  if 0 ≤ d.cycles then .ok d else .error "negative lag"

instance [MonadTiming m] : MonadTiming (ReaderT ρ m) where
  advance d := fun _ => MonadTiming.advance d
  position := fun _ => MonadTiming.position
  check x msg := fun _ => MonadTiming.check x msg
  stage name x := fun env => MonadProgram.stage name (x env)
  atTime t x := fun env => MonadProgram.atTime t (x env)
  withOffset δ x := fun env => MonadProgram.withOffset δ (x env)
  par2 x y l h := fun env => MonadProgram.par2 (x env) (y env) l h

def MonadProgram.cancelError (f : α → Option β) : Except ε α → Option (Except ε β)
  | .error e => some (.error e)
  | .ok a => Except.ok <$> f a

instance [MonadTiming m] : MonadTiming (ExceptT ε m) where
  advance d := liftM (MonadTiming.advance (m := m) d)
  position := liftM (MonadTiming.position (m := m))
  check x msg := liftM (MonadTiming.check (m := m) x msg)
  stage name x := ExceptT.mk (MonadProgram.stage name x.run)
  atTime t x := ExceptT.mk (MonadProgram.atTime t x.run)
  withOffset δ x := ExceptT.mk (MonadProgram.withOffset δ x.run)
  par2 x y l h := ExceptT.mk do
    let (a, b) ← MonadProgram.par2 x.run y.run (MonadProgram.cancelError l) (MonadProgram.cancelError h)
    return do return (← a, ← b)

/-- Append-only output accumulated in program order, or left then right at a fork. -/
structure WriterT (ω : Type) (m : Type → Type) (α : Type) where
  run : m (α × ω)

def MonadProgram.cancelLog [EmptyCollection ω] (f : α → Option β) (p : α × ω) : Option (β × ω) :=
  (f p.1).map (·, ∅)

namespace WriterT

instance [Monad m] [EmptyCollection ω] [Append ω] : Monad (WriterT ω m) where
  pure x := ⟨pure (x, ∅)⟩
  bind x f := ⟨do
    let (a, w) ← x.run
    let (b, v) ← (f a).run
    return (b, w ++ v)⟩

instance [Monad m] [EmptyCollection ω] : MonadLift m (WriterT ω m) where
  monadLift x := ⟨do return (← x, ∅)⟩

instance [MonadExceptOf ε m] : MonadExceptOf ε (WriterT ω m) where
  throw e := ⟨throw e⟩
  tryCatch x handle := ⟨tryCatchThe ε x.run fun e => (handle e).run⟩

def tell [Monad m] [EmptyCollection ω] [Append ω] (log : ω) : WriterT ω m Unit :=
  ⟨pure ((), log)⟩

instance [MonadTiming m] [EmptyCollection ω] [Append ω] : MonadTiming (WriterT ω m) where
  advance d := liftM (MonadTiming.advance (m := m) d)
  position := liftM (MonadTiming.position (m := m))
  check x msg := liftM (MonadTiming.check (m := m) x msg)
  stage name x := ⟨MonadProgram.stage name x.run⟩
  atTime t x := ⟨MonadProgram.atTime t x.run⟩
  withOffset δ x := ⟨MonadProgram.withOffset δ x.run⟩
  par2 x y l h := ⟨do
    let ((a, w), (b, v)) ← MonadProgram.par2 x.run y.run (MonadProgram.cancelLog l) (MonadProgram.cancelLog h)
    return ((a, b), w ++ v)⟩

end WriterT

/-- Write to the enclosing writer from inside a sequence transformer stack. -/
class MonadWriter (ω : outParam Type) (m : Type → Type) where
  tell : ω → m Unit

instance [Monad m] [EmptyCollection ω] [Append ω] : MonadWriter ω (WriterT ω m) :=
  ⟨WriterT.tell⟩

instance [MonadWriter ω m] : MonadWriter ω (ReaderT ρ m) :=
  ⟨fun w _ => MonadWriter.tell w⟩

instance [Monad m] [MonadWriter ω m] : MonadWriter ω (ExceptT ε m) :=
  ⟨fun w => liftM (MonadWriter.tell (m := m) w)⟩

/-- Schedule the body earlier and restore the caller's cursor. -/
def MonadProgram.lead [MonadTiming m] (d : Duration) (act : m α) : m α :=
  MonadProgram.withOffset (MonadProgram.leadOffset d) act

/-- Schedule the body later without advancing the caller or a parallel join. -/
def MonadProgram.lag [MonadTiming m] (d : Duration) (act : m α) : m α :=
  MonadProgram.withOffset (MonadProgram.lagOffset d) act

export MonadWriter (tell)
export MonadTiming (stage par2)
export MonadProgram (lead lag)

/-- Advance the current sequence cursor by a nonnegative duration. -/
def wait [MonadTiming m] (d : Duration) : m Unit :=
  MonadTiming.advance d

abbrev atTime [MonadTiming m] (t : Duration) (body : m α) := MonadProgram.atTime t body
abbrev withLead [MonadTiming m] (d : Duration) (act : m α) := MonadProgram.lead d act
abbrev withLag [MonadTiming m] (d : Duration) (act : m α) := MonadProgram.lag d act

def parAll [MonadTiming m] (xs : List (m Unit)) : m Unit :=
  xs.foldr (fun x y => discard (MonadProgram.par2 x y)) (pure ())

/-- Read the epoch and cursor together. -/
def currentPosition [MonadTiming m] : m LogicalPosition := MonadTiming.position

/-- Logical cursor in the current epoch, in hardware cycles. -/
def currentCursor [MonadTiming m] : m Duration :=
  LogicalPosition.time <$> currentPosition

scoped syntax &"at" term:max "do" doSeq : doElem
scoped syntax &"lead" term:max "do" doSeq : doElem
scoped syntax &"lag" term:max "do" doSeq : doElem
scoped syntax &"stage" str "do" doSeq : doElem
scoped syntax "par" "|" doSeq ("|" doSeq)* : doElem

scoped macro_rules
  | `(doElem| at $t do $body:doSeq) => `(doElem| CatSeq.atTime $t (do $body))
  | `(doElem| lead $t do $body:doSeq) => `(doElem| CatSeq.withLead $t (do $body))
  | `(doElem| lag $t do $body:doSeq) => `(doElem| CatSeq.withLag $t (do $body))
  | `(doElem| stage $name:str do $body:doSeq) => `(doElem| MonadProgram.stage $name (do $body))
  | `(doElem| par | $first:doSeq $[| $arms:doSeq]*) =>
    `(doElem| CatSeq.parAll [(do $first), $[(do $arms)],*])

end CatSeq
