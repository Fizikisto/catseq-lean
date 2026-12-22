import Tests.MachineFixture
import Pipeline.RTMQ

namespace Tests.ErgonomicCall.MonadProgramTest
open CatSeq RTMQ.IR RTMQ.Spec

private abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
private abbrev Base := ProgramM rack
private def fabric : BroadcastPlan rack := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
private def pin (n : Fin 32) : TtlOut rack := .master 0 rfl n

private structure Ctx where
  output : TtlOut rack
  code : Bool

rtdef marked (t : TtlOut r) := fun (code : .bit) => do
  Source.Builder.choose (.flag code) t.high (pure ())

private def bare [MonadProgram rack m] (ctx : Ctx) : m Unit := do
  stage "shot" do
    at 2·us do
      lead 1·us do (pin 8).high
      par
      | ctx.output.pulse 1·us
      | (pin 10).pulse 2·us
    wait 1·us
    call (marked (pin 11)) ctx.code

private def reader [MonadProgram rack m] : ReaderT Ctx m Unit := do
  stage "shot" do
    at 2·us do
      lead 1·us do (pin 8).high
      par
      | (← read).output.pulse 1·us
      | (pin 10).pulse 2·us
    wait 1·us
    call (marked (pin 11)) (← read).code

-- Definitional equality covers the entire frontend kernel and function environment,
-- including fields which contain functions and have no byte serialization.
example (ctx : Ctx) : (ProgramM.lower (reader.run ctx : Base Unit)).runRTProgram =
    (ProgramM.lower (bare ctx : Base Unit)).runRTProgram := rfl

example (ctx : Ctx) : (reader.run ctx : ProgramM rack Unit) = bare ctx := rfl

private abbrev Event := Duration × String
private abbrev Log := Array Event

private def logged : WriterT Log Base Unit := do
  stage "log" do
    at 2·us do
      par
      | tell #[(← currentCursor, "left start")]
        wait 3·us
        tell #[(← currentCursor, "left end")]
      | lead 1·us do tell #[(← currentCursor, "right lead")]
        wait 1·us
        tell #[(← currentCursor, "right end")]
    tell #[(← currentCursor, "joined")]

private def failing (left : Bool) : ExceptT String Base Unit := do
  par
  | (pin 8).high
    if left then throw "left"
  | (MonadTiming.check (!left) "right branch unexpectedly ran")
    (pin 8).high
    throw "right"
  (MonadTiming.check false "continued after failure")

private inductive Err where
  | reject
  deriving DecidableEq

structure Panel (r : Rig) where
  gate : TtlOut r
  deriving Bundle, PatchableBundle

private abbrev Stack := ReaderT Ctx (WriterT Log (ExceptT Err Base))

-- WriterT outside ExceptT has no output pair on typed failure. A left
-- failure must skip the right arm even if it would fail in the base monad.
private def cancelledLog (left : Bool) : Stack Unit := do
  par
  | (← read).output.high
    tell #[(← currentCursor, "left")]
    if left then throw Err.reject
  | (MonadTiming.check (!left) "unexpected right arm")
    wait 1·us
    tell #[(← currentCursor, "right")]
    throw Err.reject

private def combined : Stack Unit := do
  stage "combined" do
    at 2·us do
      par
      | let panel := Panel.mk (← read).output
        panel.set {gate := true}
        tell #[(← currentCursor, "left")]
      | lead 1·us do tell #[(← currentCursor, "right")]
    if (← read).code == false then throw Err.reject
    wait 1·us
    call (marked (pin 11)) (← read).code

-- Typecheck each channel family in an abstract sequence monad, including patches.
private def channels [MonadProgram r m] [p : PatchableBundle r B] (b : B) (patch : p.Patch)
    (t : TtlOut r) (rf : RfChan r) (bank : RfBank r n) (dac : DacOut r) : m Unit := do
  t.low
  rf.on
  rf.set 0 .zero
  rf.rampFreq 0 2·us
  rf.rampAmp .zero 2·us
  rf.rampTo 0 .zero 2·us
  rf.off
  bank.on
  bank.setGrid []
  bank.rampAmp [] 2·us
  bank.off
  dac.set 0
  Bundle.set b patch

-- Neither compiler actions nor arbitrary state have a frontend merge policy.
example : True := by
  fail_if_success have := (inferInstance : MonadProgram rack (StateT Nat Base))
  fail_if_success have := (inferInstance : MonadTiming (CompileM rack))
  fail_if_success have := (inferInstance : MonadDevice rack Source.Ty.Value (CompileM rack))
  fail_if_success have := (inferInstance : MonadProgram rack (CompileM rack))
  trivial

-- The same service must work in a bare sequence and under the whole stack.
private def waitAndRead [MonadProgram r m] (dt : Duration) : m Duration := do
  wait dt
  currentCursor

private def checkWait : IO Unit := do
  let stack (dt : Duration) : Stack Duration := do
    stage "timed" do
      wait 2·us
      lead 1·us do tell #[(← waitAndRead dt, "early")]
      lag 1·us do tell #[(← waitAndRead dt, "late")]
      waitAndRead 0
  let ctx := Ctx.mk (pin 9) true
  let (result, state) ← IO.ofExcept ((ProgramM.lower (stack 4·us ctx).run.run).run {})
  let .ok (t, entries) := result | throw (IO.userError "unexpected typed wait failure")
  unless t == 2·us && state.cursor == ⟨500⟩ && entries == #[(5·us,"early"),(7·us,"late")] do
    throw (IO.userError "wait changed the scope cursor or writer output")
  let .error "[timed] negative wait duration" := (ProgramM.lower (stack (-4·ns) ctx).run.run).run {}
    | throw (IO.userError "negative wait did not fail in the base sequence")
  let (bareTime, _) ← IO.ofExcept ((ProgramM.lower (waitAndRead 4·us : Base Duration)).run {})
  unless bareTime == 4·us do throw (IO.userError "bare wait duration")

private def scanCursor (hi : Duration) : Except String LogicalPosition := do
  let s ← Template.Schema.create [⟨"time",.duration ⟨21⟩,.duration hi⟩]
  let w ← Source.Expr.parameter {schema:=s} "time" .duration
  let p : Source.Builder rack {schema:=s} LogicalPosition := do
    Source.Builder.waitFor w
    currentPosition
  return (← p.run).1

private def checkPositions (ctx : Ctx) (words : Array Word) : IO Unit := do
  let recorded : WriterT (Array LogicalPosition) Base Duration := do
    par
      | lag 2·us do tell #[← currentPosition]
      | lead 1·us do tell #[← currentPosition]
    let start ← currentCursor
    bare ctx
    return start
  let ((start, log), linked) ← IO.ofExcept (compileWithResult fabric recorded.run)
  unless log == #[⟨0, 2·us⟩, ⟨0, -(1·us)⟩] && start == 0 do
    throw (IO.userError "logical positions or sequence result changed")
  unless linked.imagesAt 0 0 == words do
    throw (IO.userError "recording positions changed the linked image")

  let triggered : Base LogicalPosition := do
    wait 2·us
    waitTrigger {board := 0, source := .gpio 8}
    currentPosition
  let (pos, _) ← IO.ofExcept (compileWithResult fabric triggered)
  unless pos == ⟨1, 0⟩ do throw (IO.userError "trigger did not start a new epoch")
  let (point : LogicalPosition) ← IO.ofExcept (scanCursor ⟨21⟩)
  unless point == ⟨0, ⟨21⟩⟩ do throw (IO.userError "singleton position")
  let .error "currentCursor varies over the parameter domain" := scanCursor ⟨24⟩
    | throw (IO.userError "expected ambiguous position to fail elaboration")
  let invalid : CompileM rack Unit := do
    CompileM.resyncBarrier .initial
    CompileM.resyncBarrier .initial
  let .error "invalid startup barrier phase" := Tests.MachineFixture.link fabric invalid
    | throw (IO.userError "expected repeated startup barrier to fail linking")

def check : IO Unit := do
  checkWait
  let ctx := Ctx.mk (pin 9) true
  let raw ← IO.ofExcept (compileSeqLinked fabric (bare ctx : Base Unit))
  let (_, point) ← IO.ofExcept (CatSeq.compile (.single (0 : BoardId rack)) (bare ctx))
  let (_, wrapped) ← IO.ofExcept (CatSeq.compile (.single (0 : BoardId rack)) (reader.run ctx))
  let words := raw.imagesAt 0 0
  unless !words.isEmpty && words == point.primary && words == wrapped.primary do
    throw (IO.userError "ReaderT changed the compiled image")
  checkPositions ctx words
  let (((), log), _) ← IO.ofExcept ((ProgramM.lower logged.run).run {})
  unless log == #[(2·us,"left start"),(5·us,"left end"),(1·us,"right lead"),
      (3·us,"right end"),(5·us,"joined")] do throw (IO.userError s!"parallel timestamps: {repr log}")
  for (left, expected) in [(true,"left"),(false,"right")] do
    let (result, state) ← IO.ofExcept ((ProgramM.lower (failing left).run).run {})
    unless (match result with | .error e => e == expected | .ok _ => false) && (state.sites 0).isEmpty do
      throw (IO.userError "parallel error failed to cancel the fork")
    let (cancelled, restored) ← IO.ofExcept ((ProgramM.lower (cancelledLog left ctx).run.run).run {cursor := ⟨7⟩})
    let .error .reject := cancelled | throw (IO.userError "typed failure returned a log")
    unless restored.cursor == ⟨7⟩ && (restored.sites 0).isEmpty do
      throw (IO.userError "combined stack did not roll back")
  let arm (name : String) : WriterT Log Base Unit := tell #[(0, name)]
  for left in [true, false] do
    let ((_, kept), _) ← IO.ofExcept ((ProgramM.lower (par2 (arm "L") (arm "R")
      (fun _ => if left then some () else none) (fun _ => some ())).run).run {})
    unless kept == #[(0, if left then "L" else "R")] do
      throw (IO.userError "wrong log on explicit cancellation")
  let (res, _) ← IO.ofExcept ((ProgramM.lower (combined.run ctx).run.run).run {})
  let .ok ((), events) := res | throw (IO.userError "combined stack failed")
  unless events == #[(2·us,"left"),(1·us,"right")] do throw (IO.userError "combined logs differ")
  let (failed, _) ← IO.ofExcept ((ProgramM.lower (combined.run {ctx with code := false}).run.run).run {})
  unless failed matches .error .reject do throw (IO.userError "combined stack lost its typed error")
  IO.println s!"MonadProgram: equal frontend IR and {words.size} image words, scoped waits, parallel timestamps, both error arms and combined stack passed"

end Tests.ErgonomicCall.MonadProgramTest
