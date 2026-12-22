import CatSeq.Analysis.Control
import CatSeq.Dialect.Func.Callable

namespace CatSeq.Source
open RTMQ.IR Template

/-- Fixed consumers share the same timing and synchronization checks.
Keep the source region available to consumers that support event waits. -/
def Body.fixedPlan (body : Body r Γ ts) (name : String) :
    Except String (ControlIR.Timed body.region) :=
  (ControlIR.timed body.region "synchronization inside a fixed CALL").mapError
    (fun msg => s!"[{name}] {msg}")

def Callable.fixedTrace (c : Callable r ps ts) :
    Except String (Trace r (arguments ps) (Time Schema.empty)) := do
  let body ← c.body
  return (← body.fixedPlan c.name).trace

theorem Callable.fixedTrace_sound (c : Callable r ps ts) (body : Body r (arguments ps) ts)
    (h : c.body = .ok body) (b : Binding Schema.empty) (ok : c.fixedTrace = .ok trace) :
    trace.eval b = body.region.reference b 0 0 := by
  unfold fixedTrace at ok
  rw [h] at ok
  cases sched : body.fixedPlan c.name with
  | error => simp [sched,bind,Except.bind] at ok
  | ok t =>
    simp [sched,bind,Except.bind,pure,Except.pure] at ok
    cases ok
    exact t.observations b

/-- A fixed duration can be available even when a flat device trace
cannot represent the callee's control flow. -/
def Callable.duration (c : Callable r ps ts) : Except String Duration := do
  let body ← c.body
  let summary ← (body.region.controlSummary (fun e => nomatch e) true).mapError
    (fun msg => s!"[{c.name}] {msg}")
  return ⟨← summary.fixedReturn⟩

def Callable.localDuration (c : Callable r ps ts) : Except String Nat :=
  c.duration.map (·.cycles.toNat)

theorem Callable.localDuration_eq (c : Callable r ps ts) (h : c.duration = .ok d) :
    c.localDuration = .ok d.cycles.toNat := by
  unfold localDuration
  rw [h]
  rfl

end CatSeq.Source
