import RTMQ.Replay.ImageReplay
import RTMQ.Machine.SpecLemmas

namespace RTMQ.Lowering.ImageReplay
open RTMQ.Spec RTMQ.IR

/-- Independent observations of an exact uninterrupted fetch prefix.
    The PC selects every instruction. A hold requires a separate resume. -/
inductive Observed (k : BoardKind) (im : Array Word) :
    Nat → Machine k → Machine k → List Event → Prop where
  | nil : Observed k im 0 s s []
  | step {s u v : Machine k} {op : Instr} {events : Array Event}
      (fetch : im[s.pc]?.bind decode = some op)
      (run : fetchStep im s = some u)
      (record : outputs s.wallClock s.toCoreState op k u.ext.board = .ok events)
      (rest : Observed k im n u v tail) :
      Observed k im (n+1) s v (events.toList ++ tail)

theorem Observed.run {k : BoardKind} {im : Array Word} {s u : Machine k}
    (h : Observed k im n s u events) : runImage im n s = some u := by
  induction h with
  | nil => rfl
  | step _ exec _ _ ih =>
    rw [runImage_eq_iter,Iter,exec,Option.bind_some,← runImage_eq_iter]
    exact ih

theorem Observed.append {k : BoardKind} {s t u : Machine k}
    (a : Observed k im n s t xs) (b : Observed k im m t u ys) :
    Observed k im (n+m) s u (xs ++ ys) := by
  induction a with
  | nil => simpa using b
  | step f h e _ ih =>
    rw [Nat.add_right_comm _ 1,List.append_assoc]
    exact .step f h e (ih b)

theorem Observed.unique {k : BoardKind} {s t u : Machine k}
    (a : Observed k im n s t xs) (b : Observed k im n s u ys) : t = u ∧ xs = ys := by
  refine ⟨Option.some.inj (a.run.symm.trans b.run),?_⟩
  induction a generalizing ys with
  | nil => cases b; rfl
  | step f h e _ ih =>
    cases b with
    | step f' h' e' rest =>
      cases Option.some.inj (f.symm.trans f')
      cases Option.some.inj (h.symm.trans h')
      cases Except.ok.inj (e.symm.trans e')
      rw [ih rest]

structure History (k : BoardKind) (im : Array Word) (n : Nat) (s : Machine k) where
  exit : Machine k
  events : List Event
  observed : Observed k im n s exit events

/-- Keep intermediate captures and same-value PDM writes even if a later
    update overwrites every visible register. No source plan is consulted. -/
def history (k : BoardKind) (im : Array Word) (n : Nat) (s : Machine k) :
    Option (History k im n s) :=
  match n with
  | 0 => some ⟨s,[],.nil⟩
  | m+1 => do
    match f : im[s.pc]?.bind decode with
    | none => none
    | some op =>
      match h : fetchStep im s with
      | none => none
      | some u =>
        match e : outputs s.wallClock s.toCoreState op k u.ext.board with
        | .error _ => none
        | .ok events =>
          let rest ← history k im m u
          return ⟨rest.exit,events.toList ++ rest.events,by
            exact .step f h e rest.observed⟩

end RTMQ.Lowering.ImageReplay
