import RTMQ.Conversion.ScheduleToMachine.Master
import Pipeline.RTMQ.Host.Layout

/-! Host binding preserves one logical origin per epoch. Pass a BroadcastPlan
to link the complete RTProgram including startup, waits, barriers and shutdown.
Without a fabric, the entry contract is one quiet, timer-enabled island. -/
open CatSeq
namespace Pipeline.RTMQ.Host
open RTMQ.IR Template Source

variable {s : Schema} {r : Rig} {a : Binding s}

/-- Keep physical duration distinct from the source cursor and named stamps. -/
structure Clock {s : Schema} (a : Binding s) where
  expr : Operand s Int
  value : Duration
  valid : value.cycles = expr.eval a

private def clock (a : Binding s) (x : Time s) : Clock a :=
  ⟨.affine x.ticks, x.eval a, rfl⟩

private def Clock.refresh (b : Binding s) (c : Clock a) : Clock b :=
  if h : Agree c.expr.keys a b then
    ⟨c.expr, c.value, c.valid.trans (c.expr.stable a b h)⟩
  else ⟨c.expr, ⟨c.expr.eval b⟩, rfl⟩

structure Timing {s : Schema} (a : Binding s) where
  duration : Clock a
  cursor : Clock a
  latestEffect : Option (Clock a)
  shift : Clock a
  origin : Clock a
  stamps : List (String × Clock a)

private def Timing.refresh (b : Binding s) (t : Timing a) : Timing b :=
  ⟨t.duration.refresh b, t.cursor.refresh b, t.latestEffect.map (Clock.refresh b),
   t.shift.refresh b, t.origin.refresh b, t.stamps.map (Prod.map id (Clock.refresh b))⟩

structure Shot (r : Rig) (s : Schema) where
  private mk ::
  binding : Binding s
  boards : Vector ((p : Board s) × Image p binding) r.boards.size
  timing : Epochs r (Timing binding)

def Timing.ofIsland (a : Binding s) (island : Island r s) : Timing a :=
  let stamps := island.trace.events.filterMap fun (e,t) => match e with
    | .stamp name => some (name, clock a t)
    | _ => none
  ⟨clock a (island.origin + island.finish), clock a island.trace.cursor,
    island.latestEffect.map (clock a), clock a island.shift, clock a island.origin, stamps⟩

def compile (schedule : Schedule r s) (a : Binding s) (fabric : Option (BroadcastPlan r) := none) :
    Except String (Shot r s) := do
  let boards ← Vector.ofFnM (n := r.boards.size) fun i => do
    prepare a (← layout schedule i fabric)
  return ⟨a, boards, schedule.epochs.map (Timing.ofIsland a)⟩

structure Update (old : Shot r s) where
  private mk ::
  binding : Binding s
  deltas : (i : BoardId r) → Delta old.boards[i].2 binding
  timing : Epochs r (Timing binding)

def Shot.bind (old : Shot r s) (b : Binding s) : Update old :=
  let ds := Vector.ofFn (n := r.boards.size) fun i => (old.boards[i].2.bind b).edits
  ⟨b, fun i => ⟨ds[i], by simp [ds, Image.bind]⟩, old.timing.map (Timing.refresh b)⟩

def Update.materialize {old : Shot r s} (u : Update old) : Shot r s :=
  ⟨u.binding, Vector.ofFn fun i => ⟨old.boards[i].1, (u.deltas i).materialize⟩, u.timing⟩

/-- Every board of the materialized shot has the original symbol table and
exactly the image returned by full linking at the new assignment. -/
theorem Update.matches_link {old : Shot r s} (u : Update old) (i : BoardId r) :
    old.boards[i].1.reference u.binding =
      some (old.boards[i].1.sym, u.materialize.boards[i.val].2.data) := by
  unfold materialize
  dsimp only
  rw [Vector.getElem_ofFn]
  exact (u.deltas i).matches_link

/-- Prepare the declared domain once and link a complete initial shot. Reuse
the returned shot with `Shot.bind` for subsequent assignments. -/
def compileTemplate (fabric : BroadcastPlan r) (program : Builder r {schema := s} α)
    (a : Binding s) : Except String (α × Shot r s) := do
  let (result, schedule) ← program.prepare fabric.master fabric.masterKind
  return (result, ← compile schedule a (some fabric))

theorem compiled_board {schedule : Schedule r s} {fabric : BroadcastPlan r}
    {shot : Shot r s} (ok : compile schedule a (some fabric) = .ok shot) (i : BoardId r) :
    ∃ ps, layout schedule i (some fabric) = .ok ps ∧
      ∃ image, prepare a ps = .ok image ∧ shot.boards[i].1.body = image.1.body := by
  unfold compile at ok
  obtain ⟨boards,all,eq⟩ := Block.bind_ok ok
  obtain ⟨ps,hp,h⟩ := Block.bind_ok (Source.vector_ok all i)
  cases eq
  exact ⟨ps,hp,_,h,rfl⟩

open RTMQ.Spec RTMQ.Lowering RTMQ.Lowering.Master in
theorem compiled_stream {fabric : BroadcastPlan r} {schedule : Schedule r s}
    {old : Shot r s} {island : Island r s} {entry : State} {y : View} {b : Binding s}
    (solo : Barrier.receivers fabric = []) (single : schedule.epochs = .last island)
    (compiled : compile schedule a (some fabric) = .ok old) (launch : Launch entry)
    (steps : IslandCommits island fabric.master b ((view entry).delay 2) y) :
    ∃ u, Complete (old.bind b).materialize.boards[fabric.master.val].2.data entry u y := by
  obtain ⟨ps,ok,img,linked,e⟩ := compiled_board compiled fabric.master
  obtain ⟨xs,code,run⟩ := layout_master solo single steps ok
  obtain ⟨eq,size⟩ := code.prepared linked
  unfold Update.materialize
  dsimp only
  rw [Vector.getElem_ofFn,Image.exactWords]
  change ∃ u, Complete (full old.boards[fabric.master].1.body b).toArray entry u y
  rw [e,eq]
  exact run.complete launch (by simp [startup,shutdown,Straight.startup,Straight.shutdown] at size; omega)

private theorem refresh_clock (a b : Binding s) (t : Time s) :
    (clock a t).refresh b = clock b t := by
  unfold Clock.refresh
  split
  · rename_i h
    have eq := (clock a t).expr.stable a b h
    change (t.eval a).cycles = (t.eval b).cycles at eq
    have time : t.eval a = t.eval b := congrArg Duration.mk eq
    simp [clock, time]
  · rfl

private theorem refresh_timing (a b : Binding s) (i : Island r s) :
    (Timing.ofIsland a i).refresh b = Timing.ofIsland b i := by
  have stamps (es : List (UserEvent r {schema := s} × Time s)) :
      ((es.filterMap fun (e,t) => match e with
        | .stamp name => some (name, clock a t)
        | _ => none).map (Prod.map id (Clock.refresh b))) =
      es.filterMap fun (e,t) => match e with
        | .stamp name => some (name, clock b t)
        | _ => none := by
    induction es with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨e,t⟩ := row
      cases e <;> simp [ih, refresh_clock]
  unfold Timing.refresh Timing.ofIsland
  cases i.latestEffect <;> simp [refresh_clock] <;> exact stamps _

/-- The timing invariant is closed under repeated rebinding, including
unchanged assignments and empty epochs. -/
theorem Shot.bind_timing (old : Shot r s) (schedule : Schedule r s)
    (ok : old.timing = schedule.epochs.map (Timing.ofIsland old.binding)) (b : Binding s) :
    (old.bind b).materialize.timing = schedule.epochs.map (Timing.ofIsland b) := by
  change old.timing.map (Timing.refresh b) = _
  rw [ok]
  clear ok
  induction schedule.epochs with
  | last x => simp [Epochs.map, refresh_timing]
  | sync x cut xs ih => simp [Epochs.map, refresh_timing, ih]

private theorem compile_timing {schedule : Schedule r s} {fabric : Option (BroadcastPlan r)}
    {shot : Shot r s} (ok : compile schedule a fabric = .ok shot) :
    shot.binding = a ∧ shot.timing = schedule.epochs.map (Timing.ofIsland shot.binding) := by
  unfold compile at ok
  cases h : Vector.ofFnM (n := r.boards.size) (fun i => do
        prepare a (← layout schedule i fabric)) with
  | error => rw [h] at ok; contradiction
  | ok boards => rw [h] at ok; cases ok; exact ⟨rfl,rfl⟩

/-- The logical part of the exported timing, in source order. -/
def Timing.logical (t : Timing a) : Duration × List (String × Duration) :=
  (t.cursor.value, t.stamps.map fun (name,c) => (name,c.value))

def logicalTrace (t : UserTrace r {schema := s} Duration) : Duration × List (String × Duration) :=
  (t.cursor, t.events.filterMap fun (e,d) => match e with
    | .stamp name => some (name,d)
    | _ => none)

private theorem logical_timing (b : Binding s) (i : Island r s) :
    (Timing.ofIsland b i).logical = logicalTrace (i.bind b).trace := by
  unfold Timing.logical Timing.ofIsland logicalTrace Island.bind Trace.eval
  apply Prod.ext
  · rfl
  · dsimp only
    induction i.trace.events with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨e,t⟩ := row
      simp [clock] at ih
      cases e <;> simp [clock, ih]

private theorem logical_epochs (plan : Schedule r s) (b : Binding s) :
    (plan.epochs.map (Timing.ofIsland b)).map Timing.logical =
      ((plan.bind b).map BoundIsland.trace).map logicalTrace := by
  unfold Schedule.bind
  induction plan.epochs with
  | last => simp [Epochs.map, logical_timing]
  | sync i cut rest ih => simp [Epochs.map, logical_timing, ih]

/-- One accepted program supplies the result, source trace, refreshed clocks
and the layout used by the reference linker. Execution requires separate
machine evidence for the chosen entry state and input tape. -/
theorem compileTemplate_sound {fabric : BroadcastPlan r} {program : Builder r {schema := s} α}
    {result : α} {shot : Shot r s}
    (ok : compileTemplate fabric program a = .ok (result, shot)) :
    ∃ tree, ∃ plan : Schedule r s, program.run = .ok (result, tree) ∧
      Program.compile fabric.master fabric.masterKind tree.epochs = .ok plan ∧
      compile plan a (some fabric) = .ok shot ∧
      shot.binding = a ∧ shot.timing = plan.epochs.map (Timing.ofIsland shot.binding) ∧
      ∀ b : Binding s,
        (plan.bind b).map BoundIsland.trace = tree.epochs.map (·.reference b 0 0) ∧
        (shot.bind b).materialize.timing = plan.epochs.map (Timing.ofIsland b) ∧
        (shot.bind b).materialize.timing.map Timing.logical =
          (tree.epochs.map (·.reference b 0 0)).map logicalTrace ∧
        ∀ i : BoardId r, shot.boards[i].1.reference b =
          some (shot.boards[i].1.sym, (shot.bind b).materialize.boards[i.val].2.data) := by
  unfold compileTemplate Builder.prepare at ok
  cases built : program.run with
  | error => rw [built] at ok; contradiction
  | ok pair =>
    obtain ⟨x, tree⟩ := pair
    simp only [built, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    cases scheduled : Program.compile fabric.master fabric.masterKind tree.epochs with
    | error => rw [scheduled] at ok; contradiction
    | ok plan =>
      simp only [scheduled] at ok
      cases linked : compile plan a (some fabric) with
      | error => rw [linked] at ok; contradiction
      | ok initial =>
        rw [linked] at ok
        cases ok
        obtain ⟨binding,timing⟩ := compile_timing linked
        refine ⟨tree, plan, rfl, scheduled, linked, binding, timing, fun b => ?_⟩
        have trace := Program.compile_trace _ scheduled b
        have clocks := shot.bind_timing plan timing b
        exact ⟨trace, clocks, by rw [clocks, ← trace]; exact logical_epochs plan b, (shot.bind b).matches_link⟩

end Pipeline.RTMQ.Host
