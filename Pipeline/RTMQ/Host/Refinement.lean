import Pipeline.RTMQ.Host
import Pipeline.RTMQ.Host.Exposure

/-! Single-Master, immediate TTL Host refinement. All source conditions are
on the unplaced syntax and pins. No witness of a machine run is assumed. -/
namespace Pipeline.RTMQ.Host
open CatSeq CatSeq.Template CatSeq.Source CatSeq.Observation CatSeq.Source.Mono
open RTMQ.IR RTMQ.Spec RTMQ.Lowering RTMQ.Lowering.Master

variable {s : Schema}

def raw (x : View) : List ImageReplay.Event :=
  x.trace.map fun e => ⟨e.cycle,.ttl e.value⟩

def observed (x : View) := (raw x).reverse

def finalLevel (initial : Word) (es : List ImageReplay.Event) :=
  es.foldl (fun v e => match e.output with | .ttl x => x | _ => v) initial

theorem draw_level (o : Nat) (f : Int) (x : View) (es : List Mono.Edit) (w : Word)
    (initial : x.ttl = finalLevel w (observed x)) :
    (draw o f x es).ttl = finalLevel w (observed (draw o f x es)) := by
  induction es generalizing x with
  | nil => exact initial
  | cons e es ih =>
    rw [draw]
    apply ih
    simp [finalLevel,observed,raw,View.edit]

inductive InTime : Int → List Mono.Edit → Prop
  | done : InTime arm []
  | step (ok : arm ≤ e.offset) (tail : InTime (e.offset+1) es) : InTime arm (e::es)

theorem on_time {b : Binding s} {finish drain arm steps es}
    (h : Inline b finish drain arm steps es) : InTime arm es := by
  induction h with
  | done => exact .done
  | step _ _ le _ ih => exact .step le ih

theorem render {finish arm es cs}
    (groups : Bursts cs es) (h : InTime arm es)
    (o : Nat) (x : View) (seen : Word) (start : (x.clock : Int) = o + arm)
    (ok : Fresh seen (raw x) x.clock) :
    let y := draw o finish x es
    y.clock = (o + finish).toNat ∧ ∃ mask,
      (cs.map (writeAt o)).foldlM Latch.apply ⟨x.ttl,seen,raw x⟩ =
        some ⟨y.ttl,mask,raw y⟩ := by
  induction groups generalizing x seen arm with
  | nil => exact ⟨rfl,seen,rfl⟩
  | @cons t g cs m v rest es edit _ _ _ ih =>
    cases h with
    | step ready tail =>
      change arm ≤ t at ready
      let tick := ((o : Int) + t).toNat
      let mid := ({x with clock := tick}.edit m v)
      have f : Fresh seen (raw x) tick := by
        unfold Fresh at *
        cases hr : raw x with
        | nil => rw [hr] at ok; exact ok
        | cons p ps =>
          rw [hr] at ok
          exact Nat.lt_of_lt_of_le ok (by unfold tick; omega)
      have next : (mid.clock : Int) = o + (t+1) := by
        change (↑(tick+1) : Int) = _
        unfold tick
        omega
      have past : Fresh m (raw mid) mid.clock := Nat.lt_succ_self tick
      obtain ⟨time,mask,events⟩ := ih tail mid m next past
      refine ⟨time,mask,?_⟩
      rw [List.map_append,List.foldlM_append,edit.latch o _ f]
      exact events

theorem only_board (i : BoardId rack) : i = 0 := by
  apply Fin.ext
  have h : i.val < 1 := i.isLt
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)

theorem solo (fab : BroadcastPlan rack) : Barrier.receivers fab = [] := by
  have eq : fab.master = 0 := only_board _
  unfold Barrier.receivers
  simp only [show List.finRange rack.boards.size = [0] from rfl,List.filterMap_cons,← eq,
    ↓reduceDIte, List.filterMap_nil]

theorem run_source [Source.Vocabulary rack {schema := s} E] {program : Build rack {schema := s} E α}
    {a : α} {tree block : Body s E} {reg : Region rack} {b : Binding s} {initial : Word}
    (run : program.run = .ok (a,tree)) (epoch : tree.epochs = .last block)
    (active : Observation.execute b {} 0 [] 0 0 block = some reg)
    (valid : (reg.exit (masterLevels 0 initial)).isSome) (start : Start) :
    masterExposure program b {} 0 start initial = projectMaster (r := rack) 0 start initial reg := by
  obtain ⟨_,exit⟩ := Option.isSome_iff_exists.mp valid
  unfold masterExposure
  rw [observe_run run,epoch,history,active]
  simp only [Option.bind_eq_bind,Option.bind_some,exit,Option.pure_def,Option.map_some]

/-- A more precise version for clients that also need the raw masks. The
grouping is over pin commands at signed source times. The time origin,
terminal clock, relocation and fetched state are all conclusions. -/
theorem realize {fab : BroadcastPlan rack} {program : Builder rack {schema := s} α}
    {a b : Binding s} {result : α} {old : Shot rack s} {entry : State}
    {tree block : Body s} {reg : Region rack} {es : List Mono.Edit}
    (run : program.run = .ok (result,tree)) (epoch : tree.epochs = .last block)
    (shape : Mono.Straight s block)
    (active : Observation.execute b {} 0 [] 0 0 block = some reg)
    (valid : (reg.exit (masterLevels 0 entry.ext.board.ttl)).isSome)
    (groups : Bursts (reg.ordered pinOffset) es) (order : Chronological es)
    (compiled : compileTemplate fab program a = .ok (result,old)) (launch : Launch entry) :
    let time := clock (.shot entry.wallClock) reg.cursor (demand es 0).reverse
    ∃ u y, Complete (old.bind b).materialize.boards[0].2.data entry u y ∧
      y = {draw time.origin 0 ((view entry).delay 2) es with clock := time.finish} ∧
      masterExposure program b {} 0 (.shot entry.wallClock) entry.ext.board.ttl =
        some ⟨time,observed (view u)⟩ ∧ u.holdAt = some (time.finish + 3) := by
  obtain ⟨tree',plan,run',placed,code,_⟩ := compileTemplate_sound compiled
  rw [run] at run'
  cases run'
  rw [epoch] at placed
  obtain ⟨island,one,ok⟩ := Program.last_compiled placed
  obtain ⟨ref,place,_⟩ := Block.compile_placed ok 0 b
  change island.trace.eval b = _ at ref
  obtain ⟨endTime,pins⟩ := shape.lines active
  rw [← ref] at endTime pins
  have desc := groups.describe_source order
  have rows := fun ws proj earlier => projected (ws := ws) pins desc
    (entry := {}) (exit := island.exit 0) proj earlier
  obtain ⟨flow,roll,lead,stop⟩ := timeline place rows
  have cursor : island.trace.cursor.eval b = reg.cursor := endTime
  rw [cursor] at stop
  let time := clock (.shot entry.wallClock) reg.cursor (demand es 0).reverse
  obtain ⟨origin,finish⟩ := exact_clock groups (shift_exact pins roll) lead stop
    flow.drain_bound (.shot entry.wallClock)
  let x := (view entry).delay 2
  let o := time.origin
  let f := (island.finish.eval b).cycles
  let y := draw o f x es
  have start : (o : Int) = x.clock + (island.origin.eval b).cycles := origin
  have comm : IslandCommits island fab.master b x y := by
    rw [show fab.master = 0 from only_board _]
    exact master_commits place rows x o start
  obtain ⟨u,done⟩ := compiled_stream (solo fab) one code launch comm
  have image (i : BoardId rack) :
      (old.bind b).materialize.boards[i.val].2.data = (old.bind b).materialize.boards[0].2.data := by
    obtain rfl := only_board i
    rfl
  rw [image fab.master] at done
  have empty : raw x = [] := by simp [raw,x,View.delay,view,launch.empty]
  have fresh : Fresh 0 (raw x) x.clock := by rw [empty]; rfl
  obtain ⟨ct,mask,events⟩ := render (finish := f) groups (on_time flow) o x 0 (by omega) fresh
  have timeEq : y.clock = time.finish := ct.trans finish.symm
  refine ⟨u,y,done,?_,?_,?_⟩
  · suffices ∀ (xs : List Mono.Edit) (z : View), (draw o f z xs).ttl = (draw o 0 z xs).ttl ∧
        (draw o f z xs).trace = (draw o 0 z xs).trace by
      have pair := this es x
      change y = ⟨time.finish,_,_⟩
      exact congr (congr (congrArg View.mk timeEq) pair.1) pair.2
    intro xs
    induction xs with
    | nil => exact fun _ => ⟨rfl,rfl⟩
    | cons _ _ ih => exact fun _ => ih _
  · rw [run_source run epoch active valid,scan_exact groups order,done.visible]
    rw [empty] at events
    change (latchTrace x.ttl ((reg.ordered pinOffset).map (writeAt o))).map _ = _
    unfold latchTrace
    rw [events]
    rfl
  · have wall := congrArg View.clock done.visible
    change u.wallClock = y.clock + 2 at wall
    rw [done.stopped.held,wall,timeEq]

/-- End-to-end execution for arbitrary straight-line Host Master TTL programs
in the supported slice, old and new bindings, and declared launch states. -/
theorem compileTemplate_master {fab : BroadcastPlan rack} {program : Builder rack {schema := s} α}
    {a : Binding s} {result : α} {old : Shot rack s} {entry : State} (b : Binding s)
    (supported : Supported program b entry.ext.board.ttl)
    (compiled : compileTemplate fab program a = .ok (result,old)) (launch : Launch entry) :
    ∃ exp u y, masterExposure program b {} 0 (.shot entry.wallClock) entry.ext.board.ttl = some exp ∧
      Complete (old.bind b).materialize.boards[0].2.data entry u y ∧
      y.clock = exp.timing.finish ∧ observed (view u) = exp.events ∧
      u.holdAt = some (exp.timing.finish + 3) := by
  obtain ⟨value,tree,block,reg,es,run,epoch,shape,active,valid,groups,order⟩ := supported
  obtain ⟨_,_,built,_⟩ := compileTemplate_sound compiled
  rw [run] at built
  cases built
  obtain ⟨u,y,h,rfl,same,hold⟩ :=
    realize run epoch shape active valid groups order compiled launch
  exact ⟨_,u,_,same,h,rfl,rfl,hold⟩

end Pipeline.RTMQ.Host
