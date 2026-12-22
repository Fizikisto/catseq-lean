import Conversion.CatSeqToRTMQ.Indexed.Parallel
import Conversion.CatSeqToRTMQ.Indexed.Dispatch

namespace CatSeq
open RTMQ.IR Source Template

namespace ProgramM
variable {r : Rig}

private abbrev Rows (r : Rig) :=
  List (Event r (arguments []) (UserOp r) × Time (arguments []).schema)

private abbrev PointBlock (r : Rig) := Block r (arguments []) (UserOp r)

open CompileM

/-- Indexed actions in source order. Forked arms retain their actual,
    separate entry states and must satisfy the physical join checks. -/
inductive Issues (b : Binding Schema.empty) :
    SeqState r → SeqState r → Upcoming r → Upcoming r → Prop where
  | empty : Issues b s s [] rest
  | one (ok : Core.offset t (dispatch b t rest e) s = .ok ((),u)) : Issues b s u [(e,t)] rest
  | seq (left : Issues b s m xs (ys ++ rest)) (right : Issues b m u ys rest) : Issues b s u (xs ++ ys) rest
  | stage (label : String) (inner : Issues b {s with label, stageOrigin := s.cursor} t xs rest) :
      Issues b s {t with label := s.label, stageOrigin := if s.epoch == t.epoch then s.stageOrigin else {}} xs rest
  | forked (left : Issues b (Parallel.fork s) l xs rest) (right : Issues b (Parallel.rightEntry s l) h ys rest)
      (joined : Parallel.join s l h = .ok u) : Issues b s u (xs ++ ys) rest

private def timed (b : Binding Schema.empty) (rows : Rows r) :=
  rows.map fun (e,t) => (e,t.eval b)

/-- Execute the exact schedule tree. No source syntax, row splitting or
reconstruction of parallel boundaries is available to this fold. -/
private def consume (b : Binding Schema.empty) {rows : Rows r}
    (order : Block.Occurrences rows) (rest : Upcoming r) : CompileM r Unit :=
  match order with
  | .empty => pure ()
  | .one (e,t) => Core.offset (t.eval b) (dispatch b (t.eval b) rest e)
  | .stage n x => CompileM.withLabel n (consume b x rest)
  | .located span x => fun s => (consume b x rest s).mapError span.context
  | .seq (ys := ys) x y => consume b x (timed b ys ++ rest) *> consume b y rest
  | .choice .. => throw "use rtdef for device conditionals"
  | .fork x y => fun s => do
    let (_,l) ← consume b x rest (Parallel.fork s)
    let (_,h) ← consume b y rest (Parallel.rightEntry s l)
    return ((), ← Parallel.join s l h)

private theorem ok_bind {a : Except String α} {f : α → Except String β} {y}
    (ok : (a >>= f) = .ok y) : ∃ z, a = .ok z ∧ f z = .ok y := by
  cases a with
  | error => contradiction
  | ok z => exact ⟨z,rfl,ok⟩

/-- Invert a fork at its actual position in a successful run. The two
children start at the same cursor, with separate clobbers and a checked
join. The cursor here is the indexed frontier, not the epoch duration. -/
theorem consume_fork {xs ys : Rows r} {x : Block.Occurrences xs} {y : Block.Occurrences ys}
    {s u : SeqState r} (ok : consume b (.fork x y) rest s = .ok ((),u)) :
    ∃ l h, consume b x rest (Parallel.fork s) = .ok ((),l) ∧
      consume b y rest (Parallel.rightEntry s l) = .ok ((),h) ∧
      Parallel.join s l h = .ok u ∧
      Block.Compatible (Parallel.clobbers l) (Parallel.clobbers h) ∧
      u.cursor.b = max l.cursor.b h.cursor.b := by
  rw [consume] at ok
  obtain ⟨⟨_,l⟩,left,next⟩ := ok_bind ok
  obtain ⟨⟨_,h⟩,right,next⟩ := ok_bind next
  obtain ⟨_,joined,next⟩ := ok_bind next
  cases next
  exact ⟨l,h,left,right,joined,Parallel.join_compatible joined⟩

/-- Induction on actual scoped execution. Even if two arms produce the
same rows as a sequence, only the fork case can discharge a fork. -/
theorem consume_induction {rows : Rows r} {order : Block.Occurrences rows}
    {s u : SeqState r} (ok : consume b order rest s = .ok ((),u))
    (P : ∀ {xs : Rows r}, Block.Occurrences xs → SeqState r → SeqState r → Upcoming r → Prop)
    (empty : ∀ s rest, P .empty s s rest)
    (one : ∀ {e t s u rest}, Core.offset (t.eval b) (dispatch b (t.eval b) rest e) s = .ok ((),u) →
      P (.one (e,t)) s u rest)
    (located : ∀ {xs} (span : Span) {x : Block.Occurrences xs} {s u rest},
      P x s u rest → P (.located span x) s u rest)
    (stage : ∀ {xs} (n : String) {x : Block.Occurrences xs} {s t : SeqState r} {rest},
      P x {s with label := s.label ++ s!"[{n} @ cursor={s.cursor.b}] ", stageOrigin := s.cursor} t rest →
      P (.stage n x) s {t with label := s.label, stageOrigin := if s.epoch == t.epoch then s.stageOrigin else {}} rest)
    (seq : ∀ {xs ys} {x : Block.Occurrences xs} {y : Block.Occurrences ys} {s m u rest},
      P x s m (timed b ys ++ rest) → P y m u rest → P (.seq x y) s u rest)
    (fork : ∀ {xs ys} {x : Block.Occurrences xs} {y : Block.Occurrences ys} {s l h u rest},
      P x (Parallel.fork s) l rest → P y (Parallel.rightEntry s l) h rest →
      Parallel.join s l h = .ok u → P (.fork x y) s u rest) :
    P order s u rest := by
  induction order generalizing s u rest with
  | empty => cases ok; exact empty _ _
  | choice => contradiction
  | one row =>
    obtain ⟨e,t⟩ := row
    exact one ok
  | located span x ih =>
    rw [consume] at ok
    cases he : consume b x rest s with
    | error => simp [he,Except.mapError] at ok
    | ok pair =>
      simp [he,Except.mapError] at ok
      cases ok
      exact located span (ih he)
  | stage n x ih =>
    rw [consume] at ok
    unfold withLabel at ok
    obtain ⟨⟨_,t⟩,he,hu⟩ := ok_bind ok
    cases hu
    simp only [Except.mapError] at he
    split at he
    · contradiction
    · rename_i _ hx
      cases he
      exact stage n (ih hx)
  | @seq _ ys x y ix iy =>
    rw [consume] at ok
    change (consume b x (timed b ys ++ rest) s >>= fun z => consume b y rest z.2) = _ at ok
    obtain ⟨⟨_,m⟩,ha,hb⟩ := ok_bind ok
    exact seq (ix ha) (iy hb)
  | fork x y ix iy =>
    obtain ⟨l,h,left,right,join,_⟩ := consume_fork ok
    exact fork (ix left) (iy right) join

private theorem consume_sound {rows : Rows r} {order : Block.Occurrences rows}
    {s u : SeqState r} (ok : consume b order rest s = .ok ((),u)) :
    Issues b s u (timed b rows) rest := by
  refine consume_induction ok (fun {xs} _ s u rest => Issues b s u (timed b xs) rest)
    (fun _ _ => .empty) (fun h => .one h) ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ h; exact h
  · intro _ _ _ _ _ _ h; exact .stage _ h
  · intro _ _ _ _ _ _ _ _ l h
    rw [timed,List.map_append]
    exact .seq l h
  · intro _ _ _ _ _ _ _ _ _ l h join
    rw [timed,List.map_append]
    exact .forked l h join

/-- Every successful epoch accounts for the original events and exit
cursor at every binding. The indexed run witnesses the actual issues. -/
def Accounted (p : Block r (arguments []) (UserOp r)) : Prop :=
  p.ForksCompatible ∧ ∃ segment : ControlIR.Timed p,
    ∀ b, segment.trace.eval b = p.reference b 0 0

def rigid {p : PointBlock r} (segment : ControlIR.Timed p) : CompileM r Unit := fun s => do
  let b ← Schema.empty.bind []
  let (_,u) ← consume b segment.clock.order [] s
  (CompileM.Core.wait (segment.trace.cursor.eval b) : CompileM r Unit) u

/-- A remote invocation keeps its exact place in the epoch. -/
def primaryRow (remote : Nat → Option String)
    (item : (PointEvent r × Time (arguments []).schema) × Nat) :=
  let (row,i) := item
  match row.1, remote i with
  | .external (.invoke ..) .., some name => (Event.stamp name,row.2)
  | _, _ => row

theorem primaryRow_time (remote : Nat → Option String)
    (row : PointEvent r × Time (arguments []).schema) (i : Nat) :
    (primaryRow remote (row,i)).2 = row.2 := by
  simp only [primaryRow]
  split <;> rfl

theorem primary_choice (remote : Nat → Option String) :
    Block.PreservesChoice (primaryRow (r := r) remote) :=
  ⟨fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

/-- Consume a resolved deployment epoch without rescheduling it. Remote
invocations have separate link reservations. Their local rows record the
callee name and retain their source position and row count. -/
def emitPrimary {p : PointBlock r} (segment : ControlIR.Timed p)
    (remote : Nat → Option String) : CompileM r Unit := do
  let b ← liftM (Schema.empty.bind [])
  let order := segment.clock.order.relabel (primaryRow remote) (primary_choice remote)
  consume b order.val []
  CompileM.Core.wait (segment.trace.cursor.eval b)

/-- Relabeling never moves a deadline, for any supplied lookup. -/
theorem primary_times {p : PointBlock r} (segment : ControlIR.Timed p)
    (remote : Nat → Option String) (b : Binding Schema.empty) :
    (timed b (segment.trace.events.zipIdx.map (primaryRow remote))).map Prod.snd =
      (p.reference b 0 0).events.map Prod.snd := by
  rw [← segment.observations b]
  let times := fun row : PointEvent r × Time (arguments []).schema => row.2.eval b
  have eq : (fun row => times (primaryRow (r := r) remote row)) =
      fun item => times item.1 := by
    funext ⟨row,i⟩
    simp only [times,primaryRow_time]
  simp only [timed, Trace.eval,List.map_map,Function.comp_def]
  change segment.trace.events.zipIdx.map (fun item => times (primaryRow remote item)) =
    segment.trace.events.map times
  rw [eq,← Function.comp_def,← List.map_map,List.zipIdx_map_fst]

/-- The issued tree has the original scope boundaries, the exact mapped
rows and all the deadlines and the exit cursor of the reference execution. -/
theorem emitPrimary_sound {p : PointBlock r} {segment : ControlIR.Timed p} {s u : SeqState r}
    (ok : emitPrimary segment remote s = .ok ((),u)) :
    let order := (segment.clock.order.relabel (primaryRow remote) (primary_choice remote)).val
    let rows := segment.trace.events.zipIdx.map (primaryRow remote)
    ∃ b t, Schema.empty.bind [] = .ok b ∧
      segment.clock.order.SameScopes order ∧ consume b order [] s = .ok ((),t) ∧
      Issues b s t (timed b rows) [] ∧
      (timed b rows).map Prod.snd = (p.reference b 0 0).events.map Prod.snd ∧
      (CompileM.Core.wait (p.reference b 0 0).cursor : CompileM r Unit) t = .ok ((),u) := by
  unfold emitPrimary at ok
  simp only [Bind.bind, StateT.bind] at ok
  obtain ⟨⟨b,v⟩,bound,ok⟩ := ok_bind ok
  obtain ⟨⟨_,t⟩,consumed,done⟩ := ok_bind ok
  change (Schema.empty.bind []).map (fun b => (b,s)) = .ok (b,v) at bound
  cases h : Schema.empty.bind [] with
  | error => rw [h] at bound; contradiction
  | ok x =>
    rw [h] at bound
    cases bound
    refine ⟨b,t,rfl,(segment.clock.order.relabel _ (primary_choice remote)).property,consumed,
      consume_sound consumed,primary_times segment remote b,?_⟩
    rw [← segment.observations b]
    exact done

/-- Each synchronization starts a separate logical timeline. -/
def AccountedEpochs : Epochs r (Block r (arguments []) (UserOp r)) → Prop
  | .last p => Accounted p
  | .sync p _ rest => Accounted p ∧ AccountedEpochs rest

def lowerEpochs (epochs : Epochs r (PointBlock r)) : CompileM r Unit :=
  fun s => ControlIR.runEpochs (fun t state => rigid t state)
    (fun x c => do return (← CompileM.waitForCut c x.2).2)
    id (fun _ _ tail => tail) epochs s

def lowerRegion (x : α) (p : PointBlock r) : CompileM r α := fun s => do
  let (_,exit) ← lowerEpochs p.epochs s
  return (x,exit)

theorem stream_eq {p : PointBlock r} (a : ControlIR.Stream p) :
    lowerEpochs a.chain = lowerRegion () p := by
  rw [a.source]
  funext s
  unfold lowerRegion
  cases lowerEpochs p.epochs s with
  | error => rfl
  | ok pair => cases pair; rfl

def lower (program : ProgramM r α) : CompileM r α := fun s => do
  let (x,p) ← program.planned
  lowerRegion x p s

theorem Issues.cursor {s t : SeqState r} (h : Issues b s t rows rest) : t.cursor = s.cursor := by
  induction h with
  | empty => rfl
  | one ok =>
    unfold Core.offset at ok
    obtain ⟨⟨_,_⟩,_,out⟩ := ok_bind ok
    cases out
    rfl
  | stage _ _ ih => exact ih
  | seq _ _ left right => exact right.trans left
  | forked _ _ joined hl hr =>
    obtain ⟨_,_,_,_,_,rfl⟩ := Parallel.join_ok joined
    simp only [Parallel.combine,hl,hr,Parallel.rightEntry,Parallel.fork,Parallel.frontier_equal]

def IndexedEpoch (p : Block r (arguments []) (UserOp r)) (s t : SeqState r) : Prop :=
  ∃ b u, Schema.empty.bind [] = .ok b ∧
    Issues b s u (p.reference b 0 0).events [] ∧
    (∃ segment : ControlIR.Timed p, consume b segment.clock.order [] s = .ok ((),u)) ∧
    (CompileM.Core.wait (p.reference b 0 0).cursor : CompileM r Unit) u = .ok ((),t)

private theorem consume_congr {xs ys : Rows r} {x : Block.Occurrences xs}
    {y : Block.Occurrences ys} (same : x.SameScopes y) (rows : xs = ys) :
    consume b x [] = consume b y [] := by
  subst ys
  rw [eq_of_heq (same.unique rfl)]

/-- No receiver substitutions means ordinary scoped execution, including
actual fork joins. This statement concerns one rigid epoch. -/
theorem emitPrimary_empty {p : PointBlock r} {segment : ControlIR.Timed p} {s u : SeqState r}
    (ok : emitPrimary segment (fun _ => none) s = .ok ((),u)) : IndexedEpoch p s u := by
  obtain ⟨b,t,bound,same,executed,_,_,done⟩ := emitPrimary_sound ok
  have unchanged : primaryRow (r := r) (fun _ => none) = Prod.fst := by
    funext ⟨⟨e,t⟩,i⟩
    simp only [primaryRow]
  have eq := consume_congr (b := b) same (by rw [unchanged,List.zipIdx_map_fst])
  rw [← eq] at executed
  refine ⟨b,t,bound,?_,⟨segment,executed⟩,done⟩
  rw [← segment.observations b]
  exact consume_sound executed

private theorem arm_events {p : PointBlock r} {c}
    (ok : p.analyze .rigid (.fixed 0) (.fixed 0) = .ok c) (b : Binding (arguments []).schema) :
    timed b c.events = (p.reference b 0 0).events := by
  have scheduled : p.schedule (.fixed 0) (.fixed 0) = .ok c.trace := by
    unfold Block.schedule
    rw [ok]
    rfl
  have eq := p.schedule_sound b scheduled
  simp only [Time.eval_fixed] at eq
  exact congrArg Trace.events eq

theorem IndexedEpoch.cursor {s t : SeqState r} (run : IndexedEpoch p s t) :
    ∃ b, Schema.empty.bind [] = .ok b ∧
      t.cursor = ⟨s.cursor.b + (p.reference b 0 0).cursor.cycles⟩ := by
  obtain ⟨b,u,h,rows,_,w⟩ := run
  by_cases valid : 0 ≤ (p.reference b 0 0).cursor.cycles
  · rw [show (CompileM.Core.wait _ : CompileM r Unit) u = _ from wait_run u _ valid] at w
    cases w
    exact ⟨b,h,by simp [rows.cursor]⟩
  · rw [show (CompileM.Core.wait _ : CompileM r Unit) u = _ from wait_negative u _ (Int.not_le.mp valid)] at w
    contradiction

inductive IndexedRun : Epochs r (Block r (arguments []) (UserOp r)) →
    SeqState r → SeqState r → Prop where
  | last (step : IndexedEpoch p s t) : IndexedRun (.last p) s t
  | sync (step : IndexedEpoch p s t) (event : CompileM.waitForCut cut t = .ok ((),u))
      (tail : IndexedRun rest u v) : IndexedRun (.sync p cut rest) s v

/-- A source fork at the epoch root produces the separate reference
streams, a successful resource join and one wait at the logical maximum. -/
theorem IndexedRun.fork {x y : PointBlock r} {s t : SeqState r}
    (run : IndexedRun (x.par y).epochs s t) :
    ∃ b l h joined, Schema.empty.bind [] = .ok b ∧
      Issues b (Parallel.fork s) l (x.reference b 0 0).events [] ∧
      Issues b (Parallel.rightEntry s l) h (y.reference b 0 0).events [] ∧
      Parallel.join s l h = .ok joined ∧
      Block.Compatible (Parallel.clobbers l) (Parallel.clobbers h) ∧
      (CompileM.Core.wait ⟨max (x.reference b 0 0).cursor.cycles (y.reference b 0 0).cursor.cycles⟩ :
        CompileM r Unit) joined = .ok ((),t) := by
  -- Epoch extraction appends a zero wait. Invert the actual production
  -- clock and execution, including that suffix.
  change IndexedRun (.last (.seq (.par x y) (.wait (.fixed 0)))) s t at run
  cases run with
  | last step =>
    obtain ⟨b,u,bound,_,⟨segment,exec⟩,waited⟩ := step
    have active := segment.analyzed
    rw [Block.analyze] at active
    obtain ⟨first,hf,next⟩ := Block.bind_ok active
    obtain ⟨last,hl,next⟩ := Block.bind_ok next
    have tail : last = {cursor := first.cursor + .fixed 0,events := [],order := .empty} :=
      (Except.ok.inj hl.symm)
    subst last
    have eq := (Except.ok.inj next.symm)
    rw [eq] at exec
    change (consume b first.order [] s >>= fun z => consume b .empty [] z.2) = _ at exec
    obtain ⟨⟨_,v⟩,firstRun,done⟩ := ok_bind exec
    cases done
    obtain ⟨a,c,_,ha,hc,_,_,tree⟩ := Block.analyze_fork hf
    rw [tree] at firstRun
    obtain ⟨l,h,left,right,join,compatible,_⟩ := consume_fork firstRun
    have zero (d : Duration) : d + ((Time.fixed 0 : Time Schema.empty).eval b) = d := by
      rw [Time.eval_fixed]
      cases d
      change Duration.mk (_ + 0) = _
      rw [Int.add_zero]
    simp only [Block.reference] at waited
    erw [zero] at waited
    exact ⟨b,l,h,v,bound,by rw [← arm_events ha b]; exact consume_sound left,
      by rw [← arm_events hc b]; exact consume_sound right,join,compatible,waited⟩

theorem rigid_sound {s t : SeqState r} {segment : ControlIR.Timed p}
    (ok : rigid segment s = .ok ((),t)) : Accounted p ∧ IndexedEpoch p s t := by
  unfold rigid at ok
  obtain ⟨b,hb,h⟩ := ok_bind ok
  obtain ⟨⟨_,u⟩,hc,hw⟩ := ok_bind h
  have eq := segment.observations b
  exact ⟨⟨Block.schedule_forks segment.scheduled,segment,segment.observations⟩,
    b,u,hb,by rw [← eq]; exact consume_sound hc,⟨segment,hc⟩,by rw [← eq]; exact hw⟩

private theorem epochs_sound {s t : SeqState r} {epochs : Epochs r (PointBlock r)}
    (ok : lowerEpochs epochs s = .ok ((),t)) :
    AccountedEpochs epochs ∧ IndexedRun epochs s t := by
  unfold lowerEpochs at ok
  induction epochs generalizing s t with
  | last =>
    rw [ControlIR.runEpochs] at ok
    obtain ⟨_,_,ok⟩ := ok_bind ok
    obtain ⟨⟨_,_⟩,h,done⟩ := ok_bind ok
    cases done
    exact ⟨(rigid_sound h).1,.last (rigid_sound h).2⟩
  | sync p cut tail ih =>
    rw [ControlIR.runEpochs] at ok
    obtain ⟨_,_,ok⟩ := ok_bind ok
    obtain ⟨⟨_,_⟩,first,more⟩ := ok_bind ok
    obtain ⟨_,step,more'⟩ := ok_bind more
    obtain ⟨⟨_,_⟩,event,eq⟩ := ok_bind step
    cases eq
    obtain ⟨⟨_,_⟩,last,done⟩ := ok_bind more'
    cases done
    exact ⟨⟨(rigid_sound first).1,(ih last).1⟩,.sync (rigid_sound first).2 event (ih last).2⟩

theorem lowerRegion_source {src : PointBlock r} {s exit : SeqState r} {x y : α}
    (ok : lowerRegion x src s = .ok (y,exit)) :
    x = y ∧ AccountedEpochs src.epochs ∧ IndexedRun src.epochs s exit := by
  unfold lowerRegion at ok
  cases h : lowerEpochs src.epochs s with
  | error => rw [h] at ok; contradiction
  | ok pair =>
    obtain ⟨proof,out⟩ := pair
    rw [h] at ok
    cases ok
    exact ⟨rfl,epochs_sound h⟩

theorem lower_source {program : ProgramM r α} {s exit : SeqState r}
    (ok : program.lower s = .ok (x,exit)) :
    ∃ src, program.planned = .ok (x,src) ∧ AccountedEpochs src.epochs ∧ IndexedRun src.epochs s exit := by
  unfold lower at ok
  cases h : program.planned with
  | error msg => rw [h] at ok; contradiction
  | ok pair =>
    obtain ⟨result,src⟩ := pair
    rw [h] at ok
    change lowerRegion result src s = _ at ok
    obtain ⟨rfl,run⟩ := lowerRegion_source ok
    exact ⟨src,rfl,run⟩


/-- Signed offsets on any Master preserve neighboring board streams.
Only the successful physical claim and ordinary TTL dispatch can add a site. -/
theorem issued_master {s u : SeqState r} {b : Binding Schema.empty}
    {board : BoardId r} {kind : r.boards[board].kind = .master}
    {i : Fin 32} {v : Bool} {t : Duration} (zero : s.cursor.b = 0)
    (ok : Core.offset t (dispatch b t rest (.edge (.master board kind i) v)) s = .ok ((),u)) :
    ∃ x, x.due.b = t.cycles ∧
      x.op = .peripheral ((TtlOut.master board kind i).pin.write v) ∧
      u.sites board = x :: s.sites board ∧ (∀ j, board ≠ j → u.sites j = s.sites j) ∧
      u.grids = s.grids ∧ u.nodes = s.nodes := by
  rw [ProgramM.dispatch_edge] at ok
  unfold Core.offset setTtl ordinary at ok
  simp only [Bool.false_eq_true,ite_false,bind,Except.bind,StateT.bind,liftM,monadLift,MonadLift.monadLift,StateT.lift,
    Op.projectOrdinary,pure,Except.pure,get,getThe, MonadStateOf.get,StateT.get,Op.access] at ok
  let gate := TtlOut.master board kind i
  cases hc : (EndpointHistory.mk s.rf.wiring s.latest).visit .fixed ⟨s.cursor.b + t.cycles⟩
      (Op.ttl (V := Ty.Value) gate v).access <;> simp only [Op.access] at hc <;>
    rw [hc] at ok
  · contradiction
  · simp only [set,MonadStateOf.set,StateT.set,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i z hz
    cases hz
    cases ok
    let x : Pending r.boards[board].kind :=
      ⟨⟨s.cursor.b + t.cycles + 0⟩,i.val,.peripheral (gate.pin.write v),s.label,none,
        fun _ => false,{},1,(0,0),0⟩
    refine ⟨x,by simp [x,zero],rfl,?_,?_,rfl,rfl⟩
    · change (if h : board = board then (h ▸ x) :: s.sites board else s.sites board) = _
      simp
    intro j ne
    change (if h : board = j then (h ▸ x) :: s.sites j else s.sites j) = _
    rw [dite_eq_right ne]

end ProgramM
end CatSeq
