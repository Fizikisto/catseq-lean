import RTMQ.Conversion.ScheduleToMachine.IslandScheduler
namespace RTMQ.Lowering.IslandScheduler
open RTMQ.Spec RTMQ.IR
namespace Point
abbrev dom : ParamDomain := ⟨0,0⟩
abbrev Part := Piece .loopFixed3Word 0
variable {r : Rig} {k : BoardKind} {m : RigidIsland r dom} {i : BoardId r}

private theorem okBind {α β : Type} {x : Except ScheduleError α}
    {f : α → Except ScheduleError β} {y : β} (h : x >>= f = .ok y) :
    ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x with
  | error e => contradiction
  | ok z => exact ⟨z,rfl,h⟩

theorem gap_ok {x y : CycleExpr} {p : Part}
    (h : gap .loopFixed3Word 0 x y = some p) :
    x.b ≤ y.b ∧ y.b-x.b ≤ 2^32 ∧ p.emit 0 = Gap.emit .fixed (y.b-x.b) := by
  simp only [gap,show WaitMode.loopFixed3Word ≠ .probeCompact by decide,↓reduceDIte,
    beq_self_eq_true,Bool.true_or,Bool.true_and] at h
  split at h
  · rename_i linear
    obtain ⟨_,le,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    simp [guard] at le
    simp only [Bool.not_eq_true'] at linear
    refine ⟨le,?_,by simp [Piece.emit,Gap.emit,linear]⟩
    simp [Gap.useTimer,timMinLoad] at linear
    have := of_decide_eq_false linear
    omega
  · rename_i timer
    split at h <;> try contradiction
    simp at timer
    rename_i bound
    cases h
    have lo := before_sound (Bool.and_eq_true_iff.mp bound).1 (Nat.le_refl 0)
    have hi := before_sound (Bool.and_eq_true_iff.mp bound).2 (Nat.le_refl 0)
    simp [later,Scheduling.CycleExpr.eval,Gap.Load.minDelay,Gap.Load.maxDelay,Gap.Load.offset,timMinLoad] at lo hi
    exact ⟨by omega,by omega,by simp [Piece.emit,Gap.emit,timer,Scheduling.CycleExpr.eval]⟩

abbrev Cell := Nat × CalendarEntry Work
abbrev Cursor := CycleExpr × List Part × List (List Part × (CallSite ⊕ Nat))

inductive Plain : Work → List Instr → Prop
  | words (xs) : Plain (.words xs) xs
  | tone (rows) : Plain (.tone rows) (rows.flatMap ToneRow.words)

inductive Rows : List Cell → List (Nat × List Instr) → Prop
  | nil : Rows [] []
  | cons {row : Cell} {ws rows xs} (ok : Plain row.2.payload ws) (tail : Rows rows xs) :
      Rows (row::rows) ((row.2.start.b,ws)::xs)

def Distance (w : Part) (arm t : Nat) :=
  ∃ x y, gap .loopFixed3Word 0 x y = some w ∧ x.b = arm ∧ y.b = t

theorem Distance.sound {w arm t} (h : Distance w arm t) :
    arm ≤ t ∧ t-arm ≤ 2^32 ∧ w.emit 0 = Gap.emit .fixed (t-arm) := by
  obtain ⟨_,_,eq,rfl,rfl⟩ := h
  exact gap_ok eq

inductive Gaps (finish : Nat) : Nat → List (Nat × List Instr) → List Part → Prop
  | done {arm : Nat} {w : Part} (delay : Distance w arm finish) : Gaps finish arm [] [w]
  | next {arm t : Nat} {ws : List Instr} {xs} {w : Part} {ps}
      (delay : Distance w arm t)
      (tail : Gaps finish (t+ws.length) xs ps) :
      Gaps finish arm ((t,ws)::xs) (w::.words ws::ps)

private theorem scanned
    {visit : Cell → Cursor → Except ScheduleError (ForInStep Cursor)}
    {rows : List Cell} {xs} (direct : Rows rows xs)
    {init out : Cursor} (loop : forIn rows init visit = .ok out)
    {w : Part} {stop : CycleExpr} (last : gap .loopFixed3Word 0 out.1 stop = some w)
    (step : ∀ (row : Cell) ws acc done, Plain row.2.payload ws → visit row acc = .ok done →
      ∃ p : Part, done = .yield (later row.2.start ws.length,.words ws::p::acc.2.1,acc.2.2) ∧
        Distance p acc.1.b row.2.start.b) :
    out.2.2 = init.2.2 ∧ ∃ ps, out.2.1.reverse ++ [w] = init.2.1.reverse ++ ps ∧
      Gaps stop.b init.1.b xs ps := by
  induction direct generalizing init with
  | nil =>
    cases loop
    exact ⟨rfl,_,rfl,.done ⟨_,_,last,rfl,rfl⟩⟩
  | @cons row ws rows items pay _ ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨a,act,tail⟩ := okBind loop
    obtain ⟨p,rfl,wait⟩ := step row ws init a pay act
    obtain ⟨same,ps,endEq,rest⟩ := ih tail
    refine ⟨same,_,?_,.next wait rest⟩
    simp [endEq]

theorem prefix_ok {a : Type} {library : Nat → Option (a × CallLookup)} {lib plan bounds}
    (ok : schedulePrefix .loopFixed3Word m i library #[] = .ok (lib,plan,bounds)) :
    ∃ sites lookup cal, orderedDetailed m i = .ok sites ∧
      packBoard lookup 0 i.val sites = .ok (cal,bounds) ∧
      ∀ xs, Rows cal.toList xs → ∀ stop w,
        gap .loopFixed3Word 0 plan.occupied stop = some w →
        plan.transfers = [] ∧ Gaps stop.b 0 xs (plan.pending ++ [w]) := by
  unfold schedulePrefix at ok
  obtain ⟨sites,hs,ok⟩ := okBind ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨⟨cal,b⟩,placed,ok⟩ := okBind ok
  obtain ⟨out,loop,ok⟩ := okBind ok
  cases ok
  refine ⟨sites,_,cal,hs,placed,?_⟩
  intro xs rows stop w last
  suffices out.2.2 = [] ∧ ∃ ps, out.2.1.reverse ++ [w] = [].reverse ++ ps ∧ Gaps stop.b 0 xs ps by
    obtain ⟨same,ps,eq,body⟩ := this
    exact ⟨same,eq.symm ▸ body⟩
  apply scanned rows loop last
  intro row ws acc done pay act
  split at act <;> try contradiction
  rename_i wait gap
  refine ⟨wait,?_,_,_,gap,rfl,rfl⟩
  obtain ⟨k,⟨start,len,payload,ctx,save⟩⟩ := row
  change Plain payload ws at pay
  cases pay <;> cases act <;> rfl

theorem scheduled {stk} {library : Nat → Option (RTLibrary r.boards[i].kind stk)} {plan}
    (ok : scheduleWith .loopFixed3Word m i library = .ok plan) :
    ∃ sites lookup cal, orderedDetailed m i = .ok sites ∧
      packBoard lookup 0 i.val sites = .ok (cal,plan.boundary) ∧
      ∀ xs, Rows cal.toList xs → ∃ ps, plan.segments = [⟨ps,none⟩] ∧
        Gaps m.duration.b 0 xs ps := by
  unfold scheduleWith at ok
  obtain ⟨⟨lib,segs,b⟩,h,ok⟩ := okBind ok
  cases ok
  unfold scheduleAgainst at h
  obtain ⟨⟨l,plan,b'⟩,hp,h⟩ := okBind h
  dsimp only at h
  split at h <;> try contradiction
  rename_i w last
  obtain ⟨_,hs,h⟩ := okBind h
  cases h
  obtain ⟨sites,lookup,cal,ord,placed,go⟩ := prefix_ok hp
  refine ⟨sites,lookup,cal,ord,placed,?_⟩
  intro xs rows
  obtain ⟨none,times⟩ := go xs rows _ w last
  rw [Prefix.finish,none] at hs
  have eq : (anchor dom m.duration).b = m.duration.b := by
    simp [anchor,dom,Scheduling.CycleExpr.eval]
  rw [eq] at times
  exact ⟨_,(Except.ok.inj hs).symm,times⟩

theorem immediate {lookup board sites xs cal boundary}
    (ttl : MasterSites sites xs)
    (sorted : xs.Pairwise fun a b => a.1.b < b.1.b)
    (ok : packBoard lookup 0 board sites = .ok (cal,boundary)) :
    Rows cal.toList (xs.map fun x => (x.1.b,[x.2])) := by
  have h := packBoard_ordered ttl sorted ok
  generalize cal.toList = rows at h ⊢
  clear ttl sorted ok
  induction rows generalizing xs with
  | nil => cases xs <;> first | exact .nil | contradiction
  | cons row rows ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at h
      rw [List.map_cons,← h.1.2.1]
      exact .cons (by rw [h.1.2.2.2.2];exact .words _) (ih h.2)

/-- The linked prefix delivered to a local, call-free point. -/
inductive Layout (m : RigidIsland r dom) (i : BoardId r) (image : Array Word) (ending : List Instr := []) : Prop where
  | placed (sites cal) (order : orderedDetailed m i = .ok sites)
    (pack : Packed i.val sites cal)
    (words : ∀ xs, Point.Rows cal.toList xs → ∃ (ps : List Part) (tail : List Word), Point.Gaps m.duration.b 0 xs ps ∧
      (ps.flatMap (·.emit 0)).all Instr.pcIndependent ∧
      image.toList = (([Instr.glo condReg 0,.clo rsmAddr 4 .next] ++
        ps.flatMap (·.emit 0) ++ (ending ++ [Instr.clo rsmAddr 0 .next,.nop .hold])).map encode) ++ tail) : Layout m i image ending

end Point
end RTMQ.Lowering.IslandScheduler
