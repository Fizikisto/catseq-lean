import Pipeline.RTMQ.Observation.PointPins

namespace Pipeline.RTMQ.Point
open CatSeq CatSeq.Source CatSeq.Template RTMQ.Spec RTMQ.IR RTMQ.Lowering
open IslandScheduler RTProgramCompiler CatSeq.CompileM CatSeq.Source.Mono CatSeq.Observation


variable {s : SeqState rack} {shift : Nat} {xs : List (Site .master)} {es : List Mono.Edit}
  {reg : Region rack}

theorem sorted (h : Rows (Matches shift) xs es) (order : Chronological es) :
    xs.Pairwise (fun a b => a.desired.b < b.desired.b) := by
  induction h with
  | nil => exact .nil
  | @cons a e xs es h rest ih =>
    obtain ⟨lt,o⟩ := List.pairwise_cons.mp order
    refine .cons ?_ (ih o)
    clear ih order o
    induction rest with
    | nil => simp
    | @cons p x ps ys step _ ih =>
      obtain ⟨early,tail⟩ := List.forall_mem_cons.mp lt
      refine List.forall_mem_cons.mpr ⟨?_,ih tail⟩
      simp only [h.1,step.1,Scheduling.CycleExpr.fixed]
      have := h.2.1
      omega

private theorem peak {xs : List Int} {a v : Int}
    (ok : ∀ z, v ≤ z ↔ a ≤ z ∧ ∀ x ∈ xs, x ≤ z) :
    (a :: xs.reverse).max? = some v := by
  obtain ⟨k,eq⟩ := Option.isSome_iff_exists.mp (show (a::xs.reverse).max?.isSome by simp)
  have bounds := List.max?_eq_some_iff.mp eq
  simp only [List.mem_cons,List.mem_reverse] at bounds
  have le := (ok k).mpr ⟨bounds.2 _ (.inl rfl),fun x hx => bounds.2 x (.inr hx)⟩
  obtain ⟨lo,all⟩ := (ok v).mp (Int.le_refl _)
  have other : k ≤ v := bounds.1.elim (fun h => h.symm ▸ lo) (all k)
  rw [Int.le_antisymm le other,eq]

private theorem start (h : RequestsFor (s.sites 0).reverse reg.commands) (none : s.grids = []) :
    (0 :: (reg.commands.map fun e => -e.time.cycles).reverse).max? = some (startShift s : Int) := by
  apply peak
  intro z
  simp only [startShift,none,List.foldl_nil,show List.finRange rack.boards.size = [0] from rfl,
    List.foldl_cons]
  have fold (ps : List PendingPin) (k : Nat) :
      (↑(ps.foldl (fun n p => max n (-p.due.b).toNat) k) : Int) ≤ z ↔
        (k:Int) ≤ z ∧ ∀ p ∈ ps, -p.due.b ≤ z := by
    induction ps generalizing k with
    | nil => simp
    | cons p ps ih =>
      rw [List.foldl_cons,ih,List.forall_mem_cons]
      rw [← and_assoc]
      apply and_congr_left
      intro _
      omega
  have eq {ps cs} (g : RequestsFor ps cs) :
      (∀ p ∈ ps, -p.due.b ≤ z) ↔ ∀ c ∈ cs, -c.time.cycles ≤ z := by
    induction g with
    | nil => simp
    | cons p _ ih =>
      obtain ⟨_,_,_,rfl,time,_⟩ := p
      simp only [List.forall_mem_cons,time,ih,cmd]
  have same := eq h
  simp only [List.mem_reverse] at same
  erw [fold,same]
  simp

private theorem reserve_one {a : Site .master} {e : Mono.Edit} {d : Scheduling.CycleExpr}
    (step : Matches shift a e) (small : e.small) (b : TimedOp.Span) :
    reserve (rig := rack) 0 d b a = .ok
      ⟨b.work+1,max b.lead ((b.work:Int) - a.desired.b).toNat,
        max b.tail (a.desired.b+1-d.b)⟩ := by
  obtain ⟨_,_,pay⟩ := step
  have ports := (MasterOp.ttl_ports e.mask e.value).1
  simp only [reserve,pay,TimedOp.Budget.board,lowerBoardOp,pure,Except.pure,bind,Except.bind]
  change Except.ok (ε := String) _ = _
  let x := projectSite rack.boards[0] a.desired.b a.channel
      (IslandOp.peripheral (k := .master) (MasterOp.ttlWrite e.mask e.value))
  have kind : x.kind = .commit := rfl
  have tick : x.issue = a.desired.b := Int.sub_zero _
  let cost := TimedOp.Budget.peripheral x.kind (MasterOp.lower (.ttlWrite e.mask e.value) 19)
  have unit : cost = ⟨0,1,1⟩ := by
    simp only [cost,kind,TimedOp.Budget.peripheral,ports,small.2.2.2]
    rfl
  change Except.ok (ε := String) (TimedOp.Span.mk
    (cost.reserve b.work).2 (max b.lead (Int.ofNat (cost.reserve b.work).1 - x.issue).toNat)
    (max b.tail ((a.desired.b + (cost.release:Int)).toNat - d.b))) = _
  rw [unit,tick]
  simp [TimedOp.Budget.reserve]

private theorem limits {d : Scheduling.CycleExpr} {b f : TimedOp.Span}
    (matches' : Rows (Matches shift) xs es) (direct : ∀ e ∈ es, e.small)
    (ok : xs.foldlM (reserve (rig := rack) 0 d) b = .ok f) :
    (∀ z : Int, (shift : Int) + f.lead ≤ z ↔
      (shift:Int) + b.lead ≤ z ∧ ∀ x ∈ starts es b.work, x ≤ z) ∧
    (∀ z : Int, (d.b : Int) - shift + f.tail ≤ z ↔
      (d.b:Int) - shift + b.tail ≤ z ∧ ∀ x ∈ ends es, x ≤ z) := by
  induction matches' generalizing b with
  | nil =>
    cases ok
    simp [starts,ends]
  | @cons a e xs es step _ ih =>
    obtain ⟨small,other⟩ := List.forall_mem_cons.mp direct
    rw [List.foldlM_cons,reserve_one step small] at ok
    obtain ⟨lead,tail⟩ := ih other ok
    dsimp only at lead tail
    have due : (a.desired.b : Int) = e.offset + shift := by
      rw [step.1];exact Int.toNat_of_nonneg step.2.1
    constructor
    · intro z
      rw [lead,starts,List.forall_mem_cons,← and_assoc]
      apply and_congr_left
      intro _
      omega
    · intro z
      rw [tail,show ends (e::es) = (e.offset+1)::ends es from rfl,
        List.forall_mem_cons,← and_assoc]
      apply and_congr_left
      intro _
      omega

structure Placed (reg : Region rack) (es : List Mono.Edit)
    (m : RigidIsland rack pointDomain) (shift : Nat) : Prop where
  sites : Rows (Matches shift) (m.sites 0) es
  pre : (0 :: (reg.commands.map fun e => -e.time.cycles).reverse).max? = some (shift:Int)
  lead : ((shift:Int) :: (starts es 0).reverse).max? = some ((shift:Int)+m.lead)
  stop : (reg.cursor.cycles :: (ends es).reverse).max? =
    some ((m.duration.b:Int) - (shift + m.lead : Nat))

private theorem sized {m : RigidIsland rack pointDomain} {l t}
    (same : m.sites 0 = xs) (matched : Rows (Matches shift) xs es)
    (desc : Describes reg.commands es)
    (pre : (0 :: (reg.commands.map fun e => -e.time.cycles).reverse).max? = some (shift:Int))
    (dur : (m.logicalDuration.b : Int) = reg.cursor.cycles + shift)
    (lead : m.lead = l) (tail : m.tail = t)
    (ok : CompileM.layout (rig := rack) 0 xs m.logicalDuration = .ok (l,t)) :
    Placed reg es m shift := by
  unfold CompileM.layout at ok
  erw [Scheduling.Placement.byDeadline_strict _ (sorted matched desc.order)] at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i b run
  cases ok
  obtain ⟨left,right⟩ := limits matched (fun e he => (desc.valid e he).2) run
  refine ⟨same.symm ▸ matched,pre,peak ?_,peak ?_⟩
  · simpa [lead] using left
  · intro z
    have total : m.duration.b = m.logicalDuration.b + (m.lead+m.tail) := rfl
    rw [total,lead,tail]
    specialize right z
    simp only [Int.natCast_zero,Int.add_zero] at right
    rw [show (↑(m.logicalDuration.b + (b.lead+b.tail)) : Int) - ↑(shift + b.lead) =
       (m.logicalDuration.b:Int) - shift + b.tail by omega, right]
    simp [dur]


private theorem flush {z : SeqState rack}
    (req : RequestsFor (s.sites 0).reverse reg.commands)
    (time : s.cursor.b = reg.cursor.cycles) (valid : 0 ≤ reg.cursor.cycles)
    (none : s.grids = []) (first : s.nodes = [])
    (desc : Describes reg.commands es)
    (ok : flushIsland s = .ok ((),z)) :
    ∃ m shift, programOf z = .island m ∧ Placed reg es m shift := by
  have pre := start req none
  unfold flushIsland at ok
  have notneg : ¬ s.cursor.b + ↑(startShift s) < 0 := by omega
  cases closed : checkClosed s with
  | error err =>
    simp only [bind,StateT.bind,Except.bind,liftM,monadLift,MonadLift.monadLift,
      StateT.lift,get,getThe,MonadStateOf.get,StateT.get,pure,Except.pure,closed] at ok
    split at ok <;> contradiction
  | ok a =>
    simp only [bind,StateT.bind,Except.bind,liftM,monadLift,MonadLift.monadLift,
      StateT.lift,get,getThe,MonadStateOf.get,StateT.get,pure,Except.pure,closed,
      show List.finRange rack.boards.size = [0] by rfl,none,List.mapM_nil,List.forIn_nil,
      List.forIn_cons, lowerAnchor,notneg,↓reduceIte] at ok
    split at ok <;> try contradiction
    rename_i pair h
    unfold require at h
    split at h <;> try contradiction
    cases h
    split at ok <;> try contradiction
    rename_i _ advanced
    cases advanced
    split at ok
    · rename_i empty
      have sites : s.sites 0 = [] := by simpa using (Bool.and_eq_true_iff.mp empty).2
      have zc : s.cursor.b = 0 := by
        have hc := (Bool.and_eq_true_iff.mp empty).1
        exact congrArg Anchor.b (beq_iff_eq.mp hc)
      rw [sites] at req
      have cmds : reg.commands = [] := by generalize reg.commands = cs at req ⊢;cases req;rfl
      have edits : es = [] := unique desc.order .nil (fun e he => (desc.valid e he).1)
        (by simp) (fun i t v => by rw [desc.pins,cmds];simp [Hit,Hits])
      subst es
      cases ok
      unfold programOf
      simp only [first,List.reverse_nil]
      refine ⟨_,0,rfl,.nil,?_,rfl,?_⟩
      · rw [cmds];rfl
      · rw [← time,zc];rfl
    · cases result : resolveSites (r := rack) 0 s (startShift s) with
      | error e => rw [result] at ok;contradiction
      | ok rows =>
        rw [result] at ok
        let d := Scheduling.CycleExpr.fixed (s.cursor.b + ↑(startShift s)).toNat
        have matchRows := placed req desc result
        cases cost : CompileM.layout (rig := rack) 0 rows.1 d with
        | error e =>
          simp only [StateT.bind,StateT.lift,bind,pure,Except.bind,Except.pure] at ok
          erw [cost] at ok
          contradiction
        | ok pair =>
          simp only [StateT.bind,StateT.lift,bind,pure,Except.bind,Except.pure] at ok
          erw [cost] at ok
          cases ok
          unfold programOf
          simp only [first,reserveOrigin,List.reverse_cons,List.reverse_nil,List.nil_append,List.foldl_nil]
          refine ⟨_,_,rfl,sized rfl matchRows desc pre ?_ ?_ ?_ cost⟩
          · change (↑d.b : Int) = _
            unfold d
            simp [Scheduling.CycleExpr.fixed,time,Int.toNat_of_nonneg (show 0 ≤ reg.cursor.cycles + ↑(startShift s) by omega)]
          · exact Nat.zero_max _
          · exact Nat.zero_max _

/-- The actual Indexed elaborator fixes the site order, pre-roll and
trailing drain for every admitted finite immediate Master edit stream. -/
theorem island {p epoch : Fixed} {k out cache} {env : RigEnv rack}
    (one : p.epochs = .last epoch)
    (shape : Mono.Straight Schema.empty epoch)
    (active : Observation.execute Schema.empty.lowerBinding {} 0 [] 0 0 epoch = some reg)
    (desc : Describes reg.commands es)
    (ok : (ProgramM.lowerRegion x p).elaborateForLink env (some 0) = .ok (y,k,⟨out,cache⟩)) :
    ∃ m shift, k = .island m ∧ Placed reg es m shift := by
  unfold elaborateForLink at ok
  simp only [bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i pair hp
  obtain ⟨_,s⟩ := pair
  obtain ⟨req,atCursor,valid,none,first⟩ := lower_pins one shape active hp
  split at ok <;> try contradiction
  rename_i pair hf
  obtain ⟨_,z⟩ := pair
  cases ok
  exact flush req atCursor valid none first desc hf

end Pipeline.RTMQ.Point
