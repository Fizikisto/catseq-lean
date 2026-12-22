import Pipeline.RTMQ.Observation.PointBarrier
import Pipeline.RTMQ.Domain

namespace Pipeline.RTMQ.Point
open CatSeq CatSeq.CompileM RTMQ.Spec RTMQ.IR RTMQ.Lowering
open Host.Coherent RTProgramCompiler IslandScheduler
variable {caps : RwgCaps} {s u : SeqState (rack caps)}

structure Positioned (s : SeqState (rack caps)) (m : RigidIsland (rack caps) pointDomain) : Prop where
  sites : ∀ i, ∃ needs, resolveSites i s (startShift s) = .ok (m.sites i,needs)
  clock : (m.logicalDuration.b : Int) = s.cursor.b + startShift s
  envelope : ∃ a b c, CompileM.layout (rig := rack caps) 0 (m.sites 0) m.logicalDuration = .ok a ∧
    CompileM.layout (rig := rack caps) 1 (m.sites 1) m.logicalDuration = .ok b ∧
    CompileM.layout (rig := rack caps) 2 (m.sites 2) m.logicalDuration = .ok c ∧
    m.lead = max (max a.1 b.1) c.1 ∧ m.tail = max (max a.2 b.2) c.2

private theorem finished (first : s.nodes = []) (none : s.grids = [])
    (positive : 0 < s.cursor.b)
    (ok : flushIsland s = .ok ((),u)) :
    ∃ m, programOf u = .island m ∧ Positioned s m := by
  have nn : ¬ s.cursor.b + ↑(startShift s) < 0 := by omega
  have nonzero : (s.cursor == {}) = false := by
    apply Bool.eq_false_iff.mpr
    intro eq
    have z := congrArg Anchor.b (beq_iff_eq.mp eq)
    change s.cursor.b = 0 at z
    omega
  unfold flushIsland at ok
  simp only [bind,StateT.bind,Except.bind,liftM,monadLift,MonadLift.monadLift,
      StateT.lift,get,getThe,MonadStateOf.get,StateT.get,pure,Except.pure,
      show List.finRange (rack caps).boards.size = [0,1,2] by rfl,nonzero,
      Bool.false_and,Bool.false_eq_true,none,List.mapM_nil,List.forIn_nil,
      List.forIn_cons,lowerAnchor,nn,↓reduceIte] at ok
  split at ok <;> try contradiction
  rename_i _ h
  unfold require at h
  split at h <;> try contradiction
  cases h
  cases hc : checkClosed s <;> rw [hc] at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i _ hx
  cases hx
  split at ok <;> try contradiction
  rename_i _ hz
  cases hz
  cases r0 : resolveSites (r := rack caps) 0 s (startShift s) <;> rw [r0] at ok <;> try contradiction
  rename_i a
  dsimp only at ok
  let d := Scheduling.CycleExpr.fixed (s.cursor.b + ↑(startShift s)).toNat
  cases ca : CompileM.layout (rig := rack caps) 0 a.1 d <;> erw [ca] at ok <;> try contradiction


  rename_i x
  simp only [bind,StateT.bind,Except.bind,StateT.lift,StateT.pure,Except.mapError,pure,Except.pure] at ok
  cases r1 : resolveSites (r := rack caps) 1 s (startShift s) <;> rw [r1] at ok <;> try contradiction
  rename_i b
  dsimp only at ok
  cases cb : CompileM.layout (rig := rack caps) 1 b.1 d <;> erw [cb] at ok <;> try contradiction
  rename_i y
  simp only [bind,StateT.bind,Except.bind,StateT.lift,StateT.pure,pure,Except.pure] at ok
  cases r2 : resolveSites (r := rack caps) 2 s (startShift s) <;> rw [r2] at ok <;> try contradiction
  rename_i c
  dsimp only at ok
  cases cc : CompileM.layout (rig := rack caps) 2 c.1 d <;> erw [cc] at ok <;> try contradiction
  rename_i z
  cases ok
  unfold programOf
  simp only [first,reserveOrigin,List.reverse_cons,List.reverse_nil,List.nil_append,List.foldl_nil]
  refine ⟨_,rfl,?_,?_,x,y,z,ca,cb,cc,?_,?_⟩
  · intro i
    have lt : i.val < 3 := i.isLt
    rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h|h|h
    · have hi : i = 0 := Fin.ext h
      subst i;exact ⟨a.2,r0⟩
    · have hi : i = 1 := Fin.ext h
      subst i;exact ⟨b.2,r1⟩
    · have hi : i = 2 := Fin.ext h
      subst i;exact ⟨c.2,r2⟩
  · change (↑d.b : Int) = _
    exact Int.toNat_of_nonneg (by omega)
  · change max (max (max 0 x.1) y.1) z.1 = _
    simp
  · change max (max (max 0 x.2) y.2) z.2 = _
    simp


open CatSeq.Source CatSeq.Template

abbrev Body (k : RwgCaps) := Block (rack k) (arguments []) (UserOp (rack k))

variable {body tree : Body caps} {env : RigEnv (rack caps)} {k out cache} {x y : α}

/-- Invert successful placement before applying any device-specific interpretation.
The sites, duration and bounds below belong to the actual program of the exit state. -/
theorem position {P : SeqState (rack caps) → Prop}
    (single : tree.epochs = .last body)
    (positive : 0 < (body.reference Schema.empty.lowerBinding 0 0).cursor.cycles)
    (gather : ∀ z, ProgramM.Issues Schema.empty.lowerBinding {env,master := some 0} z
      (body.reference Schema.empty.lowerBinding 0 0).events [] →
      z.nodes = [] ∧ z.grids = [] ∧ ∀ t, P {z with cursor := t,cursorLabel := z.label})
    (ok : (ProgramM.lowerRegion x tree).elaborateForLink env (some 0) = .ok (y,k,⟨out,cache⟩)) :
    ∃ m s, k = .island m ∧ P s ∧
      s.cursor.b = (body.reference Schema.empty.lowerBinding 0 0).cursor.cycles ∧ Positioned s m := by
  unfold elaborateForLink at ok
  simp only [bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i pair h
  obtain ⟨_,z⟩ := pair
  split at ok <;> try contradiction
  rename_i pair flush
  obtain ⟨_,u⟩ := pair
  cases ok
  obtain ⟨_,_,issued⟩ := ProgramM.lowerRegion_source h
  rw [single] at issued
  cases issued with
  | last step =>
    obtain ⟨b,q,_,actions,_,waited⟩ := step
    have be : b = Schema.empty.lowerBinding := by
      cases b
      congr 1
      apply Vector.ext
      intro i hi
      exact Fin.elim0 ⟨i,hi⟩
    subst b
    obtain ⟨first,none,facts⟩ := gather q actions
    have t0 : q.cursor.b = 0 := by rw [actions.cursor]
    unfold Core.wait require at waited
    split at waited <;> try contradiction
    cases waited
    let endState := {q with
      cursor := ⟨q.cursor.b + (body.reference Schema.empty.lowerBinding 0 0).cursor.cycles⟩,
      cursorLabel := q.label}
    obtain ⟨m,eq,placed⟩ := finished (s := endState) first none
      (by change 0 < q.cursor.b+_;omega) flush
    exact ⟨m,endState,eq,facts _,by simp [endState,t0],placed⟩

end Pipeline.RTMQ.Point
