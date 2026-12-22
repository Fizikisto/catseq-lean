import Pipeline.RTMQ.Observation.PointLayout
import Pipeline.RTMQ.Concrete
import Pipeline.RTMQ.Domain

namespace Pipeline.RTMQ.Point
open CatSeq CatSeq.Source CatSeq.Template RTMQ.Spec RTMQ.IR RTMQ.Lowering
open IslandScheduler RTProgramCompiler CatSeq.Source.Mono CatSeq.Observation Master

variable {m : RigidIsland rack pointDomain} {im : Array Word} {es : List Mono.Edit}
  {reg : Region rack} {shift : Nat}

def dated {k : BoardKind} (lead : Nat) (x : Site k) :=
  (Scheduling.CycleExpr.mk x.desired.a (x.desired.b + lead), x)

private def code (e : Mono.Edit) := (MasterOp.lower (.ttlWrite e.mask e.value) 19).issue

private def due (base : Nat) (e : Mono.Edit) :=
  (Scheduling.CycleExpr.fixed (e.offset+base).toNat,code e)

private theorem mapDates {α β ε : Type} {f : α → Except ε β} (g : α → β)
    (h : ∀ a, f a = .ok (g a)) (xs : List α) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons,h,ih];rfl

theorem dated_eq {r : Rig} {m : RigidIsland r pointDomain} {i : BoardId r} {xs}
    (lt : (m.sites i).Pairwise (fun x y => x.desired.b < y.desired.b))
    (delay : ∀ c, r.boards[i].issueDelay c = 0) (ok : orderedDetailed m i = .ok xs) :
    xs = (m.sites i).map (dated m.lead) := by
  have next : ((m.sites i).map (dated m.lead)).Pairwise (fun x y => x.1.b < y.1.b) :=
    List.pairwise_map.mpr (lt.imp (fun p => Nat.add_lt_add_right p _))
  unfold orderedDetailed at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  erw [mapDates (dated m.lead) (by
    intro a
    have eq : localIssue m i a = some (dated m.lead a).1 := by
      rw [IslandScheduler.localIssue,delay]
      change earlier (later (anchor pointDomain a.desired) m.lead) 0 = _
      simp [earlier,later,anchor,pointDomain,dated,Scheduling.CycleExpr.eval,guard]
    erw [eq];rfl)] at ok
  split at ok
  · contradiction
  exact (Except.ok.inj ok).symm.trans (Scheduling.Placement.byDeadline_strict _ next)


private theorem mapped {xs} (h : Rows (Matches shift) xs es)
    (small : ∀ e ∈ es, e.small) (lead : Nat) :
    MasterSites (xs.map (dated lead)) (es.map (due (shift+lead))) := by
  induction h with
  | nil => exact .nil
  | @cons x e xs es h _ ih =>
    obtain ⟨d,ge,pay⟩ := h
    obtain ⟨sm,rest⟩ := List.forall_mem_cons.mp small
    obtain ⟨_,_,_,amk,_⟩ := MasterOp.immediate sm.2.1 sm.2.2.1 sm.2.2.2
    cases x with
    | mk t ch op =>
      change t = _ at d
      change op = _ at pay
      subst t op
      simp only [List.map_cons,dated,due,code,amk,Scheduling.CycleExpr.fixed]
      rw [show (e.offset + (↑(shift+lead) : Int)).toNat = (e.offset+shift).toNat + lead by omega]
      exact .cons sm.2.2.2 amk (MasterOp.ttl_ports ..).2 (ih rest)

/-- The paired inputs and outputs of the scheduler are joined by their
actual calibrated issue cycle. No caller-provided calendar. -/
private theorem inline (placed : Placed reg es m shift)
    (desc : Describes reg.commands es) (h : Point.Layout m 0 im) :
    ∃ ps tail, Point.Gaps m.duration.b 0
      (es.map fun e => ((due (shift+m.lead) e).1.b,[code e])) ps ∧
      im.toList = (startup ++ ps.flatMap (·.emit 0) ++ shutdown).map encode ++ tail := by
  obtain ⟨ordered,cal,ok,⟨_,_,pack⟩,words⟩ := h
  rw [dated_eq (m := m) (i := 0) (sorted placed.sites desc.order) (fun _ => rfl) ok] at pack
  have ttl := mapped placed.sites (fun e he => (desc.valid e he).2) m.lead
  have lt : (es.map (due (shift+m.lead))).Pairwise (fun a b => a.1.b < b.1.b) := by
    have ge : ∀ e ∈ es, 0 ≤ e.offset + shift := by
      have rs := placed.sites
      generalize m.sites 0 = xs at rs
      clear desc placed words ttl pack ok
      induction rs with
      | nil => simp
      | cons h _ ih => exact List.forall_mem_cons.mpr ⟨h.2.1,ih⟩
    apply List.pairwise_map.mpr
    refine desc.order.imp_of_mem ?_
    intro a b ha _ l
    have := ge a ha
    simp only [due,Scheduling.CycleExpr.fixed]
    omega
  obtain ⟨ps,tail,gaps,_,eq⟩ := words _ (Point.immediate ttl lt pack)
  rw [List.map_map] at gaps
  exact ⟨ps,tail,gaps,eq⟩


private theorem execute {base finish arm : Nat} {ps}
    (gaps : Point.Gaps finish arm (es.map fun e => ((due base e).1.b,[code e])) ps)
    (direct : ∀ e ∈ es, e.small ∧ 0 ≤ e.offset + base)
    (o : Nat) (x : View) (start : (x.clock:Int) = o + ((arm:Int) - base)) :
    Host.InTime ((arm:Int) - base) es ∧
    Executes (ps.flatMap (·.emit 0)) x (Host.draw o ((finish:Int)-base) x es) := by
  induction es generalizing ps x arm with
  | nil =>
    cases gaps with
    | done g =>
      obtain ⟨le,bound,delay⟩ := g.sound
      have eq : x.delay (finish-arm) = Host.draw o ((finish:Int)-base) x [] := by
        simp only [Host.draw,View.delay]
        congr 1;omega
      rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,delay,← eq]
      exact ⟨.done,Executes.delay _ _ bound⟩
  | cons e es ih =>
    obtain ⟨⟨sm,ge⟩,remaining⟩ := List.forall_mem_cons.mp direct
    cases gaps with
    | next g tail =>
      obtain ⟨le,bound,delay⟩ := g.sound
      let t := (due base e).1.b
      have time : (t:Int) = e.offset + base := Int.toNat_of_nonneg ge
      change arm ≤ t at le
      let mid := (x.delay (t-arm)).edit e.mask e.value
      obtain ⟨ready,act⟩ := ih tail remaining mid (by
        change ((↑(x.clock+(t-arm)+1)):Int) = o + (↑(t+1) - (base:Int))
        omega)
      have tick : (↑(t+1) : Int) - base = e.offset+1 := by omega
      change Host.InTime ((↑(t+1) : Int) - base) es at ready
      rw [tick] at ready
      refine ⟨.step (by omega) ready,?_⟩
      have same : x.delay (t-arm) = {x with clock := (o + e.offset).toNat} := by
        simp only [View.delay]
        congr 1;omega
      simp only [List.flatMap_cons,delay,Host.draw]
      rw [← same]
      obtain ⟨u,k,rhs,amk,mv,sv⟩ := MasterOp.immediate sm.2.1 sm.2.2.1 sm.2.2.2
      have edit : Executes [code e] (x.delay (t-arm)) mid := by
        rw [code,amk]
        apply Executes.immediate _ (.xp u k) rhs _ _ sm.1 (fun _ => congrArg some mv)
        intro _
        rcases sv with ⟨_,_,rfl,val⟩|⟨_,rfl,val⟩ <;> exact congrArg some val
      exact (Executes.delay _ _ bound).thenDo (edit.thenDo act)


private theorem straightFree {p : Fixed} (h : Straight Schema.empty p) : p.Direct := by
  induction h <;> simp_all [Block.Direct,Block.Free,Source.Event.edge]

def Correct (p : ProgramM rack α) (im : Array Word) (s : Master.State) : Prop :=
  ∃ exp z, masterExposure p Schema.empty.lowerBinding {} 0 (.shot s.wallClock) s.ext.board.ttl =
      some exp ∧ runImage im z.pc s = some z ∧
    Straight.Stopped z ∧ Master.Frame s z ∧ z.wallClock = exp.timing.finish+2 ∧
    z.holdAt = some (exp.timing.finish+3) ∧ Host.observed (view z) = exp.events ∧
    z.ext.board.ttl = Host.finalLevel s.ext.board.ttl exp.events

variable {p : ProgramM rack α} {env : RigEnv rack} {s : Master.State}
private theorem correct {tree block : Fixed}
    (run : p.run = .ok (x,tree)) (epoch : tree.epochs = .last block)
    (active : Observation.execute Schema.empty.lowerBinding {} 0 [] 0 0 block = some reg)
    (valid : (reg.exit (masterLevels 0 s.ext.board.ttl)).isSome)
    (groups : Bursts (reg.ordered pinOffset) es) (order : Chronological es)
    (placed : Placed reg es m shift)
    (h : Point.Layout m 0 im) (cap : im.size ≤ ichCapacity) (start : Master.Launch s) :
    Correct p im s := by
  have desc := groups.describe_source order
  obtain ⟨ps,tail,gaps,pre⟩ := inline placed desc h
  let base := shift+m.lead
  let x := (view s).delay 2
  let time := clock (.shot s.wallClock) reg.cursor (demand es 0).reverse
  let finish := (m.duration.b:Int) - base
  obtain ⟨origin,endTime⟩ := exact_clock groups placed.pre placed.lead placed.stop
    (by omega) (.shot s.wallClock)
  have startTime : (time.origin:Int) = x.clock + (↑shift + (m.lead:Int)) := origin
  have first : (x.clock:Int) = time.origin + ((↑(0:Nat):Int)-base) := by unfold base; omega
  have ge : ∀ e ∈ es, 0 ≤ e.offset + base := by
    suffices ∀ {xs fs}, Rows (Matches shift) xs fs → ∀ e ∈ fs, 0 ≤ e.offset + base from this placed.sites
    intro xs fs rs
    induction rs with
    | nil => simp
    | cons h _ ih =>
      have := h.2.1
      exact List.forall_mem_cons.mpr ⟨by unfold base;omega,ih⟩
  obtain ⟨ready,act⟩ := execute gaps (fun e he => ⟨(desc.valid e he).2,ge e he⟩) time.origin x first
  let xs := ps.flatMap (·.emit 0)
  have len := congrArg List.length pre
  simp only [List.length_append,List.length_map,Array.length_toList] at len
  change im.size = 2+xs.length+2+tail.length at len
  have atPC : EncodedAt im s.pc (startup ++ xs ++ shutdown) := by
    intro j hj
    rw [start.pc,Nat.zero_add,← Array.getElem?_toList,pre,List.getElem?_append_left
      (by simpa only [List.length_map] using hj),List.getElem?_map,List.getElem?_eq_getElem hj];rfl
  obtain ⟨z,fetched,stopped,pc,history,frame⟩ := act.prefix start (by change xs.length + 4 ≤ _; omega) atPC
  have empty : Host.raw x = [] := by simp [Host.raw,x,View.delay,view,start.empty]
  have fresh : Fresh 0 (Host.raw x) x.clock := by rw [empty];rfl
  obtain ⟨ct,mask,events⟩ := Host.render (finish := finish) groups ready time.origin x 0 first fresh
  have wall := congrArg View.clock history
  change z.wallClock = (Host.draw time.origin finish x es).clock + 2 at wall
  rw [ct,← show time.finish = ((time.origin:Int)+finish).toNat from endTime] at wall
  refine ⟨⟨time,Host.observed (view z)⟩,z,?_,by rw [pc];exact fetched,stopped,frame,wall,?_,rfl,?_⟩
  · erw [Host.run_source run epoch active valid,scan_exact groups order,history]
    rw [empty] at events
    change (latchTrace x.ttl ((reg.ordered pinOffset).map (writeAt time.origin))).map _ = _
    unfold latchTrace
    rw [events];rfl
  · rw [stopped.held,wall]
  · have levels := Host.draw_level time.origin finish x es s.ext.board.ttl
      (by unfold Host.observed; rw [empty];rfl)
    change (view z).ttl = Host.finalLevel s.ext.board.ttl (Host.observed (view z))
    rw [history]
    exact levels

theorem broadcast {f : BroadcastPlan rack} {a : PointArtifact rack}
    (ok : compileWithResult f p env = .ok (x,a))
    (supported : Supported p Schema.empty.lowerBinding s.ext.board.ttl) (start : Master.Launch s) :
    Correct p (a.imagesAt 0 0) s := by
  obtain ⟨value,tree,block,reg,es,src,one,shape,active,valid,groups,order⟩ := supported
  obtain ⟨⟨tree',_,planned,_⟩,eq,⟨cache,built⟩,_⟩ := compilePoint_origin ok
  have sameTree := Build.planned_stable planned src (Block.Direct.loopFree (Block.free_of_epoch one (straightFree shape)))
  rw [sameTree] at planned
  have layout := a.ok
  rw [eq] at layout
  rw [Host.only_board f.master] at built
  have same : p.lower = ProgramM.lowerRegion value tree := by
    funext st
    unfold ProgramM.lower
    erw [planned];rfl
  rw [same] at built
  obtain ⟨m,shift,kind,placed⟩ := island one shape active (groups.describe_source order) built
  rw [kind] at layout
  have plan := point_dense layout (Host.solo f)
  rw [Host.only_board f.master] at plan
  exact correct src one active valid groups order placed plan (linkProgram_capacity ((a.plans 0).linked 0)) start

def member : (SyncFabric.single (0 : BoardId rack)).Member := ⟨0,by decide⟩

theorem domain {a : DomainArtifact (.single (0 : BoardId rack))} {k d} [ControlIR.Result α]
    (ok : CatSeq.compile (.single (0 : BoardId rack)) p d = .ok (x,a))
    (scheduled : a.info = .scheduled env k)
    (supported : Supported p Schema.empty.lowerBinding s.ext.board.ttl) (start : Master.Launch s) :
    Correct p ((a.plans member).image 0) s := by
  obtain ⟨value,tree,block,reg,es,src,one,shape,active,valid,groups,order⟩ := supported
  obtain ⟨r,run,evidence⟩ := compile_result ok
  cases Build.planned_stable run src (Block.Direct.loopFree (Block.free_of_epoch one (straightFree shape)))
  obtain ⟨_,auth,_,_,⟨cache,built⟩,layout⟩ := evidence env k scheduled
  cases auth.trace.stable (Block.free_of_epoch one (straightFree shape))
  obtain ⟨m,shift,kind,placed⟩ := island one shape active (groups.describe_source order) built
  rw [kind] at layout
  exact correct src one active valid groups order placed (point_members layout member.property)
    (linkProgram_capacity ((a.plans member).linked 0)) start

end Pipeline.RTMQ.Point
