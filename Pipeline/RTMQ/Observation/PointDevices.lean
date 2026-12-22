import Pipeline.RTMQ.Observation.PointReference

namespace Pipeline.RTMQ.Point
open CatSeq CatSeq.Source CatSeq.Template RTMQ.Spec RTMQ.IR RTMQ.Lowering
open Host.Coherent IslandScheduler ImageReplay CommitLog
variable {caps : RwgCaps} {k : BoardKind} {shift base t : Nat}

open RTProgramCompiler
variable {gs : List Switch} {ds : List SetDac} {α : Type} {p : ProgramM (rack caps) α}
    {value : α} {env : RigEnv (rack caps)}
    {images : BoardId (rack caps) → Array Word}

structure Fleet (caps : RwgCaps) where
  master : NodeState MasterExt
  rf : NodeState (RwgExt caps)
  analog : NodeState RspExt

structure Launch (x : Fleet caps) (t : Nat) : Prop where
  master : Entry x.master t
  rf : Entry x.rf t
  analog : Entry x.analog t
  muted : x.rf.ext.board.pdm = 0x1111

variable {x : Fleet caps}

structure SourceRun (p : ProgramM (rack caps) α) (gs : List Switch) (ds : List SetDac)
    (cursor : Int) : Prop where
  order : Ordered gs ds
  positive : 0 < cursor
  source : ∃ value tree, p.run = .ok (value,tree) ∧ ∃ body : Body caps,
    tree.epochs = .last body ∧
    Commands (body.reference Schema.empty.lowerBinding 0 0).events gs ds ∧
    (body.reference Schema.empty.lowerBinding 0 0).cursor.cycles = cursor

def Executes (images : BoardId (rack caps) → Array Word) (x : Fleet caps)
    (t : Nat) (gs : List Switch) (ds : List SetDac) (cursor : Int) :=
  ∃ origin n a b c er ep, Timing.Span gs ds cursor origin n ∧
    MachineRTProgramRun (fabric caps) images (states x.master x.rf x.analog) (states a b c) ∧
    Leader (images 0) x.master a (t+n) ∧
    Worker (images 1) x.rf b b.ext.board (t+n) er ∧
    Worker (images 2) x.analog c c.ext.board (t+n) ep ∧
    GateExecution.Gates ((t:Int)+origin) x.rf.ext.board.pdm gs x.rf.ext.board b.ext.board er ∧
    Response.Observed ((t:Int)+origin) (Response.view x.analog.ext.board)
      (analogs ds) (Response.view c.ext.board) ep ∧
    ∀ es : Events caps, Commands es gs ds → ∃ inputs, Shared es inputs ∧
      RFHistory x.rf.ext.board Schema.empty.lowerBinding ((t:Int)+origin) inputs b.ext.board er ∧
      Response.Reference x.analog.ext.board ((t:Int)+origin) inputs c.ext.board ep

theorem execute_devices {m : RigidIsland (rack caps) pointDomain} {es s}
    (launch : Launch x t) (c : Commands es gs ds) (order : Ordered gs ds)
    (h : RequestsAt s es) (pos : Positioned s m) (plans : Images m images) :
    Executes images x t gs ds s.cursor.b := by
  obtain ⟨empty,rf,dac⟩ := c.deliver order h pos
  obtain ⟨a,leader⟩ := master launch.master (idle _ (plans.cap 0) (plans.plan 0) empty)
  obtain ⟨y,er,fr,gates⟩ := GateExecution.gates (plans.cap 1) (plans.plan 1) rf order.rf x.rf.ext.board t
  obtain ⟨z,ep,fp,obs⟩ := AnalogExecution.analog (plans.cap 2) (plans.plan 2) dac order.dac x.analog.ext.board t
  obtain ⟨b,r⟩ := worker launch.rf fr rfl
  obtain ⟨e,p⟩ := worker launch.analog fp rfl
  have both := together (images := images) leader r p
  rw [←r.exit.state] at gates r
  rw [←p.exit.state] at obs p
  rw [←launch.muted] at gates
  have time := Timing.span c order h pos
  exact ⟨_,_,_,_,_,_,_,time,both,leader,r,p,gates,obs,
    fun _ cmds => cmds.reference order time launch.muted gates obs⟩


variable {cursor : Int}

private theorem admittedFree {p : Body caps} {origin now : Duration}
    (h : ∀ z ∈ (p.reference Schema.empty.lowerBinding origin now).events, Admitted z.1) :
    p.Direct := by
  induction p generalizing origin now with
  | loop =>
    simp only [Block.reference,List.forall_mem_append,List.forall_mem_cons] at h
    obtain ⟨⟨⟨⟨bad,_⟩,_⟩,_⟩,_⟩ := h
    cases bad
  | choice _ _ a b l r =>
    simp only [Block.reference, List.forall_mem_append] at h
    obtain ⟨⟨⟨⟨_,left⟩,_⟩,right⟩,_⟩ := h
    exact ⟨l left,r right⟩
  | seq a b l r | «par» a b l r =>
    simp only [Block.reference, List.forall_mem_append] at h
    exact ⟨l h.1,r h.2⟩
  | select _ a b c l m r =>
    simp only [Block.reference, List.forall_mem_append] at h
    obtain ⟨⟨⟨⟨⟨⟨_,edge⟩,_⟩,msg⟩,_⟩,conflict⟩,_⟩ := h
    exact ⟨l edge,m msg,r conflict⟩
  | stage _ _ ih | located _ _ ih | offset _ _ _ ih | atTime _ _ ih =>
    simp only [Block.reference] at h
    exact ih h
  | emit e =>
    have good := h (e,now) (by simp [Block.reference])
    cases good <;> trivial
  | _ => trivial

theorem broadcast_devices {a : PointArtifact (rack caps)}
    (ok : compileWithResult (fabric caps) p env = .ok (value,a))
    (src : SourceRun p gs ds cursor) (launch : Launch x t) :
    Executes (a.imagesAt 0) x t gs ds cursor := by
  obtain ⟨v,tree,run,body,epoch,commands,clock⟩ := src.source
  obtain ⟨⟨_,_,planned,_⟩,eq,⟨cache,built⟩,_⟩ := compilePoint_origin ok
  rw [Build.planned_stable planned run (Block.Direct.loopFree (Block.free_of_epoch epoch (admittedFree commands.admitted)))] at planned
  have layout := a.ok
  rw [eq] at layout
  have same : p.lower = ProgramM.lowerRegion v tree := by
    funext st
    unfold ProgramM.lower
    erw [planned];rfl
  rw [same] at built
  obtain ⟨m,s,kind,h,time,pos⟩ := requests epoch (clock.symm ▸ src.positive)
    commands.admitted built
  rw [kind] at layout
  rw [←clock,←time]
  exact execute_devices launch commands src.order h pos (broadcast_images layout)

theorem domain_devices {a : DomainArtifact (cluster caps)} {k d} [ControlIR.Result α]
    (ok : CatSeq.compile (cluster caps) p d = .ok (value,a))
    (scheduled : a.info = .scheduled env k)
    (src : SourceRun p gs ds cursor) (launch : Launch x t) :
    Executes (fun i => a.image ⟨i,(coordinated_end i).1⟩) x t gs ds cursor := by
  obtain ⟨v,tree,run,body,epoch,commands,clock⟩ := src.source
  obtain ⟨r,compiled,evidence⟩ := compile_result ok
  cases Build.planned_stable compiled run (Block.Direct.loopFree (Block.free_of_epoch epoch (admittedFree commands.admitted)))
  obtain ⟨_,auth,_,_,⟨cache,built⟩,layout⟩ := evidence env k scheduled
  cases auth.trace.stable (Block.free_of_epoch epoch (admittedFree commands.admitted))
  obtain ⟨m,s,kind,h,time,pos⟩ := requests epoch (clock.symm ▸ src.positive)
    commands.admitted built
  rw [kind] at layout
  rw [←clock,←time]
  exact execute_devices launch commands src.order h pos (domain_images layout)

end Pipeline.RTMQ.Point
