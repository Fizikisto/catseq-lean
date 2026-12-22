import Pipeline.RTMQ.Observation.PointPosition

namespace Pipeline.RTMQ.Point
open CatSeq CatSeq.CompileM CatSeq.Source CatSeq.Template RTMQ.Spec RTMQ.IR RTMQ.Lowering
open Host.Coherent RTProgramCompiler IslandScheduler Internal
variable {caps : RwgCaps} {s u : SeqState (rack caps)} {b : Binding Schema.empty}
  {t : Duration}

structure Lane (k : RwgCaps) where
  index : Fin 128
  valid : index.val % 32 < k.tonesPerPort

def Lane.rf (x : Lane caps) : RfChan (rack caps) :=
  {board := 1,caps,kindEq := rfl,sbg := x.index,toneOk := x.valid}
def dac (caps : RwgCaps) (ch : Fin 6) : DacOut (rack caps) := ⟨2,rfl,ch,0⟩
abbrev Gate (x : Lane caps) (v : Bool) : ProgramM.PointEvent (rack caps) :=
  .device (.rf x.rf (.gate v))
abbrev Analog (k : RwgCaps) (ch : Fin 6) (v : BitVec 20) : ProgramM.PointEvent (rack k) :=
  .device (.dac (dac k ch) (.lit v))

structure Stable (s u : SeqState (rack caps)) : Prop where
  quiet : u.sites 0 = s.sites 0
  grids : u.grids = s.grids
  nodes : u.nodes = s.nodes
  entry : u.islandEntryShadow = s.islandEntryShadow
  ports : u.newPorts = s.newPorts

theorem analog {ch v} (zero : s.cursor.b = 0)
    (ok : Core.offset t (ProgramM.dispatch b t rest (Analog caps ch v)) s = .ok ((),u)) :
    ∃ x : Pending .rsp, x.due.b = t.cycles ∧ x.channel = ch.val ∧
      x.op = .peripheral (.dacInp ch v) ∧
      u.sites 2 = x :: s.sites 2 ∧ u.sites 1 = s.sites 1 ∧ Stable s u := by
  change Core.offset t (ordinary (.dac (dac caps ch) v)) s = .ok ((),u) at ok
  unfold Core.offset ordinary at ok
  simp only [Bool.false_eq_true,ite_false,bind,Except.bind,StateT.bind,liftM,monadLift,MonadLift.monadLift,StateT.lift,
    Op.projectOrdinary,pure,Except.pure,get,getThe,MonadStateOf.get,StateT.get,Op.access] at ok
  generalize EndpointHistory.visit _ _ _ _ = result at ok
  cases result <;> try contradiction
  simp only [set,MonadStateOf.set,StateT.set,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i _ hw
  cases hw
  cases ok
  let x : Pending .rsp := ⟨⟨s.cursor.b+t.cycles+0⟩,ch.val,.peripheral (.dacInp ch v),s.label,
    none,fun _ => false,{},1,(0,0),0⟩
  exact ⟨x,by simp [x,zero],rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩


theorem gated {lane : Lane caps} {v} (zero : s.cursor.b = 0)
    (ok : Core.offset t (ProgramM.dispatch b t rest (Gate lane v)) s = .ok ((),u)) :
    ∃ x : Pending (.rwg caps), x.due.b = t.cycles ∧ x.channel = lane.rf.port.val ∧
      x.op = .peripheral (.pdmWrite (pdmValue lane.rf.port v)) ∧
      u.sites 1 = x :: s.sites 1 ∧ u.sites 2 = s.sites 2 ∧ Stable s u := by
  let a := {s with cursor := ⟨s.cursor.b+t.cycles⟩,rigid := true,pinned := true}
  let action := if v then Pulses.Rwg.rfOn lane.rf else Pulses.Rwg.rfOff lane.rf
  change Core.offset t action s = .ok ((),u) at ok
  unfold Core.offset at ok
  cases h : action a with
  | error e => erw [h] at ok;contradiction
  | ok z =>
    obtain ⟨_,w⟩ := z
    erw [h] at ok
    cases ok
    have step : ∃ prior : SeqState (rack caps), prior.cursor = a.cursor ∧ prior.sites = a.sites ∧
        Stable a prior ∧ setPdm (rig := rack caps) 1 (caps := caps) rfl lane.rf.port 0 v false prior = .ok ((),w) := by
      unfold action at h
      cases v
      · exact ⟨a,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,h⟩
      · change Pulses.Rwg.rfOn lane.rf [] a = _ at h
        unfold Pulses.Rwg.rfOn protectRf at h
        simp only [bind,Except.bind,StateT.bind,liftM,monadLift,MonadLift.monadLift,StateT.lift,
          get,getThe,MonadStateOf.get,StateT.get,pure,Except.pure,RfRequest.resolve,RfClaims.carrier,
          Lane.rf] at h
        generalize Wiring.generator _ _ _ _ = result at h
        cases result <;> try contradiction
        split at h <;> try contradiction
        rename_i _ he
        cases he
        refine ⟨_,?_,?_,?_,h⟩
        · rfl
        · rfl
        exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨prior,c,sites,st,run⟩ := step
    obtain ⟨x,time,port,pay,here,away,g,n,sh,p⟩ := setPdm_issued run
    rw [sites] at here
    refine ⟨x,by rw [time,c];simp [a,zero],port,pay,here,?_,
      ⟨(away 0 (of_decide_eq_true rfl)).trans st.quiet,g.trans st.grids,n.trans st.nodes,
      sh.trans st.entry,p.trans st.ports⟩⟩
    exact (away 2 (of_decide_eq_true rfl)).trans (congrFun sites 2)


abbrev Events (caps : RwgCaps) := List (ProgramM.PointEvent (rack caps) × Duration)

inductive Admitted : ProgramM.PointEvent (rack caps) → Prop
  | gate (l v) : Admitted (Gate l v)
  | analog (ch v) : Admitted (Analog caps ch v)
  | stamp (name : String) : Admitted (.stamp name)

inductive PendingRows : Events caps → List (Pending (.rwg caps)) → List (Pending .rsp) → Prop
  | nil : PendingRows [] [] []
  | gate {x : Pending (.rwg caps)} {l : Lane caps} {v a es rs ps}
      (time : x.due.b = a.cycles) (channel : x.channel = l.rf.port.val)
      (word : x.op = .peripheral (.pdmWrite (pdmValue l.rf.port v)))
      (tail : PendingRows es rs ps) : PendingRows ((Gate l v,a)::es) (x::rs) ps
  | analog {x : Pending .rsp} {ch : Fin 6} {v a es rs ps}
      (time : x.due.b = a.cycles) (channel : x.channel = ch.val)
      (word : x.op = .peripheral (.dacInp ch v))
      (tail : PendingRows es rs ps) : PendingRows ((Analog caps ch v,a)::es) rs (x::ps)
  | stamp {n t es rs ps} (tail : PendingRows es rs ps) : PendingRows ((.stamp n,t)::es) rs ps

theorem PendingRows.append {es fs a b c d}
    (left : PendingRows (caps := caps) es a b) (right : PendingRows fs c d) :
    PendingRows (es++fs) (a++c) (b++d) := by
  induction left with
  | nil => exact right
  | gate t ch w _ ih => exact .gate t ch w ih
  | analog t ch w _ ih => exact .analog t ch w ih
  | stamp _ ih => exact .stamp ih

theorem collect {es : Events caps} (h : ProgramM.Issues b s u es rest)
    (zero : s.cursor.b = 0) (allowed : ∀ z ∈ es, Admitted z.1) :
    ∃ rs ps, PendingRows es rs ps ∧ u.sites 1 = rs.reverse ++ (show List (Pending (.rwg caps)) from s.sites 1) ∧
      u.sites 2 = ps.reverse ++ (show List (Pending .rsp) from s.sites 2) ∧ Stable s u := by
  induction h with
  | empty => exact ⟨[],[],.nil,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  | one h =>
    have a := allowed _ (.head _)
    cases a with
    | analog =>
      obtain ⟨x,t,c,w,ps,rs,st⟩ := analog zero h
      exact ⟨[],[x],.analog t c w .nil,rs,ps,st⟩
    | gate =>
      obtain ⟨x,t,c,w,rs,ps,st⟩ := gated zero h
      exact ⟨[x],[],.gate t c w .nil,rs,ps,st⟩
    | stamp =>
      cases h
      exact ⟨[],[],.stamp .nil,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  | stage _ _ ih =>
    obtain ⟨a,b,x,ra,pa,h⟩ := ih zero allowed
    exact ⟨a,b,x,ra,pa,h.quiet,h.grids,h.nodes,h.entry,h.ports⟩
  | seq left _ ih jh =>
    obtain ⟨a,b,x,ra,pa,l⟩ := ih zero (fun _ z => allowed _ (List.mem_append_left _ z))
    obtain ⟨c,d,y,rb,pb,r⟩ := jh (by rw [left.cursor,zero]) (fun _ z => allowed _ (List.mem_append_right _ z))
    exact ⟨a++c,b++d,x.append y,by rw [rb,ra,List.reverse_append,List.append_assoc],
      by rw [pb,pa,List.reverse_append,List.append_assoc],r.quiet.trans l.quiet,r.grids.trans l.grids,
      r.nodes.trans l.nodes,r.entry.trans l.entry,r.ports.trans l.ports⟩
  | forked _ _ join ih jh =>
    obtain ⟨a,b,x,ra,pa,l⟩ := ih zero (fun _ z => allowed _ (List.mem_append_left _ z))
    obtain ⟨c,d,y,rb,pb,r⟩ := jh zero (fun _ z => allowed _ (List.mem_append_right _ z))
    obtain ⟨_,_,_,_,_,rfl⟩ := Parallel.join_ok join
    refine ⟨a++c,b++d,x.append y,?_,?_,?_,?_,rfl,?_,?_⟩ <;>
      simp only [Parallel.combine,rb,ra,pb,pa,l.quiet,r.quiet,l.grids,r.grids,l.ports,r.ports,
        Parallel.rightEntry,Parallel.fork,List.reverse_append,List.append_nil,
        List.nil_append,List.append_assoc] <;> first
      | rfl
      | erw [List.append_nil,List.append_nil,List.append_assoc]; rfl


structure RequestsAt (s : SeqState (rack caps)) (es : Events caps) : Prop where
  master : s.sites 0 = []
  order : PendingRows es (s.sites 1).reverse (s.sites 2).reverse
  entry : s.islandEntryShadow = {}
  grids : s.grids = []

theorem requests {body tree : Body caps} {env : RigEnv (rack caps)} {k out cache} {x y : α}
    (single : tree.epochs = .last body)
    (positive : 0 < (body.reference Schema.empty.lowerBinding 0 0).cursor.cycles)
    (allowed : ∀ z ∈ (body.reference Schema.empty.lowerBinding 0 0).events, Admitted z.1)
    (ok : (ProgramM.lowerRegion x tree).elaborateForLink env (some 0) = .ok (y,k,⟨out,cache⟩)) :
    ∃ m s, k = .island m ∧ RequestsAt s (body.reference Schema.empty.lowerBinding 0 0).events ∧
      s.cursor.b = (body.reference Schema.empty.lowerBinding 0 0).cursor.cycles ∧ Positioned s m := by
  refine position single positive ?_ ok
  intro z issued
  obtain ⟨rs,ps,items,r,p,h⟩ := collect issued rfl allowed
  refine ⟨h.nodes,h.grids,fun t => ⟨h.quiet,?_,h.entry,h.grids⟩⟩
  dsimp only
  rw [r,p]
  erw [List.append_nil,List.append_nil,List.reverse_reverse,List.reverse_reverse]
  exact items

end Pipeline.RTMQ.Point
