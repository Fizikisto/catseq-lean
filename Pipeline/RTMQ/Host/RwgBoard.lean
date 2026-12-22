import Pipeline.RTMQ.Host.RwgEffects

open CatSeq Conversion.CatSeqToRTMQ.Host
namespace Pipeline.RTMQ.Host.Coherent
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source BoardSelection IslandScheduler
open ImageReplay

variable {extra : List BoardDescriptor}
variable {caps : RwgCaps} {cal : Calendar Work} {s : Schema}
    {b : Binding s} {zero : Int} {cs : Captures s}
    {rx : RwgState caps} {a : Island (rfRack caps extra) s}

structure RFEntry (rx : RwgState caps) (time : Nat) : Prop where
  parked : rx.pdm = ({} : Device.State).pdm
  small : rx.marks &&& 15 = rx.marks
  owned : rx.marks &&& ~~~rx.markOwned = 0
  unused : rx.ttl &&& rx.markOwned = 0
  ready : ∀ i : Fin 4, rx.portReady[i] ≤ time ∧ rx.strobeReady[i] ≤ time

theorem rf_runs {time : Nat}
    (placed : a.Placed (fun _ => {}) (rfId caps extra))
    (start : RFEntry rx time)
    (only : ∀ e ∈ a.trace.events.zipIdx, RFInput (rfId caps extra) e) (b : Binding s) :
    ∃ (ws : List (ProjectedWrite (rfRack caps extra) s (.rwg caps))) (cs : Captures s)
      (commits : Std.TreeMap Nat (Packet (rfRack caps extra) s)) (sites : List (CycleExpr × Site (.rwg caps)))
      (cal : Calendar Work) (keys : List (RFKey (rfRack caps extra) s caps)) (args : Operands), ∃ rows last out,
      BoardProjection (rfId caps extra) a.trace {} ws (a.exit (rfId caps extra)) ∧
      keys.map Prod.snd = ws ∧ Keyed cs commits 0 keys sites ∧
      (∀ i ∈ sites, Identified cs i) ∧
      (∀ key (lane : Fin 128) (c : Capture s) vars, cs[(key,lane.val)]? = some (c,vars) →
        args key lane = c.concrete b) ∧
      Allocated 0 cal caps (fun due lane => cs[(due.b,lane.val)]?.elim [] Prod.snd)
        {servo := .replicate 2 {}} {} sites rows last ∧
      cal.allocations.Perm rows ∧ cal.allocations.Pairwise (fun x y => x.start.b < y.start.b) ∧
      Sampled rx out (keys.flatMap (digital b (origin a b time) rx.marks (priorTable rx.tones args cal))) ∧
      out.marks = rx.marks ∧ out.pdm = ws.foldl writePdm rx.pdm ∧
      out.tones = cal.allocations.foldl (stageRow args) rx.tones ∧
      ScheduledRows b a (rfId caps extra) rx out time
        (keys.flatMap (digital b (origin a b time) rx.marks (priorTable rx.tones args cal))) := by
  obtain ⟨ws,cs,commits,sites,cal,boundary,items,tag,proj,writes,stamped,ordinary,
    ⟨lanes,known,packed⟩,valid,view,groups,intact,shifts,anchors⟩ := placed.clocked b
  change some (Vector.replicate 2 ({} : RTMQ.Spec.RspLane)) = some lanes at known
  cases known
  have rf := proj.soundRF (caps := caps) rfl (by simp [CleanLanes]) only
  have direct := ordinary (fun w hw => (rf w hw).2.1)
  have auth := identified writes rf
  obtain ⟨keys,eq,proof⟩ := keyed writes rf
  obtain ⟨rows,last,alloc,perm,_⟩ := packBoard_allocated (supported auth) packed
  obtain ⟨emit,images⟩ := board_images writes rf packed view b
  have trace := accounts proof alloc (fun _ h => perm.mem_iff.mpr h)
  have clock : Clock b (origin a b time) cal items := clock_of_view valid view shifts (by
    intro z hz
    have bound := (anchors z hz).1
    unfold origin
    omega)
  have balance : Accounts cal keys (allocs items) := by
    have transfer : (allocs items).Perm rows := by unfold allocs;rw [clock.view];exact perm
    constructor
    · intro k hk
      obtain ⟨x,hx,sig⟩ := trace.issue k hk
      exact ⟨_,transfer.mem_iff.mpr hx,sig⟩
    exact fun x hx => trace.total x (transfer.mem_iff.mp hx)
  have plan := balance.aligned proof.order clock.sorted (by
    intro x hx _ _ _ _
    unfold allocs
    rwa [clock.view])
  have quiet : ∀ z ∈ items, High z.1.allocation → commits[z.1.start.b]? = none := by
    intro z hz hi
    apply clock.noHigh balance _ hz hi
    intro j p hit
    obtain ⟨w,hw,d,mem⟩ := stamped j p hit
    exact proof.present (rf w hw).1 mem
  have mapped := sources alloc auth
  have d : DeviceRows caps cs b (origin a b time) cal items emit commits :=
    ⟨⟨clock,fun _ hx => mapped _ (perm.mem_iff.mp hx),images,⟨_,_,_,_,_,_,alloc,perm⟩⟩,
      fun z hz => (anchors z hz).2,quiet,intact⟩
  have space := groups.spacing (fun z hz => (anchors z hz).2) (a.deadlines 1 b (placed.ordinary direct))
  have safe : Running b (origin a b time) commits items rx rx.marks := by
    refine ⟨rfl,start.small,start.owned,start.unused,?_⟩
    intro z hz i _
    have ready := start.ready i
    have bound := (anchors z hz).1
    unfold origin begins
    omega
  let args : Operands := fun j i => cs[(j,i.val)]?.elim {} (fun v => v.1.concrete b)
  have values : ∀ key (lane : Fin 128) (c : Capture s) vars, cs[(key,lane.val)]? = some (c,vars) →
      args key lane = c.concrete b := by
    intro key lane c vars hit
    simp [args,hit]
  obtain ⟨out,run,frame,marks,final,bank⟩ := plan.execute (past := []) d values proof.lookup safe space (base := rx.tones) rfl
  rw [eq] at final
  rw [held_nil] at run
  refine ⟨_,_,_,_,_,_,args,_,_,_,proj,eq,proof,auth,values,alloc,perm,?_,frame,marks,final,bank,
    ScheduledRows.rows placed direct groups (fun z hz => (anchors z hz).2) images run⟩
  rw [← clock.view,List.pairwise_map]
  exact clock.sorted


end Pipeline.RTMQ.Host.Coherent
