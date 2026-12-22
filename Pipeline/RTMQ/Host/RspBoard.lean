import Pipeline.RTMQ.Host.RspActions
import Pipeline.RTMQ.Host.Registers

open CatSeq Conversion.CatSeqToRTMQ.Host
namespace Pipeline.RTMQ.Host.Coherent.Response
open RTMQ.Spec RTMQ.IR RTMQ.Lowering ImageReplay IslandScheduler Servo
open Template Source

abbrev rowsOf (is : List (Item s)) := is.map (fun i => i.1.allocation)

variable {s : Schema} {r : Rig} {cs : Captures s} {lo : Nat}
    {commits : Std.TreeMap Nat (Packet r s)} {sites : Sites} {cal : Calendar Work}
    {items : List (Item s)} {b : Binding s} {zero : Int} {ws : List (ProjectedWrite r s .rsp)}
    {l : Loaded} {rx state : RspState} {emit : Row → List Instr}

private theorem empty {xs} (h : Stages cs lo .rsp xs sites) : sites = [] := by
  cases h; rfl

theorem site_order (link : SiteWrites cs commits lo ws sites)
    (ok : ∀ w ∈ ws, RspWrite w.timed.payload) : RspOnly sites ∧ Keys lo sites := by
  induction link with
  | nil => exact ⟨by simp [RspOnly],by simp [Keys]⟩
  | step order _ _ _ _ stages _ ih =>
    obtain ⟨supported,le,sorted⟩ := ih (fun _ hw => ok _ (.tail _ hw))
    rw [empty stages,List.nil_append]
    refine ⟨List.forall_mem_cons.mpr ⟨⟨_,rfl,ok _ (.head _)⟩,supported⟩,
      List.forall_mem_cons.mpr ⟨order,fun j hj => Nat.le_trans (Nat.le_succ_of_le order) (le _ hj)⟩,
      .cons (fun i hi => le i hi) sorted⟩

theorem exists_issue {xs : List Allocation} (code : Servo.Sequence l sites xs) :
    ∀ i ∈ sites, ∃ a ∈ xs, a.start.b = i.1.b ∧ a.due.b = i.1.b := by
  induction code with
  | done => simp
  | field _ _ _ _ ih =>
    intro i hi
    obtain ⟨a,ha,eq⟩ := ih i hi
    exact ⟨a,.tail _ ha,eq⟩
  | issue pair _ _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|later
    · have p := pair.2.2.2.2.2
      exact ⟨_,.tail _ (.head _),p.1,p.2.1⟩
    obtain ⟨a,ha,eq⟩ := ih i later
    exact ⟨a,.tail _ (.tail _ ha),eq⟩

theorem words {xs : List Allocation} (code : Servo.Sequence l sites xs) :
    ∀ a ∈ xs, ∃ u, a.payload = .words u := by
  induction code with
  | done => simp
  | field _ _ pay _ ih => exact List.forall_mem_cons.mpr ⟨⟨_,pay⟩,ih⟩
  | issue pair _ _ ih => exact List.forall_mem_cons.mpr ⟨⟨_,pair.1⟩,
      List.forall_mem_cons.mpr ⟨⟨_,pair.2.1⟩,ih⟩⟩

theorem literal_rows (code : Servo.Sequence l sites (rowsOf items)) (cs : Captures s) (b : Binding s) :
    ∃ emit : Row → List Instr, ∀ x ∈ items, RowImage cs b x.1 (emit x.1) := by
  have exist (row : Row) :
      ∃ u, (∃ x ∈ items, x.1 = row) → RowImage cs b row u := by
    by_cases h : ∃ x ∈ items, x.1 = row
    · obtain ⟨x,hx,rfl⟩ := h
      obtain ⟨u,pay⟩ := words code _ (List.mem_map_of_mem hx)
      exact ⟨u,fun _ => .fixed _ pay⟩
    exact ⟨[],fun e => False.elim (h e)⟩
  exact ⟨fun r => (exist r).choose,fun x hx => (exist _).choose_spec ⟨_,hx,rfl⟩⟩

theorem ordered (clock : Clock b zero cal items) {fence xs}
    (pack : Transactions fence sites xs) (perm : cal.allocations.Perm xs) (keys : Keys 0 sites) :
    Servo.Sequence .idle sites (rowsOf items) := by
  have sort : Ordered (rowsOf items) := by
    rw [Ordered,rowsOf,List.pairwise_map]
    exact clock.sorted
  have sep : Separate (rowsOf items) := by
    intro a ha v hv lt
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    exact clock.stop hx hy lt
  have aligned := pack.chronological keys (show (rowsOf items).Perm xs by
    unfold rowsOf; rw [clock.view];exact perm) sort sep
  exact interleave sort sep keys aligned.split.1 aligned.split.2


structure PositionedRows (commits : Std.TreeMap Nat (Packet r s)) (cs : Captures s) (b : Binding s)
    (zero : Int) (items : List (Item s)) (emit : Row → List Instr) : Prop where
  exactImage : ∀ z ∈ items, RowImage cs b z.1 (emit z.1)
  stamp : ∀ z ∈ items, AtDeadline commits z.1 z.2
  quiet : ∀ z ∈ items, z.1.start.b < z.1.context.calibratedIssueCycle.b → commits[z.1.start.b]? = none
  intact : items.Pairwise (Unbroken commits)
  begin : ∀ z ∈ items, 0 ≤ zero + begins b z

variable {x y : Item s}

theorem PositionedRows.tail (h : PositionedRows commits cs b zero (x::items) emit) :
    PositionedRows commits cs b zero items emit :=
  ⟨fun z hz => h.exactImage z (.tail _ hz),fun z hz => h.stamp z (.tail _ hz),
   fun z hz => h.quiet z (.tail _ hz),(List.pairwise_cons.mp h.intact).2,
   fun z hz => h.begin z (.tail _ hz)⟩

theorem PositionedRows.image {p} (h : PositionedRows commits cs b zero (x::items) emit)
    (pay : x.1.payload = .words p) : emit x.1 = p :=
  (h.exactImage _ (.head _)).unique (.fixed _ pay)

theorem PositionedRows.pair {op : RspOp} {k p}
    (h : PositionedRows commits cs b zero (x::y::items) emit)
    (pair : Pair k op x.1.allocation y.1.allocation)
    (stored : commits[k]? = some p) :
    Joined x y ∧ begins b x + x.1.length = begins b y ∧ begins b y = (p.issue.eval b).cycles ∧
    emit x.1 ++ emit y.1 = transactionWords op ∧
    zero + begins b x = ((zero + (p.issue.eval b).cycles).toNat : Int) - (trailer (op.lower 19)).length := by
  obtain ⟨pre,last,len,pos,adj,eq,atKey,first,_⟩ := pair
  simp only [CalendarEntry.allocation] at len pos adj eq atKey first
  have gap := h.quiet x (.head _) (by omega)
  have aligned := (List.pairwise_cons.mp h.intact).1 y (.head _) gap (adj.trans eq.symm)
  have near : begins b x + x.1.length = begins b y := by unfold begins;rw [aligned]; omega
  have issue := ((h.tail.stamp y (.head _)) (eq.trans atKey.symm)).2 _ (eq.symm ▸ stored)
  change y.2 = p.issue - Time.fixed ⟨y.1.start.b⟩ at issue
  have time : begins b y = (p.issue.eval b).cycles := by
    simp [begins,issue];exact Int.sub_add_cancel ..
  have low := h.tail.begin y (.head _)
  exact ⟨⟨by omega,by omega,by omega,aligned,_,_,pre,last⟩,near,time,by rw [h.image pre,h.tail.image last];rfl,by omega⟩

theorem placed_rows (clock : Clock b zero cal items)
    (code : Servo.Sequence l sites (rowsOf items))
    (sources : ∀ j p, commits[j]? = some p → ∃ i ∈ sites, i.1.b = j)
    (images : ∀ z ∈ items, RowImage cs b z.1 (emit z.1))
    (times : ∀ z ∈ items, AtDeadline commits z.1 z.2)
    (intact : items.Pairwise (Unbroken commits)) :
    PositionedRows commits cs b zero items emit := by
  refine ⟨images,times,?_,intact,?_⟩
  · intro z hz lt
    cases eq : commits[z.1.start.b]? with
    | none => rfl
    | some p =>
      obtain ⟨i,hi,e⟩ := sources _ _ eq
      obtain ⟨a,ha,start,stamp⟩ := exists_issue code i hi
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
      have same : w.1.start.b = z.1.start.b := start.trans e
      have hit := clock.lookup hw
      rw [same,clock.lookup hz] at hit
      change w.1.context.calibratedIssueCycle.b = _ at stamp
      rw [← Option.some.inj hit,e] at stamp
      omega
  · intro w hw
    have := clock.base _ hw
    unfold begins
    omega

/-- Source transaction history, with the projected time and payload,
    independent of whether there were early or interleaved coefficients. -/
inductive History (b : Binding s) (zero : Int) :
    RspState → List (ProjectedWrite r s .rsp) → RspState → List ImageReplay.Event → Prop where
  | nil {x : RspState} : History b zero x [] x []
  | cons {x y : RspState} {w : ProjectedWrite r s .rsp}
      (first : Observe x (zero + (w.issue.eval b).cycles).toNat w.timed.payload y o)
      (tail : History b zero y more u obs) :
      History b zero x (w::more) u (⟨(zero + (w.issue.eval b).cycles).toNat,o⟩::obs)

inductive Bound (commits : Std.TreeMap Nat (Packet r s)) :
    List (ProjectedWrite r s .rsp) → Sites → Prop where
  | nil : Bound commits [] []
  | step {k : CycleExpr} {w : ProjectedWrite r s .rsp} (hit : commits[k.b]? = some p)
      (issue : p.issue = w.issue) (op : w.timed.payload = payload)
      (tail : Bound commits more future) :
      Bound commits (w::more) ((k,⟨t,c,.peripheral payload⟩)::future)

theorem bind_sites (link : SiteWrites cs commits lo ws sites) : Bound commits ws sites := by
  induction link with
  | nil => exact .nil
  | step _ _ hit issue _ stages _ ih =>
    rw [empty stages,List.nil_append]
    exact .step hit issue rfl ih

theorem run (code : Servo.Sequence l sites (rowsOf items))
    (h : PositionedRows commits cs b zero items emit)
    (link : Bound commits ws sites)
    (same : view state = staged rx l) (hold : Hold rx sites) :
    ∃ out obs, Effects cs b zero emit items state (active l) out obs ∧ History b zero rx ws (view out) obs := by
  generalize eq : rowsOf items = rows at code
  induction code generalizing items state rx ws with
  | done =>
    cases items with
    | cons => contradiction
    | nil =>
      cases link with
      | nil => exact ⟨_,_,.done,by rw [same];exact .nil⟩

  | @field i d ds rows a l ss ok first pay _ ih =>
    cases items with
    | nil => contradiction
    | cons x items =>
      obtain ⟨rfl,reverse⟩ := List.cons.inj eq
      obtain ⟨next,after,act⟩ := prepare same ok (hold_next first hold) _
        (h.begin x (.head _))
      obtain ⟨out,obs,more,history⟩ := ih h.tail link after hold reverse
      rw [← h.image pay] at act
      exact ⟨_,_,.cons (.fixed pay) act more,history⟩
  | @issue a v l l' rest rows t channel key op pair done _ ih =>
    cases items with
    | nil => contradiction
    | cons x items =>
      cases items with
      | nil => simp [rowsOf] at eq
      | cons y items =>
        obtain ⟨rfl,eq1⟩ := List.cons.inj eq
        obtain ⟨rfl,eq2⟩ := List.cons.inj eq1
        cases link with
        | @step _ _ _ _ _ _ _ w hit issue payload tail =>
          obtain ⟨glue,near,_,image,time⟩ := h.pair pair hit
          rw [issue] at time
          obtain ⟨u,next,o,first,after,act⟩ := commit same done (zero + (w.issue.eval b).cycles).toNat
          rw [← image,← time] at act
          obtain ⟨out,obs,more,events⟩ := ih h.tail.tail tail after (hold_after hold first) eq2
          rw [← payload] at first
          exact ⟨_,_,.joined glue near act more,.cons first events⟩



def Admit (x : RspState) (op : RspOp) :=
  RspWrite op ∧ ∀ i a ds, op = .servo i a ds → ∀ d ∈ ds, Stable x d

theorem holds (link : SiteWrites cs commits lo ws sites)
    (ok : ∀ w ∈ ws, Admit rx w.timed.payload) : Hold (view rx) sites := by
  induction link with
  | nil => simp [Hold]
  | step _ _ _ _ _ stages _ ih =>
    rw [empty stages,List.nil_append]
    intro site mem
    rcases List.mem_cons.mp mem with rfl|later
    · intro i a ds eq
      exact (ok _ (.head _)).2 _ _ _ (IslandOp.peripheral.inj eq)
    exact ih (fun w hw => ok w (.tail _ hw)) _ later

theorem projected {caps : RwgCaps} {a : Island (rack caps) s} (rx : RspState) (b : Binding s)
    (time : Nat) (placed : a.Placed (fun _ => {}) 2)
    (ok : ∀ groups, BoardProjection (2 : BoardId (rack caps)) a.trace {} groups (a.exit 2) →
      ∀ w ∈ groups, Admit rx w.timed.payload ∧ w.call = none) :
    ∃ (ws : List (ProjectedWrite (rack caps) s .rsp)) (out : RspState) (obs : List ImageReplay.Event),
      BoardProjection (2 : BoardId (rack caps)) a.trace {} ws (a.exit 2) ∧
      History b (origin a b time) (view rx) ws (view out) obs ∧
      ScheduledRows b a 2 rx out time obs := by
  obtain ⟨ws,cs,commits,sites,cal,boundary,items,tag,proj,writes,stamped,ordinary,
    ⟨lanes,known,packed⟩,valid,orderedRows,groups,intact,shifts,anchors⟩ := placed.clocked b
  change some (Vector.replicate 2 ({} : RTMQ.Spec.RspLane)) = some lanes at known
  cases known
  have support := ok ws proj
  obtain ⟨allowed,keys⟩ := site_order writes (fun w hw => (support w hw).1.1)
  obtain ⟨xs,trans,perm⟩ := Servo.scheduled allowed packed
  have clock : Clock b (origin a b time) cal items := clock_of_view valid orderedRows shifts (by
    intro z hz
    have bound := (anchors z hz).1
    unfold origin
    omega)
  have code := ordered clock trans perm keys
  obtain ⟨emit,images⟩ := literal_rows code cs b
  have placed' := placed_rows clock code (commits := commits) (by
    intro j p hit
    obtain ⟨w,hw,t,mem⟩ := stamped j p hit
    exact ⟨_,mem,rfl⟩) images (fun z hz => (anchors z hz).2) intact
  obtain ⟨out,obs,eff,record⟩ := run (state := rx) code placed' (bind_sites writes)
    rfl (holds writes (fun w hw => (support w hw).1))
  rw [start] at eff
  exact ⟨ws,out,obs,proj,record,ScheduledRows.rows placed (ordinary (fun w hw => (support w hw).2))
    groups (fun z hz => (anchors z hz).2) images eff⟩

end Pipeline.RTMQ.Host.Coherent.Response
