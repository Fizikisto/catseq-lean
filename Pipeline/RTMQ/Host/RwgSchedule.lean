import Pipeline.RTMQ.Host.RwgActions

/-! Relate each actual calendar allocation to its source write. A mask
load or bank selection need not be contiguous with the issue. -/
open CatSeq Conversion.CatSeqToRTMQ.Host
namespace Pipeline.RTMQ.Host.Coherent
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source BoardSelection IslandScheduler
open CalendarProof

variable {caps : RwgCaps} {cal : Calendar Work} {key : Nat} {op : RwgOp}

inductive Preparation : Allocation → Prop where
  | tone {a : Allocation} (pay : a.payload = .tone [t]) : Preparation a
  | select {a : Allocation} (lane : Fin 128) (pay : a.payload = .words [selectBank fteAddr lane.val]) : Preparation a
  | load {a : Allocation} (pay : a.payload = .words (loadImm j v)) (lo : 2 ≤ j.toNat) (hi : j.toNat < fixedGprLimit) :
      Preparation a

inductive Signal (caps : RwgCaps) (cal : Calendar Work) (key : Nat) :
    RwgOp → Allocation → Prop where
  | pdm {a : Allocation} {v : Word} (pay : a.payload = .words [.clo pdmAddr (v.extractLsb' 0 20) .next])
      (high : v.extractLsb' 20 12 = 0 ∨ ∃ x ∈ cal.allocations, x.start.b + 1 = key ∧
        x.payload = .words [.chi pdmAddr (v.extractLsb' 20 12)]) :
      Signal caps cal key (.pdmWrite v) a
  | strobe {a : Allocation} {ports : BitVec 4} (pay : a.payload = .words [.amk sbgAddr m src .next]) (nz : ports ≠ 0)
      (mask : Mask caps cal key (sbgBits ports 0 0) m src) :
      Signal caps cal key (.rwgCommit ports 0 0 0) a

def Prefix (key : Nat) (op : RwgOp) (a : Allocation) :=
  Preparation a ∨ ∃ v, op = .pdmWrite v ∧ a.start.b + 1 = key ∧ a.width = 1 ∧ a.due.b = key ∧
    a.payload = .words [.chi pdmAddr (v.extractLsb' 20 12)]

structure Scheduled (caps : RwgCaps) (cal : Calendar Work) (key : Nat)
    (op : RwgOp) (rows : List Allocation) : Prop where
  here : ∃ x ∈ rows, x.start.b = key
  kind : ∀ x ∈ rows, (x.start.b = key ∧ x.due.b = key ∧ Signal caps cal key op x) ∨
      (x.start.b < key ∧ Prefix key op x)


private theorem literalShape {v : Word} {p : PeripheralPlan}
    (lower : RwgOp.lower caps (.pdmWrite v) 19 = some p) (known : Bool) :
    let q := if pdmIssue p then knownLiteral p known else p
    q.splitMask = none ∧ (p.withScratch 6).issue = .clo pdmAddr (v.extractLsb' 0 20) .next ∧
      ((q.prepare = [] ∧ v.extractLsb' 20 12 = 0) ∨
        q.prepare = [.chi pdmAddr (v.extractLsb' 20 12)]) := by
  cases lower
  change let q := knownLiteral
            {prepare := [.chi pdmAddr (v.extractLsb' 20 12)], issue := .clo pdmAddr (v.extractLsb' 0 20) .next} known
         q.splitMask = none ∧ _ ∧ ((q.prepare = [] ∧ _) ∨ q.prepare = _)
  intro q
  refine ⟨?_, rfl, ?_⟩ <;> unfold q knownLiteral <;> split <;> try split
  all_goals first | rfl | exact Or.inr rfl | exact Or.inl ⟨rfl,by simp_all⟩

inductive PdmChunk (key : Nat) (v : Word) : List Allocation → Prop where
  | short {x : Allocation} (time : x.start.b = key) (due : x.due.b = key) (len : x.width = 1)
      (pay : x.payload = .words [.clo pdmAddr (v.extractLsb' 0 20) .next])
      (upper : v.extractLsb' 20 12 = 0) : PdmChunk key v [x]
  | pair {x y : Allocation} (early : x.start.b + 1 = key) (first : x.due.b = key) (one : x.width = 1)
      (hi : x.payload = .words [.chi pdmAddr (v.extractLsb' 20 12)])
      (time : y.start.b = key) (due : y.due.b = key) (len : y.width = 1)
      (lo : y.payload = .words [.clo pdmAddr (v.extractLsb' 0 20) .next]) :
      PdmChunk key v [x,y]

theorem pdmChunk {v : Word} {p due book next leases after rows}
    (lower : RwgOp.lower caps (.pdmWrite v) 19 = some p)
    (placed : Peripheral 0 (.rwg caps) due p book next leases after rows) :
    PdmChunk due.b v rows := by
  obtain ⟨ctx,t,b,eq,er,_,_,pl⟩ := placed
  obtain ⟨no,pay,prep⟩ := literalShape lower book.pdmKnown
  cases pl with
  | split yes => rw [no] at yes;contradiction
  | direct =>
    rw [pay]
    rcases prep with ⟨nil,upper⟩|full
    · rw [nil]
      have time := congrArg (fun x : CycleExpr => x.b) eq
      exact .short time time rfl rfl upper
    rw [full] at er ⊢
    have early : t.b + 1 = due.b := by
      simp [earlier,guard,Option.bind_eq_some_iff] at er
      obtain ⟨_,rfl⟩ := er
      simp;omega
    have time := congrArg (fun x : CycleExpr => x.b) eq
    exact .pair early time rfl rfl time time rfl rfl

private theorem pdmSchedule {v : Word} {p due book next leases after rows}
    (lower : RwgOp.lower caps (.pdmWrite v) 19 = some p)
    (placed : Peripheral 0 (.rwg caps) due p book next leases after rows)
    (all : ∀ a ∈ rows, a ∈ cal.allocations) :
    Scheduled caps cal due.b (.pdmWrite v) rows := by
  cases pdmChunk lower placed with
  | short time due _ pay upper =>
    refine ⟨⟨_,.head _,time⟩,?_⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact .inl ⟨time,due,.pdm pay (.inl upper)⟩
  | pair early first one hi time due _ lo =>
    refine ⟨⟨_,.tail _ (.head _),time⟩,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|last
    · exact .inr ⟨by omega,.inr ⟨_,rfl,early,one,first,hi⟩⟩
    obtain rfl := List.mem_singleton.mp last
    exact .inl ⟨time,due,.pdm lo (.inr ⟨_,all _ (.head _),early,hi⟩)⟩

private theorem strobeSchedule {ports : BitVec 4} {p due book next leases after rows}
    (nz : ports ≠ 0) (lower : RwgOp.lower caps (.rwgCommit ports 0 0 0) 19 = some p)
    (placed : Peripheral 0 (.rwg caps) due p book next leases after rows)
    (all : ∀ a ∈ rows, a ∈ cal.allocations) :
    Scheduled caps cal due.b (.rwgCommit ports 0 0 0) rows := by
  obtain ⟨ctx,t,b,eq,_,_,_,pl⟩ := placed
  obtain ⟨_,_,_,_,_,amk⟩ := commit_issue lower
  have no : pdmIssue p = false := by simp [pdmIssue,amk]
  simp only [no,Bool.false_eq_true,↓reduceIte] at pl
  have stamp := congrArg (fun x : CycleExpr => x.b) eq
  rcases Rwg.commit_encoding lower with ⟨plain,nil,m,v,pay,ready⟩|⟨wide,encoded⟩
  · cases pl with
    | split yes => rw [plain] at yes;contradiction
    | direct =>
      have issue : (p.withScratch 6).issue = .amk sbgAddr m v .next := by
        simpa [PeripheralPlan.withScratch,plain] using pay
      rw [issue,nil]
      refine ⟨⟨_,.head _,stamp⟩,?_⟩
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact .inl ⟨stamp,stamp,.strobe rfl nz (.direct ready)⟩
  cases pl with
  | direct none => rw [wide] at none;contradiction
  | split yes pool slots =>
    rw [wide] at yes
    cases yes
    have times := (slots.ready 0 (Nat.le_refl _)).2
    simp only [Scheduling.CycleExpr.eval,eq] at times
    have regs : ∀ j ∈ ([6,8,10,16] : List Reg),
        2 ≤ j.toNat ∧ j.toNat < fixedGprLimit := by decide
    obtain ⟨l,h⟩ := regs _ pool
    refine ⟨⟨_,.tail _ (.head _),stamp⟩,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact .inr ⟨show slots.first.b < due.b by omega,.inl (.load rfl l h)⟩
    obtain rfl := List.mem_singleton.mp ha
    rw [encoded]
    exact .inl ⟨stamp,stamp,.strobe rfl nz (.shared pool ⟨_,all _ (.head _),rfl,stamp⟩)⟩


theorem scheduled {p due book next leases after rows}
    (cmd : Command (.rwg caps) op)
    (lower : RwgOp.lower caps op 19 = some p)
    (placed : Peripheral 0 (.rwg caps) due p book next leases after rows)
    (all : ∀ a ∈ rows, a ∈ cal.allocations) :
    Scheduled caps cal due.b op rows := by
  cases cmd with
  | pdm => exact pdmSchedule lower placed all
  | strobe nz => exact strobeSchedule nz lower placed all

private theorem preparation {idx tone varying due book mid rows}
    (h : Upload 0 cal caps idx tone varying due book mid rows) :
    ∀ a ∈ rows, Preparation a := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := h
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  obtain ⟨step,_,here⟩ := List.mem_flatMap.mp hr
  unfold uploadRows at here
  split at here
  · obtain rfl := List.mem_singleton.mp here
    exact .tone rfl
  rcases List.mem_cons.mp here with rfl|h
  · exact .select idx rfl
  obtain rfl := List.mem_singleton.mp h
  exact .tone rfl

variable {s : Schema} {r : Rig} {cs : Captures s}
  {commits : Std.TreeMap Nat (Packet r s)}
  {ws : List (ProjectedWrite r s (.rwg caps))} {sites : List (CycleExpr × Site (.rwg caps))}
  {varying : CycleExpr → Fin 128 → List CsrAddr} {book leases rows last}

theorem stages_allocated {xs : List (Capture s)} {more}
    (stages : Stages cs key (.rwg caps) xs sites)
    (plan : Allocated 0 cal caps varying book leases (sites ++ more) rows last) :
    ∃ mid before after, rows = before ++ after ∧
      Allocated 0 cal caps varying book leases sites before mid ∧
      Allocated 0 cal caps varying mid leases more after last ∧
      ∀ a ∈ before, Preparation a := by
  induction xs generalizing sites book rows with
  | nil =>
    cases stages
    exact ⟨_,[],rows,rfl,.done,plan,by simp⟩
  | cons x xs ih =>
    cases stages with | more _ _ tail =>
      rw [List.cons_append] at plan
      cases plan with
      | issue rf => cases rf
      | @stage _ _ _ _ _ us _ _ _ _ _ _ h rest =>
        obtain ⟨mid,left,right,rfl,l,r,clean⟩ := ih tail rest
        exact ⟨mid,us ++ left,right,(List.append_assoc ..).symm,.stage h l,r,
          fun a ha => (List.mem_append.mp ha).elim (preparation h a) (clean a)⟩


abbrev RFKey (r : Rig) (s : Schema) (caps : RwgCaps) :=
  Nat × ProjectedWrite r s (.rwg caps)

/-- The key identifies a source write independently of how early its
    operands were prepared. Only issue sites advance the source list. -/
inductive Keyed (cs : Captures s) (commits : Std.TreeMap Nat (Packet r s)) :
    Nat → List (RFKey r s caps) → List (CycleExpr × Site (.rwg caps)) → Prop where
  | nil : Keyed cs commits lo [] []
  | step {w : ProjectedWrite r s (.rwg caps)} (ordered : lo ≤ j)
      (command : Command (.rwg caps) w.timed.payload)
      (encoded : RwgOp.lower caps w.timed.payload 19 = some p.plan)
      (stored : commits[j]? = some p)
      (issue : p.issue = w.issue)
      (upload : Stages cs j (.rwg caps) w.captures pre)
      (tail : Keyed cs commits (j+1) ks rest) :
      Keyed cs commits lo ((j,w)::ks)
        (pre ++ (.fixed j,⟨desired,w.timed.channel,.peripheral w.timed.payload⟩)::rest)

theorem keyed {lo} (link : SiteWrites cs commits lo ws sites)
    (rf : ∀ w ∈ ws, SoundRF caps w) :
    ∃ keys : List (RFKey r s caps), keys.map Prod.snd = ws ∧ Keyed cs commits lo keys sites := by
  induction link with
  | nil => exact ⟨[],rfl,.nil⟩
  | step order enc stored issue _ pre _ ih =>
    obtain ⟨keys,rfl,h⟩ := ih (fun w hw => rf w (.tail _ hw))
    exact ⟨_::keys,rfl,.step order (rf _ (.head _)).1 enc stored issue pre h⟩

variable {keys : List (RFKey r s caps)} {lo : Nat}

def IssuedAt (caps : RwgCaps) (cal : Calendar Work) (k : RFKey r s caps) (a : Allocation) :=
  a.start.b = k.1 ∧ a.due.b = k.1 ∧ Signal caps cal k.1 k.2.timed.payload a

structure Accounts (cal : Calendar Work) (keys : List (RFKey r s caps)) (rows : List Allocation) : Prop where
  issue : ∀ k ∈ keys, ∃ a ∈ rows, IssuedAt caps cal k a
  total : ∀ a ∈ rows, Preparation a ∨ ∃ k ∈ keys, IssuedAt caps cal k a ∨ ∃ v,
    k.2.timed.payload = .pdmWrite v ∧ a.start.b + 1 = k.1 ∧ a.width = 1 ∧ a.due.b = k.1 ∧
      a.payload = .words [.chi pdmAddr (v.extractLsb' 20 12)]

theorem accounts (h : Keyed cs commits lo keys sites)
    (alloc : Allocated 0 cal caps varying book leases sites rows last)
    (all : ∀ a ∈ rows, a ∈ cal.allocations) : Accounts cal keys rows := by
  induction h generalizing book leases rows with
  | nil => cases alloc; constructor <;> simp
  | @step _ key _ _ _ _ _ w _ cmd _ _ _ stages _ ih =>
    obtain ⟨mid,prep,rest,rfl,_,right,setup⟩ := stages_allocated stages alloc
    generalize opEq : w.timed.payload = op at cmd right
    cases right with
    | stage => cases cmd
    | @issue _ _ _ _ _ _ _ part _ after _ _ _ _ lower placed more =>
      simp only [List.forall_mem_append] at all
      have batch := scheduled cmd lower placed all.2.1
      have tail := ih more all.2.2
      constructor
      · intro k hk
        rcases List.mem_cons.mp hk with rfl|mem
        · obtain ⟨x,hx,eq⟩ := batch.here
          refine ⟨x,List.mem_append_right _ (List.mem_append_left _ hx),?_⟩
          unfold IssuedAt; simp only [opEq]
          exact (batch.kind x hx).resolve_right fun z => (Nat.ne_of_lt z.1) eq
        obtain ⟨a,ha,t⟩ := tail.issue k mem
        exact ⟨a,List.mem_append_right _ (List.mem_append_right _ ha),t⟩
      intro a ha
      rcases List.mem_append.mp ha with pre|other
      · exact .inl (setup _ pre)
      rcases List.mem_append.mp other with now|later
      · rcases batch.kind a now with hit|⟨_,clean|chi⟩
        · refine .inr ⟨_,.head _,.inl ?_⟩;unfold IssuedAt;simp only [opEq];exact hit
        · exact .inl clean
        refine .inr ⟨_,.head _,.inr ?_⟩;simp only [opEq];exact chi
      rcases tail.total a later with clean|⟨k,hk,signal⟩
      · exact .inl clean
      exact .inr ⟨k,.tail _ hk,signal⟩


theorem Keyed.bound (h : Keyed cs commits lo keys sites) :
    ∀ k ∈ keys, lo ≤ k.1 := by
  induction h with
  | nil => simp
  | step le _ _ _ _ _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨le,fun k hk => Nat.le_trans (Nat.le_succ_of_le le) (ih _ hk)⟩

theorem Keyed.order (h : Keyed cs commits lo keys sites) :
    keys.Pairwise (fun x y => x.1 < y.1) := by
  induction h with
  | nil => exact .nil
  | step _ _ _ _ _ _ tail ih => exact .cons (fun k hk => tail.bound k hk) ih

theorem Keyed.lookup (h : Keyed cs commits lo keys sites) (k : RFKey r s caps) (mem : k ∈ keys) :
    ∃ p, commits[k.1]? = some p ∧ p.issue = k.2.issue ∧
      RwgOp.lower caps k.2.timed.payload 19 = some p.plan := by
  induction h with
  | nil => contradiction
  | step _ _ enc stored issue _ _ ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,stored,issue,enc⟩
    exact ih later

end Pipeline.RTMQ.Host.Coherent
