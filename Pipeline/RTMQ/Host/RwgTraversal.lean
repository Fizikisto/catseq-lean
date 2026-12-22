import Pipeline.RTMQ.Host.RwgSchedule

open CatSeq Conversion.CatSeqToRTMQ.Host
namespace Pipeline.RTMQ.Host.Coherent
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source BoardSelection IslandScheduler
open CalendarProof

variable {caps : RwgCaps} {cal : Calendar Work} {s : Schema} {r : Rig}
    {keys : List (RFKey r s caps)} {k : RFKey r s caps}
    {items : List (Item s)}

def High (a : Allocation) : Prop := ∃ u, a.payload = .words [.chi pdmAddr u]

theorem Preparation.noHigh {a} (h : Preparation a) : ¬ High a := by
  rintro ⟨u,hu⟩
  cases h with
  | tone eq => rw [eq] at hu; contradiction
  | select _ eq => simp [eq,selectBank] at hu
  | load eq => unfold loadImm at eq;split at eq <;> simp [eq,loadWord] at hu

theorem IssuedAt.noHigh {a} (h : IssuedAt caps cal k a) : ¬ High a := by
  rintro ⟨u,hu⟩
  have signal := h.2.2
  generalize k.2.timed.payload = op at signal
  cases signal with
  | pdm pay => simp [pay] at hu
  | strobe pay => simp [pay] at hu

theorem IssuedAt.exclusive {a} (h : IssuedAt caps cal k a) (prep : Preparation a) : False := by
  have signal := h.2.2
  generalize k.2.timed.payload = op at signal
  cases signal <;> cases prep <;> simp_all [loadImm,loadWord,selectBank] <;> split at * <;> simp_all

def Sorted (items : List (Item s)) :=
  items.Pairwise (fun x y => x.1.start.b < y.1.start.b)

def Ordered (keys : List (RFKey r s caps)) :=
  keys.Pairwise (fun k l => k.1 < l.1)

abbrev allocs (items : List (Item s)) := items.map (fun i => i.1.allocation)

inductive InOrder (cal : Calendar Work) :
    List (RFKey r s caps) → List (Item s) → Prop where
  | nil : InOrder cal [] []
  | setup {x : Item s} (prep : Preparation x.1.allocation)
      (tail : InOrder cal ks rest) : InOrder cal ks (x::rest)
  | pdm {x : Item s} {z : RFKey r s caps} {v : Word} (op : z.2.timed.payload = .pdmWrite v)
      (time : x.1.start.b = z.1) (endAt : x.1.start.b = x.1.context.calibratedIssueCycle.b)
      (low : x.1.payload = .words [.clo pdmAddr (v.extractLsb' 0 20) .next])
      (high : v.extractLsb' 20 12 = 0)
      (tail : InOrder cal ks rest) : InOrder cal (z::ks) (x::rest)
  | pair {x y : Item s} {z : RFKey r s caps} {v : Word} (op : z.2.timed.payload = .pdmWrite v)
      (time : y.1.start.b = z.1) (endAt : y.1.start.b = y.1.context.calibratedIssueCycle.b)
      (adjacent : x.1.start.b + 1 = y.1.start.b) (one : x.1.length = 1) (due : x.1.context.calibratedIssueCycle.b = z.1)
      (high : x.1.payload = .words [.chi pdmAddr (v.extractLsb' 20 12)])
      (low : y.1.payload = .words [.clo pdmAddr (v.extractLsb' 0 20) .next])
      (tail : InOrder cal ks rest) : InOrder cal (z::ks) (x::y::rest)
  | strobe {x : Item s} {z : RFKey r s caps} {ports : BitVec 4}
      (op : z.2.timed.payload = .rwgCommit ports 0 0 0) (nz : ports ≠ 0)
      (time : x.1.start.b = z.1) (endAt : x.1.start.b = x.1.context.calibratedIssueCycle.b)
      (pay : x.1.payload = .words [.amk sbgAddr m src .next])
      (mask : Mask caps cal x.1.start.b (sbgBits ports 0 0) m src)
      (tail : InOrder cal ks rest) : InOrder cal (z::ks) (x::rest)


variable {x y : Item s}

def Pending (cal : Calendar Work) (items : List (Item s)) :=
  ∀ a ∈ cal.allocations, High a → ∀ z ∈ items, a.start.b + 1 = z.1.start.b → a ∈ allocs items

theorem Pending.tail (h : Pending cal (x::items)) (done : ¬High x.1.allocation) :
    Pending cal items := by
  intro a ha hh z hz e
  rcases List.mem_cons.mp (h a ha hh z (.tail _ hz) e) with rfl|mem
  · contradiction
  exact mem

theorem before_head (sorted : Sorted (x::items)) {a : Allocation} (mem : a ∈ allocs (x::items)) :
    x.1.start.b ≤ a.start.b := by
  rcases List.mem_cons.mp mem with rfl|more
  · exact Nat.le_refl _
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp more
  exact Nat.le_of_lt ((List.pairwise_cons.mp sorted).1 z hz)

theorem Pending.tail₂ (h : Pending cal (x::y::items)) (done : ¬High y.1.allocation)
    (adj : x.1.start.b + 1 = y.1.start.b) (sorted : Sorted (y::items)) :
    Pending cal items := by
  intro a ha hh z hz e
  have lt := (List.pairwise_cons.mp sorted).1 z hz
  rcases List.mem_cons.mp (h a ha hh z (.tail _ (.tail _ hz)) e) with rfl|mem
  · change x.1.start.b + 1 = _ at e;omega
  rcases List.mem_cons.mp mem with rfl|more
  · contradiction
  exact more

theorem Accounts.occurs (h : Accounts cal keys (allocs items)) (mem : k ∈ keys) :
    ∃ z ∈ items, IssuedAt caps cal k z.1.allocation := by
  obtain ⟨a,ha,w⟩ := h.issue k mem
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  exact ⟨z,hz,w⟩

theorem Accounts.drop {past : List (Item s)}
    (h : Accounts cal (k::keys) (allocs (past ++ items)))
    (order : Ordered (k::keys)) (left : ∀ x ∈ past, x.1.start.b ≤ k.1)
    (right : ∀ x ∈ items, k.1 < x.1.start.b) : Accounts cal keys (allocs items) := by
  constructor
  · intro t ht
    obtain ⟨z,hz,signal⟩ := h.occurs (.tail _ ht)
    rcases List.mem_append.mp hz with mem|mem
    · have l := left _ mem
      have gt := (List.pairwise_cons.mp order).1 t ht
      have e : z.1.start.b = t.1 := signal.1
      omega
    exact ⟨_,List.mem_map_of_mem mem,signal⟩
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  rcases h.total _ (List.mem_map_of_mem (List.mem_append_right past hz)) with pre|⟨t,ht,e⟩
  · exact .inl pre
  rcases List.mem_cons.mp ht with rfl|more
  · have lt := right _ hz
    rcases e with issue|⟨_,_,eq,_⟩
    · exact False.elim ((Nat.ne_of_lt lt) issue.1.symm)
    change z.1.start.b + 1 = _ at eq
    omega
  exact .inr ⟨_,more,e⟩


private theorem one
    (pending : Pending cal (x::items)) (sorted : Sorted (x::items))
    (signal : IssuedAt caps cal k x.1.allocation) (tail : InOrder cal keys items) :
    InOrder cal (k::keys) (x::items) := by
  obtain ⟨eq,stamp,op⟩ := signal
  change x.1.start.b = k.1 at eq
  generalize e : k.2.timed.payload = o at op
  cases op with
  | strobe pay nz mask =>
    exact .strobe e nz eq (eq.trans stamp.symm) pay (eq.symm ▸ mask) tail
  | pdm pay high =>
    apply InOrder.pdm e eq (eq.trans stamp.symm) pay _ tail
    rcases high with zero|⟨a,ha,prev,chi⟩
    · exact zero
    have mem := pending a ha ⟨_,chi⟩ x (.head _) (prev.trans eq.symm)
    have le := before_head sorted mem
    omega

private theorem two (h : Accounts cal (k::keys) (allocs (x::items)))
    (sorted : Sorted (x::items)) (adj : x.1.start.b + 1 = k.1) :
    ∃ y rest, items = y::rest ∧ IssuedAt caps cal k y.1.allocation := by
  obtain ⟨z,hz,signal⟩ := h.occurs (.head _)
  have same : z.1.start.b = k.1 := signal.1
  rcases List.mem_cons.mp hz with rfl|later
  · omega
  cases items with
  | nil => contradiction
  | cons y rest =>
    have mid := (List.pairwise_cons.mp sorted).1 y (.head _)
    rcases List.mem_cons.mp later with rfl|more
    · exact ⟨_,_,rfl,signal⟩
    have lt := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 z more
    omega

theorem Accounts.aligned {items : List (Item s)} {keys : List (RFKey r s caps)} (h : Accounts cal keys (allocs items)) (order : Ordered keys)
    (sorted : Sorted items) (pending : Pending cal items) : InOrder cal keys items := by

  match items with
  | [] =>
    cases keys with
    | nil => exact .nil
    | cons => obtain ⟨_,mem,_⟩ := h.occurs (.head _); contradiction
  | x::rest =>
    have later := (List.pairwise_cons.mp sorted).2
    have head := (List.pairwise_cons.mp sorted).1
    rcases h.total x.1.allocation (.head _) with prep|⟨k,hk,issued⟩
    · have more : Accounts cal keys (allocs rest) := by
        constructor
        · intro t ht
          obtain ⟨a,ha,v⟩ := h.issue t ht
          rcases List.mem_cons.mp ha with rfl|ha
          · exact False.elim (v.exclusive prep)
          exact ⟨_,ha,v⟩
        exact fun a ha => h.total _ (.tail _ ha)
      exact .setup prep (more.aligned order later (pending.tail prep.noHigh))
    cases keys with
    | nil => contradiction
    | cons j ks =>
      have ord := List.pairwise_cons.mp order
      obtain ⟨u,hu,v⟩ := h.issue j (.head _)
      have le : x.1.start.b ≤ j.1 := Nat.le_trans (before_head sorted hu) (Nat.le_of_eq v.1)
      have jk : j = k := by
        rcases List.mem_cons.mp hk with rfl|mem
        · rfl
        have lt := ord.1 k mem
        rcases issued with hit|⟨_,_,eq,_,_,high⟩
        · have same : x.1.start.b = k.1 := hit.1
          omega
        change x.1.start.b + 1 = _ at eq
        have same : u.start.b = j.1 := v.1
        have eq' : u = x.1.allocation := by
          rcases List.mem_cons.mp hu with done|other
          · exact done
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp other
          change z.1.start.b = _ at same
          have := head _ hz
          omega
        subst u
        exact False.elim (v.noHigh ⟨_,high⟩)
      subst k
      rcases issued with signal|⟨v,op,adj,len,due,high⟩
      · have eq : x.1.start.b = j.1 := signal.1
        have tail := h.drop (past := [x]) (items := rest) order
          (by simpa using le) (fun z hz => eq ▸ head z hz)
        exact one pending sorted signal (tail.aligned ord.2 later (pending.tail signal.noHigh))
      change x.1.start.b + 1 = _ at adj
      obtain ⟨y,rest',rfl,signal⟩ := two h sorted adj
      have pair := List.pairwise_cons.mp later
      have eq : y.1.start.b = j.1 := signal.1
      have tail := h.drop (past := [x,y]) (items := rest') order
        (by simp [le,eq]) (fun z hz => eq ▸ pair.1 z hz)
      apply InOrder.pair op eq (eq.trans signal.2.1.symm) (adj.trans eq.symm) len due high
      · have pay := signal.2.2
        rw [op] at pay
        cases pay with | pdm low => exact low
      exact tail.aligned ord.2 pair.2 (pending.tail₂ signal.noHigh (adj.trans eq.symm) later)
termination_by items.length


variable {cs : Captures s} {commits : Std.TreeMap Nat (Packet r s)}
  {sites : List (CycleExpr × Site (.rwg caps))} {lo : Nat}

private theorem noStage {j key : Nat} {d ch op xs}
    (h : Stages cs j (.rwg caps) xs sites)
    (cmd : Command (.rwg caps) op) :
    (.fixed key,⟨d,ch,.peripheral op⟩) ∉ sites := by
  induction xs generalizing sites with
  | nil => cases h; simp
  | cons x xs ih =>
    cases h with | more _ _ rest =>
      intro mem
      rcases List.mem_cons.mp mem with eq|later
      · cases eq;cases cmd
      exact ih rest later

theorem Keyed.present {j : Nat} {d ch op}
    (h : Keyed cs commits lo keys sites)
    (cmd : Command (.rwg caps) op)
    (mem : (.fixed j,⟨d,ch,.peripheral op⟩) ∈ sites) : ∃ k ∈ keys, k.1 = j := by
  induction h with
  | nil => contradiction
  | step _ _ _ _ _ stages _ ih =>
    rcases List.mem_append.mp mem with pre|main
    · exact False.elim (noStage stages cmd pre)
    rcases List.mem_cons.mp main with eq|tail
    · obtain ⟨a,_⟩ := Prod.mk.inj eq
      exact ⟨_,.head _,(congrArg (fun x : CycleExpr => x.b) a).symm⟩
    obtain ⟨k,hk,same⟩ := ih tail
    exact ⟨k,.tail _ hk,same⟩

theorem Clock.noHigh {b : Binding s} {zero : Int}
    (clock : Clock b zero cal items)
    (balance : Accounts cal keys (allocs items))
    (linked : ∀ j p, commits[j]? = some p → ∃ k ∈ keys, k.1 = j)
    (mem : x ∈ items) (hi : High x.1.allocation) : commits[x.1.start.b]? = none := by
  cases eq : commits[x.1.start.b]? with
  | none => rfl
  | some p =>
    obtain ⟨k,hk,same⟩ := linked _ _ eq
    obtain ⟨z,hz,sig⟩ := balance.occurs hk
    have key : z.1.start.b = x.1.start.b := sig.1.trans same
    have lookup := clock.lookup hz
    rw [key,clock.lookup mem] at lookup
    have e := Option.some.inj lookup
    exact False.elim (sig.noHigh (e ▸ hi))

end Pipeline.RTMQ.Host.Coherent
