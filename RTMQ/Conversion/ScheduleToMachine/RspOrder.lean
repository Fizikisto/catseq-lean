import RTMQ.Conversion.ScheduleToMachine.RspCalendar

namespace RTMQ.Lowering.IslandScheduler.Servo
open RTMQ.Spec RTMQ.IR

/-- Only the coefficient atoms are movable. The selector and literal
    directly preceding a peripheral issue end exactly at its key. -/
def early (x : Allocation) := decide (x.start.b + x.width < x.due.b)

def Ordered (xs : List Allocation) := xs.Pairwise fun x y => x.start.b < y.start.b

variable {ctx : Deadline} {lo hi bound : Nat} {ops : List (List Instr)} {xs : List Allocation}

theorem Atoms.range (h : Atoms ctx lo hi ops xs) :
    lo ≤ hi ∧ Ordered xs ∧ ∀ x ∈ xs,
      x.due = ctx.calibratedIssueCycle ∧ lo ≤ x.start.b ∧ 0 < x.width ∧ x.start.b + x.width ≤ hi := by
  induction h with
  | nil win => exact ⟨win,.nil,by simp⟩
  | @push n _ _ words t edge pos _ ih =>
    obtain ⟨win,ordered,range⟩ := ih
    refine ⟨by omega,List.pairwise_append.mpr ⟨ordered,by simp,?_⟩,?_⟩
    · intro x hx y hy
      obtain rfl := List.mem_singleton.mp hy
      have p := range x hx
      change x.start.b < t.b
      omega
    intro x hx
    rcases List.mem_append.mp hx with a|a
    · obtain ⟨same,low,positive,le⟩ := range x a
      exact ⟨same,low,positive,by omega⟩
    obtain rfl := List.mem_singleton.mp a
    exact ⟨rfl,win,Nat.pos_of_ne_zero pos,edge⟩

theorem Atoms.payload (h : Atoms ctx lo hi ops xs) :
    xs.map (fun x => x.payload) = ops.map Work.words := by
  induction h with
  | nil => rfl
  | push _ _ _ ih => rw [List.map_append,List.map_append,ih]; rfl

theorem Atoms.filtered (h : Atoms ctx lo hi ops xs) (cut : hi < ctx.calibratedIssueCycle.b) :
    xs.filter early = xs ∧ xs.filter (fun x => !early x) = [] := by
  have all (a : Allocation) (mem : a ∈ xs) : early a := by
    obtain ⟨eq,_,_,le⟩ := h.range.2.2 a mem
    simp [early,eq,Nat.lt_of_le_of_lt le cut]
  exact ⟨List.filter_eq_self.mpr all,List.filter_eq_nil_iff.mpr fun x hx => by simp [all x hx]⟩

def Separate (xs : List Allocation) := ∀ a ∈ xs, ∀ b ∈ xs,
  a.start.b < b.start.b → a.start.b + a.width ≤ b.start.b

def Distinct (xs : List Allocation) := (xs.map (·.start.b)).Nodup

def Coeffs (op : RspOp) := (op.lower 19).servoAtoms


variable {fence next : Nat} {op : RspOp} {x y : Allocation}

def Pair (key : Nat) (op : RspOp) (a b : Allocation) :=
  a.payload = .words (trailer (op.lower 19)) ∧
  b.payload = .words [(op.lower 19).issue] ∧
  a.width = (trailer (op.lower 19)).length ∧
  0 < a.width ∧ a.start.b + a.width = key ∧ b.start.b = key ∧ b.due.b = key ∧
  a.due.b = key ∧ b.width = 1

theorem Transaction.shape (h : Transaction fence ctx op xs next) :
    RspWrite op ∧
    (∃ a b, xs.filter (fun x => !early x) = [a,b] ∧ Pair ctx.calibratedIssueCycle.b op a b) ∧
    (xs.filter early).map (·.payload) = (Coeffs op).map Work.words ∧
    Ordered (xs.filter early) ∧ fence ≤ next ∧
    (∀ x ∈ xs.filter early, x.due = ctx.calibratedIssueCycle ∧
      fence ≤ x.start.b ∧ x.start.b < next) ∧
    ((op.lower 19).servoWrites ≠ [] → next = ctx.calibratedIssueCycle.b + 1) := by
  cases h with
  | @ordinary t op allowed plain time =>
    have same : trailer (op.lower 19) = (op.lower 19).prepare ∧
        0 < (op.lower 19).prepare.length ∧ Coeffs op = [] := by
      cases allowed with
      | servo => simp [RspOp.lower,RspOp.servoPlan] at plain
      | _ => exact ⟨rfl,by exact Nat.zero_lt_succ _,rfl⟩
    have plain₁ : early (preload ctx t (op.lower 19).prepare) = false := by
      exact decide_eq_false (Nat.not_lt.mpr (Nat.le_of_eq time.symm))
    have plain₂ : early (issued ctx (op.lower 19).issue) = false := by exact decide_eq_false (Nat.not_lt.mpr (Nat.le_succ _))
    simp only [Inputs,List.filter_cons,plain₁,plain₂,Bool.not_false,Bool.false_eq_true,↓reduceIte,
      List.filter_nil]
    refine ⟨allowed,⟨_,_,rfl,?_⟩,by rw [same.2.2];rfl,.nil,Nat.le_refl _,by simp,fun h => (h plain).elim⟩
    rw [Pair,same.1]
    exact ⟨rfl,rfl,rfl,same.2.1,time,rfl,rfl,rfl,rfl⟩
  | @config i ds us a t h time =>
    have pos : 0 < (trailer (RspOp.servoPlan i a ds)).length := by
      rw [trailer_words];unfold compactWrite;split <;> simp [writeWord]
    have short : t.b < ctx.calibratedIssueCycle.b := by omega
    have plain₁ : early (preload ctx t (trailer (RspOp.servoPlan i a ds))) = false := by
      exact decide_eq_false (Nat.not_lt.mpr (Nat.le_of_eq time.symm))
    have plain₂ : early (issued ctx (RspOp.servoPlan i a ds).issue) = false := by exact decide_eq_false (Nat.not_lt.mpr (Nat.le_succ _))
    obtain ⟨first,other⟩ := h.filtered short
    simp only [List.filter_append,first,other,List.filter_cons,plain₁,plain₂,Bool.not_false,
      Bool.false_eq_true,↓reduceIte,List.filter_nil,List.append_nil,List.nil_append]
    obtain ⟨l,order,range⟩ := h.range
    refine ⟨.servo,⟨_,_,rfl,rfl,rfl,rfl,pos,time,rfl,rfl,rfl,rfl⟩,h.payload,order,by omega,?_,fun _ => trivial⟩
    intro x hx
    obtain ⟨eq,lo,_,hi⟩ := range x hx
    exact ⟨eq,lo,by omega⟩

/-- Coefficients and fixed pairs form two ordered subsequences. A DAC
    transaction can fall between coefficients of the next servo. -/
inductive Streams : Nat → List (CycleExpr × Site .rsp) →
    List Allocation → List Allocation → Prop where
  | nil {fence : Nat} : Streams fence [] [] []
  | step {x y : Allocation} {key : CycleExpr} {op : RspOp} {setup : List Allocation}
      (cmd : RspWrite op)
      (fixed : Pair key.b op x y)
      (payload : setup.map (·.payload) = (Coeffs op).map Work.words)
      (order : Ordered setup) (advance : low ≤ high)
      (range : ∀ z ∈ setup, z.due.b = key.b ∧ low ≤ z.start.b ∧ z.start.b < high)
      (fenced : (op.lower 19).servoWrites ≠ [] → high = key.b + 1)
      (rest : Streams high sites tail more) :
      Streams low ((key,⟨t,ch,.peripheral op⟩)::sites)
        (x::y::tail) (setup ++ more)

variable {sites : List (CycleExpr × Site .rsp)} {as bs : List Allocation}

theorem Transactions.streams (h : Transactions fence sites xs) :
    Streams fence sites (xs.filter (fun a => !early a)) (xs.filter early) := by
  induction h with
  | done => exact .nil
  | step stamp part _ ih =>
    obtain ⟨cmd,⟨a,b,eq,pair⟩,pay,order,advance,range,fenced⟩ := part.shape
    subst_vars
    rw [List.filter_append,List.filter_append,eq]
    exact .step cmd pair pay order advance
      (fun x hx => ⟨congrArg (fun v : CycleExpr => v.b) (range _ hx).1,(range _ hx).2⟩) fenced ih

theorem Streams.coefficients (h : Streams fence sites as bs) :
    Ordered bs ∧ ∀ b ∈ bs, fence ≤ b.start.b := by
  induction h with
  | nil => exact ⟨.nil,by simp⟩
  | step _ _ _ order advance range _ _ ih =>
    refine ⟨List.pairwise_append.mpr ⟨order,ih.1,?_⟩,?_⟩
    · exact fun x hx y hy => Nat.lt_of_lt_of_le (range _ hx).2.2 (ih.2 _ hy)
    intro x hx
    exact (List.mem_append.mp hx).elim (fun ha => (range _ ha).2.1)
      (fun hb => Nat.le_trans advance (ih.2 _ hb))

def Keys (lo : Nat) (sites : List (CycleExpr × Site .rsp)) :=
  (∀ i ∈ sites, lo ≤ i.1.b) ∧ sites.Pairwise fun i j => i.1.b < j.1.b

theorem Streams.issues (h : Streams fence sites as bs)
    (order : Keys lo sites) (uniq : Distinct as) (seq : Separate as) :
    Ordered as ∧ ∀ a ∈ as, ∀ z : Allocation, z.start.b < lo → (∀ x ∈ as, z.start.b ≠ x.start.b) →
      (∀ x ∈ as, x.start.b < z.start.b → x.start.b + x.width ≤ z.start.b) → z.start.b < a.start.b := by
  induction h generalizing lo with
  | nil => exact ⟨.nil,by simp⟩
  | step cmd pair pay sorted adv range fenced rest ih =>
    obtain ⟨_,_,_,pos,adj,key,_,_⟩ := pair
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp order.1
    dsimp only at first
    obtain ⟨lt,keys⟩ := List.pairwise_cons.mp order.2
    simp only [Distinct,List.map_cons,List.nodup_cons] at uniq
    obtain ⟨ne,ne',unique⟩ := uniq
    dsimp only at lt
    have sub := ih ⟨lt,keys⟩ unique (fun x hx y hy => seq _ (.tail _ (.tail _ hx)) _ (.tail _ (.tail _ hy)))
    constructor
    · apply List.pairwise_cons.mpr
      have after := fun a ha => sub.2 a ha _ (Nat.lt_succ_of_le (Nat.le_of_eq key))
        (fun u hu eq => ne' (List.mem_map.mpr ⟨_,hu,eq.symm⟩))
        (fun u hu => seq u (.tail _ (.tail _ hu)) _ (.tail _ (.head _)))
      refine ⟨?_,.cons after sub.1⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|later
      · omega
      have := after _ later
      omega
    intro a ha z below unique disjoint
    have bound := disjoint _ (.head _)
    have less := unique _ (.head _)
    rcases List.mem_cons.mp ha with rfl|later
    · omega
    rcases List.mem_cons.mp later with rfl|later
    · omega
    exact sub.2 _ later z (by omega)
      (fun a ha => unique _ (.tail _ (.tail _ ha)))
      (fun a ha => disjoint _ (.tail _ (.tail _ ha)))

theorem Transactions.chronological (h : Transactions fence sites xs) (order : Keys lo sites)
    (perm : as.Perm xs) (clock : Ordered as) (separate : Separate as) :
    Streams fence sites (as.filter fun a => !early a) (as.filter early) := by
  have h₁ := h.streams
  have fixed := perm.filter (fun x => !early x)
  have sorted := List.Pairwise.filter (fun x => !early x) clock
  have uniq : Distinct (xs.filter fun x => !early x) := by
    apply (fixed.map _).nodup
    apply List.Pairwise.imp (R := fun i j : Nat => i < j) (fun h => Nat.ne_of_lt h)
    rwa [List.pairwise_map]
  have sep : Separate (xs.filter fun x => !early x) := by
    intro x hx y hy
    exact separate _ (perm.mem_iff.mpr (List.mem_filter.mp hx).1) _
      (perm.mem_iff.mpr (List.mem_filter.mp hy).1)
  have one : as.filter (fun x => !early x) = xs.filter (fun x => !early x) :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ lt gt => False.elim (Nat.lt_asymm lt gt))
      sorted (h₁.issues order uniq sep).1 fixed
  have two : as.filter early = xs.filter early :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ lt gt => False.elim (Nat.lt_asymm lt gt))
      (List.Pairwise.filter _ clock) h₁.coefficients.1 (perm.filter early)
  rwa [one,two]

end RTMQ.Lowering.IslandScheduler.Servo
