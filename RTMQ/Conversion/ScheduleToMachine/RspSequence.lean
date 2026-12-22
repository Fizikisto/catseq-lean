import RTMQ.Conversion.ScheduleToMachine.RspOrder

namespace RTMQ.Lowering.IslandScheduler.Servo
open RTMQ.Spec RTMQ.IR
abbrev Sites := List (CycleExpr × Site .rsp)

inductive Passive : RspOp → Prop where
  | dac : Passive (.dacInp i v)
  | adc : Passive (.extAdc v)
  | dds : Passive (.extDds v)

inductive Pairs : Sites → List Allocation → Prop where
  | nil : Pairs [] []
  | step {key : CycleExpr} {op : RspOp} (shape : Pair key.b op a b)
      (tail : Pairs sites rest) :
    Pairs ((key,⟨t,ch,.peripheral op⟩)::sites) (a::b::rest)

/-- Settings already issued for the next servo command. A DAC or a flag
    write between settings preserves the in-flight selector. -/
inductive Loaded where
  | idle
  | fields (i : Fin 2) (ds : List DspSetting) (d : DspSetting)

def Loaded.owner : Loaded → Option CsrAddr
  | .idle => none
  | .fields _ _ d => some (rspSelector d.reg.addr)

def Loaded.writes : Loaded → List DspSetting
  | .idle => []
  | .fields _ ds d => ds ++ [d]

def Loaded.accepts (i : Fin 2) : Loaded → Prop
  | .idle => True
  | .fields j .. => i = j

inductive Pending : Loaded → Sites → List Allocation → Prop where
  | done : Pending .idle [] []
  | skip (passive : Passive op) (tail : Pending q sites xs) :
      Pending q ((key,⟨t,ch,.peripheral op⟩)::sites) xs
  | fields {q : Loaded} {key : CycleExpr} {xs : List Allocation}
      (same : q.accepts i)
      (words : xs.map (·.payload) = (servoAtoms i q.owner ds).map Work.words)
      (early : ∀ x ∈ xs, x.start.b ≤ key.b)
      (later : ∀ y ∈ ys, key.b < y.start.b)
      (tail : Pending .idle sites ys) :
      Pending q ((key,⟨t,ch,.peripheral (.servo i a (q.writes ++ ds))⟩)::sites) (xs ++ ys)

variable {sites : Sites} {xs ys : List Allocation} {q : Loaded}

theorem Streams.split {fence} (h : Streams fence sites xs ys) :
    Pairs sites xs ∧ Pending .idle sites ys := by
  induction h with
  | nil => exact ⟨.nil,.done⟩
  | @step lo hi sites tail more t ch x y key op setup cmd pair payload order _ range fence rest ih =>
    refine ⟨.step pair ih.1,?_⟩
    cases cmd with
    | servo =>
      have endAt := fence (by simp [RspOp.lower,RspOp.servoPlan])
      apply Pending.fields (q := .idle) (ds := _) (xs := setup) trivial payload _ _ ih.2
      · intro z hz
        have a := (range z hz).2.2
        omega
      intro z hz
      have := rest.coefficients.2 z hz
      omega
    | _ =>
      change setup.map _ = [] at payload
      have eq := List.map_eq_nil_iff.mp payload
      subst setup
      first | exact .skip .dac ih.2 | exact .skip .adc ih.2 | exact .skip .dds ih.2


inductive First : Sites → Fin 2 → List DspSetting → Prop where
  | skip {sites : Sites} (passive : Passive op) (tail : First sites i ds) :
      First ((key,⟨t,ch,.peripheral op⟩)::sites) i ds
  | servo {sites : Sites} : First ((key,⟨t,ch,.peripheral (.servo i a ds)⟩)::sites) i ds

theorem Pending.next {z : Allocation} (h : Pending q sites (z::xs))
    (before : ∀ k ∈ sites, z.start.b < k.1.b) :
    ∃ i d ds, q.accepts i ∧ First sites i (q.writes ++ d::ds) ∧
      z.payload = .words (servoAtoms i q.owner [d]).flatten ∧
      Pending (.fields i q.writes d) sites xs := by
  generalize eq : z::xs = rows at h
  induction h generalizing z xs with
  | done => contradiction
  | skip passive _ ih =>
    obtain ⟨i,d,ds,ok,first,payload,rest⟩ := ih (fun j hj => before _ (.tail _ hj)) eq
    exact ⟨_,_,_,ok,.skip passive first,payload,.skip passive rest⟩
  | @fields i ds ys sites t ch a q key us same words early later tail _ =>
    cases us with
    | nil =>
      simp only [List.nil_append] at eq
      subst ys
      exact False.elim (Nat.lt_asymm (later _ (.head _)) (before _ (.head _)))
    | cons u us =>
      rw [List.cons_append] at eq
      cases eq
      cases ds with
      | nil => simp [servoAtoms] at words
      | cons d ds =>
        rw [List.map_cons,servoAtoms,List.map_cons] at words
        obtain ⟨word,rest⟩ := List.cons.inj words
        refine ⟨i,d,ds,same,.servo,?_,?_⟩
        · rw [word]; simp [servoAtoms]
        have next := Pending.fields (q := .fields i q.writes d) (key := key)
          (xs := us) (i := i) (ds := ds) (a := a) (t := t) (ch := ch) rfl rest
          (fun v hv => early _ (.tail _ hv)) later tail
        simpa [Loaded.writes] using next


inductive Finish : Loaded → RspOp → Loaded → Prop where
  | plain (ok : Passive op) : Finish l op l
  | servo {l : Loaded} (same : l.accepts i) : Finish l (.servo i a l.writes) .idle

theorem Pending.commit {key : CycleExpr} {t ch op}
    (h : Pending q ((key,⟨t,ch,.peripheral op⟩)::sites) xs)
    (future : ∀ z ∈ xs, key.b < z.start.b) :
    ∃ l, Finish q op l ∧ Pending l sites xs := by
  cases h with
  | skip pass rest => exact ⟨_,.plain pass,rest⟩
  | @fields i ds ys _ _ _ a _ _ us same words early later tail =>
    cases us with
    | nil =>
      cases ds with
      | cons => simp [servoAtoms] at words
      | nil => rw [List.append_nil];exact ⟨_,.servo same,tail⟩
    | cons z zs =>
      exact False.elim (Nat.not_lt.mpr (early z (.head _)) (future z (.head _)))

def movable (xs : List Allocation) := xs.filter early
def anchors (xs : List Allocation) := xs.filter fun a => !early a

variable {z : Allocation} {op : RspOp} {key : CycleExpr} {t : CycleExpr} {ch : Nat}

theorem Pairs.bound (h : Pairs sites (anchors (z::xs)))
    (sorted : Ordered (z::xs)) (config : early z) (keys : Keys 0 sites) :
    ∀ k ∈ sites, z.start.b < k.1.b := by
  simp only [anchors,List.filter_cons,config,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
  generalize eq : List.filter (fun a => !early a) xs = rows at h
  cases sites with
  | nil => simp
  | cons site more =>
    cases h with
    | @step x y _ _ _ _ _ _ shape rest =>
      obtain ⟨_,_,_,pos,adj,_⟩ := shape
      have front := (List.pairwise_cons.mp sorted).1
      have hx : x ∈ xs := (List.mem_filter.mp (show x ∈ xs.filter (fun a => !early a) by rw [eq];simp)).1
      have first := Nat.lt_trans (front x hx) (Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right pos) adj)
      exact List.forall_mem_cons.mpr ⟨first,fun k hk =>
        Nat.lt_trans first ((List.pairwise_cons.mp keys.2).1 _ hk)⟩


private theorem leading {y : Allocation}
    (sorted : Ordered (z::xs)) (sep : Separate (z::xs))
    (mem : y ∈ xs) (edge : z.start.b + z.width = y.start.b) :
    ∃ rest, xs = y::rest := by
  cases xs with
  | nil => contradiction
  | cons x tail =>
    rcases List.mem_cons.mp mem with rfl|ht
    · exact ⟨_,rfl⟩
    obtain ⟨first,more⟩ := List.pairwise_cons.mp sorted
    have bound := sep z (.head _) x (.tail _ (.head _)) (first _ (.head _))
    have gt := (List.pairwise_cons.mp more).1 y ht
    omega

theorem Pairs.next (h : Pairs sites (anchors (z::xs)))
    (sorted : Ordered (z::xs)) (sep : Separate (z::xs)) (commit : early z = false) :
    ∃ (key : CycleExpr) (t : CycleExpr) (ch : Nat) (op : RspOp) (more : Sites)
        (y : Allocation) (rest : List Allocation),
      sites = (key,⟨t,ch,.peripheral op⟩)::more ∧ xs = y::rest ∧ early y = false ∧
      Pair key.b op z y ∧ Pairs more (anchors rest) := by
  simp only [anchors,List.filter_cons,commit,Bool.not_false,↓reduceIte] at h
  generalize eq : List.filter (fun a => !early a) xs = rows at h
  cases h with
  | @step _ y more tail t ch key op shape rest =>
    have mem := List.mem_filter.mp (show y ∈ xs.filter (fun a => !early a) by rw [eq];simp)
    have en : early y = false := by simpa using mem.2
    have ⟨_,_,_,_,adj,endAt,_⟩ := shape
    obtain ⟨us,rfl⟩ := leading sorted sep mem.1 (adj.trans endAt.symm)
    simp only [List.filter_cons,en,Bool.not_false,↓reduceIte,List.cons.injEq,true_and] at eq
    subst tail
    exact ⟨_,_,_,_,_,_,_,rfl,rfl,en,shape,rest⟩

inductive Sequence : Loaded → Sites → List Allocation → Prop where
  | done : Sequence .idle [] []
  | field {l : Loaded} {ss : Sites} (ok : l.accepts i) (next : First ss i (l.writes ++ d::ds))
      (pay : a.payload = .words (servoAtoms i l.owner [d]).flatten)
      (tail : Sequence (.fields i l.writes d) ss rows) :
      Sequence l ss (a::rows)
  | issue {key : CycleExpr} {op : RspOp} (pair : Pair key.b op a b) (done : Finish l op l')
      (tail : Sequence l' rest rows) :
      Sequence l ((key,⟨time,channel,.peripheral op⟩)::rest) (a::b::rows)


theorem interleave {rows : List Allocation} {l : Loaded} {ss : Sites}
    (sorted : Ordered rows) (sep : Separate rows)
    (ordered : Keys 0 ss) (fixed : Pairs ss (anchors rows)) (pending : Pending l ss (movable rows)) :
    Sequence l ss rows := by
  match rows with
  | [] =>
    cases ss with
    | nil => cases pending;exact .done
    | cons => cases fixed
  | z::us =>
    have later := (List.pairwise_cons.mp sorted).2
    have sub : Separate us := fun x hx y hy => sep _ (.tail _ hx) _ (.tail _ hy)
    cases dec : early z with
    | true =>
      have bound := fixed.bound sorted dec ordered
      simp only [anchors,movable,List.filter_cons,dec,Bool.not_true,Bool.false_eq_true,
        ↓reduceIte] at fixed pending
      obtain ⟨i,d,ds,ok,first,pay,next⟩ := pending.next bound
      exact .field ok first pay (interleave later sub ordered fixed next)
    | false =>
      obtain ⟨key,t,ch,op,more,y,rest,rfl,rfl,en,pair,tail⟩ := fixed.next sorted sep dec
      simp only [movable,List.filter_cons,dec,en,Bool.false_eq_true,↓reduceIte] at pending
      have first := (List.pairwise_cons.mp later).1
      have endAt : y.start.b = key.b := pair.2.2.2.2.2.1
      obtain ⟨out,done,next⟩ := pending.commit (by
        intro a ha
        rw [← endAt]
        exact first _ (List.mem_filter.mp ha).1)
      have sub' : Separate rest := fun x hx y hy => sub _ (.tail _ hx) _ (.tail _ hy)
      have order : Keys 0 more :=
        ⟨fun _ _ => Nat.zero_le _,(List.pairwise_cons.mp ordered.2).2⟩
      exact .issue pair done (interleave (List.pairwise_cons.mp later).2 sub' order tail next)
termination_by rows.length

end RTMQ.Lowering.IslandScheduler.Servo
