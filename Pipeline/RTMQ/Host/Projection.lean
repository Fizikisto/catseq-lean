import Conversion.CatSeqToRTMQ.Host.Island
import Conversion.CatSeqToRTMQ.Observation.Epoch

/-! Relate the independent source pins to the merged, zero-delay Master
writes. The relation uses neither a generated instruction nor an origin. -/
namespace CatSeq.Source.Mono
open RTMQ.IR RTMQ.Spec Template Observation

variable {s : Schema}
abbrev Pin := PinCommand rack
abbrev Wire (s : Schema) := ProjectedWrite rack s .master
abbrev Physical (s : Schema) := Device.Row (Time s) (Wire s) .master
abbrev Action (s : Schema) (E : Type := UserOp rack {schema := s}) := Event rack {schema := s} E × Duration

inductive Lines {E : Type} : List (Action s E) → List Pin → Prop
  | nil : Lines [] []
  | stamp {label t} {es : List (Action s E)} {cs} (rest : Lines es cs) :
      Lines ((.stamp label,t)::es) cs
  | pin {pin : Fin 32} {t level} {es : List (Action s E)} {cs} (rest : Lines es cs) :
      Lines ((.edge (.master 0 rfl pin) level,t)::es)
        (⟨t,.master 0 rfl pin,level⟩::cs)

def Hit (cs : List Pin) (bit : Fin 32) (t : Int) (level : Bool) :=
  (⟨⟨t⟩,.master 0 rfl bit,level⟩ : Pin) ∈ cs

def Clean (m v : Word) := m ≠ 0 ∧ ∀ i : Fin 32, v[i] = true → m[i] = true

private def Plain (x : Physical s) :=
  x.timed.delay = 0 ∧
    (∀ w ∈ x.attachments, w.captures = [] ∧ w.call = none) ∧
    ∃ m v, x.timed.payload = .peripheral (.ttlWrite m v) ∧ Clean m v

theorem clean_union {m v p w : Word} (ne : m ≠ 0) :
    Clean (m ||| p) ((v &&& m) ||| (w &&& p)) := by
  constructor
  · intro h
    apply ne
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have test := congrArg (fun z => BitVec.getLsbD z i) h
    simp at test
    simp [test.1]
  · intro i
    simp
    grind

private theorem joined {x y z : Physical s}
    (h : Device.Joined (r := rack) 0 (physicalClock s) x y z)
    (px : Plain x) (py : Plain y) : Plain z := by
  obtain ⟨dx,ax,m,v,hx,clean⟩ := px
  obtain ⟨dy,ay,p,w,hy,_⟩ := py
  cases h with
  | @commit a b op _ _ _ _ pa pb _ merge =>
    rw [hx] at pa
    rw [hy] at pb
    cases pa
    cases pb
    change (if m &&& p == 0 then Except.ok (ε := String)
      (MasterOp.ttlWrite (m ||| p) ((v &&& m) ||| (w &&& p))) else .error "same-cycle pin collision") = .ok op at merge
    split at merge <;> try contradiction
    cases merge
    exact ⟨by simp [Device.combine,TimedOp.withPayload,TimedOp.releaseOwner,dx,dy],
      fun w hw => (List.mem_append.mp hw).elim (ax w) (ay w),_,_,rfl,clean_union clean.1⟩

private theorem plain_groups {xs ys : List (Physical s)}
    (h : Device.Grouping (r := rack) 0 (physicalClock s) xs ys)
    (plain : ∀ x ∈ xs, Plain x) : ∀ y ∈ ys, Plain y := by
  induction h with
  | start perm => exact fun _ hy => plain _ (perm.mem_iff.mp hy)
  | join l r _ merge ih =>
    simp only [List.forall_mem_append,List.forall_mem_cons] at ih ⊢
    exact ⟨ih.1,joined merge ih.2.1 ih.2.2.1,ih.2.2.2⟩

private theorem mask_set (pin : Fin 32) : ((1 : Word) <<< pin.val ||| 0) ≠ 0 := by
  obtain ⟨m,v,eq,h,_⟩ := master_write (r := rack) 0 rfl pin pin true 0
  change MasterOp.ttlWrite ((1 : Word) <<< pin.val ||| 0) _ = .ttlWrite m v at eq
  cases eq
  intro zero
  rw [zero] at h
  simp at h

private theorem plain_one {entry : BoardCarry rack s} {state next : BoardSelection.State rack s}
    {pin : Fin 32} {level : Bool} {t : Time s} {site : Nat} {xs}
    (step : BoardSelection.Step (r := rack) 0 entry state rest
      ((.edge (.master 0 rfl pin) level,t),site) next xs) :
    ∀ x ∈ xs, Plain (toRow (k := .master) x) := by
  cases step with
  | away other => exact False.elim (other rfl)
  | device _ _ _ _ emitted =>
    have emitted := emitted.resolve_right fun h => by obtain ⟨_,⟨_,eq,_⟩,_⟩ := h; contradiction
    obtain ⟨_,rfl⟩ := emitted.ttl
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    let m : Word := 1 <<< pin.val ||| 0
    refine ⟨rfl,?_,m,if level then m else 0,rfl,mask_set pin,?_⟩
    · simp [toRow,BoardSelection.drive]
    intro i
    cases level <;> simp

abbrev readAt (b : Binding s) (x : UserEvent rack {schema := s} × Time s) : Action s :=
  (x.1,x.2.eval b)

private theorem selected_all {entry : BoardCarry rack s} {state last : BoardSelection.State rack s}
    {inputs : List (BoardSelection.Input rack s)} {xs} (b : Binding s)
    (run : BoardSelection.Run (r := rack) 0 entry state inputs last xs) {cs}
    (src : Lines (inputs.map fun z => readAt b z.1) cs) :
    (∀ x ∈ xs, Plain (toRow (k := .master) x)) ∧
    ∀ bit t v, (t,v) ∈ xs.flatMap (pinHistory b bit rfl) ↔ Hit cs bit t v := by
  induction run generalizing cs with
  | done => cases src; simp [Hit]
  | @next state es input mid here exit later one rest ih =>
    obtain ⟨⟨act,dt⟩,idx⟩ := input
    simp only [List.map_cons,readAt] at src
    cases src with
    | stamp h =>
      cases one
      exact ih h
    | @pin p _ level _ cs h =>
      obtain ⟨plain,same⟩ := ih h
      refine ⟨List.forall_mem_append.mpr ⟨plain_one one,plain⟩,?_⟩
      intro bit t v
      have he := one.master rfl b bit
      rw [List.flatMap_append,List.mem_append,he,same]
      change ((t,v) ∈ (if bit = p then [((dt.eval b).cycles - 0 - 0,level)] else []) ∨ _) ↔ _
      by_cases eq : bit = p
      · subst bit
        simp [Hit,TtlOut.master,show (⟨t⟩ : Duration) = dt.eval b ↔ t = (dt.eval b).cycles by cases dt.eval b; simp]
      · simp [eq,Hit,TtlOut.master]

private def Normal (x : Wire s) :=
  x.timed.delay = 0 ∧ x.captures = [] ∧ x.call = none ∧
    ∃ m v, x.timed.payload = MasterOp.ttlWrite m v ∧ Clean m v

private theorem normal {xs : List (Physical s)} {ws : List (Wire s)}
    (all : ∀ x ∈ xs, Plain x) (col : Collected xs ws) :
    ∀ w ∈ ws, Normal w := by
  intro w hw
  have mem := List.mem_map_of_mem (f := fun w : Wire s =>
    ((toRow w).timed,w.captures,w.pdmMask,w.parked,w.call)) hw
  rw [col] at mem
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
  simp only [Prod.mk.injEq] at eq
  obtain ⟨d,att,m,v,pay,clean⟩ := all x hx
  rw [eq.1] at d pay
  have noCap : x.attachments.flatMap (·.captures) = [] := by
    simp only [List.flatMap_eq_nil_iff]
    exact fun y hy => (att y hy).1
  exact ⟨d,eq.2.1.symm.trans noCap,
    eq.2.2.2.2.symm.trans (att _ (List.head_mem x.present)).2,
    m,v,IslandOp.peripheral.inj pay,clean⟩

private theorem raw_effects {entry exit : BoardCarry rack s} {t : UserTrace rack {schema := s} (Time s)}
    {ws : List (Wire s)} {b : Binding s} {cs : List Pin}
    (src : Lines (t.eval b).events cs) (h : BoardProjection (r := rack) 0 t entry ws exit) :
    (∀ w ∈ ws, Normal w) ∧
    ∀ bit u v, (u,v) ∈ ws.flatMap (pinHistory b bit rfl) ↔ Hit cs bit u v := by
  have inputs :
      Lines (t.events.zipIdx.map fun z => readAt b z.1) cs := by
    have unzip {α : Type} (xs : List α) (n : Nat) : (xs.zipIdx n).map Prod.fst = xs := by
      induction xs generalizing n with
      | nil => rfl
      | cons a xs ih => simp [List.zipIdx_cons,ih]
    rw [show (fun z : (UserEvent rack {schema := s} × Time s) × Nat => readAt b z.1) =
        readAt b ∘ Prod.fst from rfl, ← List.map_map,unzip]
    exact src
  constructor
  · obtain ⟨raw,logical,res,⟨_,run⟩,_,_,collected,_⟩ := h
    have all := (selected_all b run inputs).1
    refine normal (plain_groups res.masterGroups.1 ?_) collected
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact all w hw
  · intro bit u v
    obtain ⟨raw,last,run,perm⟩ := h.master rfl b bit
    exact perm.mem_iff.trans ((selected_all b run inputs).2 bit u v)

def Hits (es : List Edit) (i : Fin 32) (t : Int) (v : Bool) :=
  ∃ e ∈ es, e.offset = t ∧ e.mask[i] = true ∧ e.value[i] = v

def Chronological (es : List Edit) := es.Pairwise (fun x y => x.offset < y.offset)

private def Reflects (b : Binding s) (x : Wire s) (e : Edit) :=
  (x.issue.eval b).cycles = e.offset ∧ (x.desired.eval b).cycles = e.offset ∧
  x.timed.payload = MasterOp.ttlWrite e.mask e.value ∧ x.captures = [] ∧ x.call = none

private theorem reflected {ws : List (Wire s)} (b : Binding s)
    (all : ∀ w ∈ ws, Normal w) (order : ws.Pairwise (Earlier b)) :
    ∃ es, Rows (Reflects b) ws es ∧ Chronological es ∧ (∀ e ∈ es, Clean e.mask e.value) ∧
      ∀ bit u v, (u,v) ∈ ws.flatMap (pinHistory b bit rfl) ↔ Hits es bit u v := by
  induction ws with
  | nil => exact ⟨[],.nil,.nil,by simp,by simp [Hits]⟩
  | cons w ws ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp all
    obtain ⟨d,cap,call,m,v,pay,clean⟩ := h
    obtain ⟨lt,next⟩ := List.pairwise_cons.mp order
    obtain ⟨es,rs,chrono,cleans,seen⟩ := ih rest next
    let e : Edit := ⟨(w.issue.eval b).cycles,m,v⟩
    have desired : (w.desired.eval b).cycles = e.offset := by
      simp only [e,ProjectedWrite.issue,ProjectedWrite.desired,TimedOp.symbolic,d,
        Time.eval_sub,Time.eval_fixed]
      exact (Int.sub_zero _).symm
    refine ⟨e::es,.cons ⟨rfl,desired,pay,cap,call⟩ rs,List.pairwise_cons.mpr ⟨?_,chrono⟩,
      List.forall_mem_cons.mpr ⟨clean,cleans⟩,?_⟩
    · clear ih rest next chrono cleans seen all order
      induction rs with
      | nil => simp
      | @cons p x ps xs h _ ih =>
        obtain ⟨first,tail⟩ := List.forall_mem_cons.mp lt
        exact List.forall_mem_cons.mpr ⟨h.1 ▸ first,ih tail⟩
    intro bit u level
    rw [List.flatMap_cons,List.mem_append,seen]
    have head : pinHistory b bit rfl w =
        if m[bit] then [(e.offset,v[bit])] else [] := by
      simp only [pinHistory,pinEdit,toRow,TimedOp.withPayload,pay,cast_eq]
      rfl
    rw [head]
    have cons : Hits (e::es) bit u level ↔
        (e.offset = u ∧ m[bit] = true ∧ v[bit] = level) ∨ Hits es bit u level := by
      unfold Hits
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]; rfl
    rw [cons]
    cases h : m[bit.val] <;> simp <;> grind

private theorem nonempty {m : Word} (ne : m ≠ 0) : ∃ bit : Fin 32, m[bit] = true := by
  apply Classical.byContradiction
  intro hn
  apply ne
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have no : m[i] ≠ true := fun eq => hn ⟨⟨i,hi⟩,eq⟩
  rw [BitVec.getLsbD_eq_getElem hi]
  simpa using no

private theorem first {e : Edit} {es : List Edit} (order : Chronological (e::es))
    {i t v} (hit : Hits (e::es) i t v) :
    e.offset ≤ t ∧ (e.offset = t → e.mask[i] = true ∧ e.value[i] = v) := by
  obtain ⟨x,hx,rfl,bits⟩ := hit
  rcases List.mem_cons.mp hx with rfl|hx
  · exact ⟨Int.le_refl _,fun _ => bits⟩
  · have := (List.pairwise_cons.mp order).1 x hx
    exact ⟨by omega,by omega⟩

private theorem hit_head {e : Edit} {es} {i : Fin 32} (h : e.mask[i] = true) :
    Hits (e::es) i e.offset e.value[i] :=
  ⟨e,by simp,rfl,h,rfl⟩

private theorem first_eq {e f : Edit} {es fs}
    (x : Chronological (e::es)) (y : Chronological (f::fs))
    (ex : Clean e.mask e.value) (fy : Clean f.mask f.value)
    (same : ∀ i t v, Hits (e::es) i t v ↔ Hits (f::fs) i t v) : e = f := by
  obtain ⟨i,hi⟩ := nonempty ex.1
  obtain ⟨j,hj⟩ := nonempty fy.1
  have t := Int.le_antisymm (first x ((same _ _ _).mpr (hit_head hj))).1
    (first y ((same _ _ _).mp (hit_head hi))).1
  have bit (k : Fin 32) : e.mask[k] = f.mask[k] ∧ e.value[k] = f.value[k] := by
    have a := fun (h : e.mask[k] = true) => (first y ((same _ _ _).mp (hit_head h))).2 t.symm
    have b := fun (h : f.mask[k] = true) => (first x ((same _ _ _).mpr (hit_head h))).2 t
    have l := ex.2 k
    have r := fy.2 k
    generalize e.mask[k] = a1, f.mask[k] = a2, e.value[k] = b1, f.value[k] = b2 at a b l r ⊢
    cases a1 <;> cases a2 <;> simp at a b l r ⊢
    · rw [l,r]
    · exact a.symm
  have mask := BitVec.eq_of_getElem_eq (x := e.mask) (y := f.mask) (fun k hk => (bit ⟨k,hk⟩).1)
  have val := BitVec.eq_of_getElem_eq (x := e.value) (y := f.value) (fun k hk => (bit ⟨k,hk⟩).2)
  cases e; cases f
  exact congr (congr (congrArg Edit.mk t) mask) val

private theorem drop {e : Edit} {es fs}
    (x : Chronological (e::es))
    (same : ∀ i t v, Hits (e::es) i t v → Hits (e::fs) i t v) :
    ∀ i t v, Hits es i t v → Hits fs i t v := by
  rintro i t v ⟨y,hy,rfl,h⟩
  obtain ⟨z,hz,eq,k⟩ := same i y.offset v ⟨y,List.mem_cons_of_mem _ hy,rfl,h⟩
  rcases List.mem_cons.mp hz with rfl|hz
  · have := (List.pairwise_cons.mp x).1 y hy
    omega
  exact ⟨z,hz,eq,k⟩

theorem unique {es fs : List Edit} (x : Chronological es) (y : Chronological fs)
    (ex : ∀ e ∈ es, Clean e.mask e.value) (fy : ∀ f ∈ fs, Clean f.mask f.value)
    (same : ∀ i t v, Hits es i t v ↔ Hits fs i t v) : es = fs := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      obtain ⟨j,hj⟩ := nonempty (fy f (by simp)).1
      obtain ⟨_,h,_⟩ := (same _ _ _).mpr (hit_head hj)
      contradiction
  | cons e es ih =>
    obtain ⟨hx,ex⟩ := List.forall_mem_cons.mp ex
    cases fs with
    | nil =>
      obtain ⟨i,hi⟩ := nonempty hx.1
      obtain ⟨_,h,_⟩ := (same _ _ _).mp (hit_head hi)
      contradiction
    | cons f fs =>
      obtain ⟨hy,fys⟩ := List.forall_mem_cons.mp fy
      obtain rfl := first_eq x y hx hy same
      exact congrArg (e::·) (ih (List.pairwise_cons.mp x).2 (List.pairwise_cons.mp y).2 ex fys
        (fun i t v => ⟨drop x (fun i t v => (same i t v).mp) i t v,
          drop y (fun i t v => (same i t v).mpr) i t v⟩))

/-- Source support is stated only with pin edits on the signed timeline.
No grouping, mask or order is supplied by a generated program. -/
structure Describes (cs : List Pin) (es : List Edit) : Prop where
  order : Chronological es
  valid : ∀ e ∈ es, Clean e.mask e.value ∧ e.small
  pins : ∀ i t v, Hits es i t v ↔ Hit cs i t v

theorem projected {entry exit : BoardCarry rack s} {t : UserTrace rack {schema := s} (Time s)}
    {ws : List (Wire s)} {b : Binding s} {cs es}
    (src : Lines (t.eval b).events cs) (desc : Describes cs es)
    (h : BoardProjection (r := rack) 0 t entry ws exit) (ordered : ws.Pairwise (Earlier b)) :
    Rows (Raw b) ws es := by
  obtain ⟨all,pins⟩ := raw_effects src h
  obtain ⟨xs,rows,order,clean,same⟩ := reflected b all ordered
  have eq := unique order desc.order clean (fun e he => (desc.valid e he).1)
    (fun i u v => (same i u v).symm.trans ((pins i u v).trans (desc.pins i u v).symm))
  subst xs
  have small := fun e he => (desc.valid e he).2
  clear desc same pins h all order clean ordered
  induction rows with
  | nil => exact .nil
  | cons head _ ih =>
    obtain ⟨x,y,v,w,c⟩ := head
    exact .cons ⟨x,y,v,w,c,small _ (by simp)⟩ (ih (List.forall_mem_cons.mp small).2)

private theorem shifts {b : Binding s}
    {events : List (UserEvent rack {schema := s} × Time s)} {cs}
    (src : Lines (events.map (readAt b)) cs) {acc final}
    (h : events.foldlM rollStep acc = .ok final) :
    final.map (fun t => (t.eval b).cycles) =
      (cs.map fun e => -e.time.cycles).reverse ++ acc.map (fun t => (t.eval b).cycles) := by
  induction events generalizing cs acc with
  | nil => cases src; cases h; simp
  | cons e es ih =>
    obtain ⟨ev,t⟩ := e
    simp only [List.map_cons,readAt] at src
    rw [List.foldlM_cons] at h
    obtain ⟨mid,step,rest⟩ := Block.bind_ok h
    cases src with
    | stamp tail =>
      cases step
      exact ih tail rest
    | @pin _ _ _ _ cs tail =>
      rw [ih tail rest]
      cases step
      simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
      suffices h : ((Time.fixed 0 - (t - Time.fixed 0)).eval b).cycles = -(t.eval b).cycles by
        exact congrArg (fun z => (cs.map fun e => -e.time.cycles).reverse ++ z :: acc.map (fun t => (t.eval b).cycles)) h
      simp only [Time.eval_sub,Time.eval_fixed]
      change 0 - ((t.eval b).cycles - 0) = _
      omega

theorem shift_exact {b : Binding s} {cs} {t : UserTrace rack {schema := s} (Time s)} {shift}
    (src : Lines (t.eval b).events cs) (h : preRoll t = .ok shift) :
    (0 :: (cs.map fun e => -e.time.cycles).reverse).max? = some (shift.eval b).cycles := by
  unfold preRoll at h
  obtain ⟨acc,fold,h⟩ := Block.bind_ok h
  have eq := Time.maximum_sound h b
  have m := shifts (b := b) (events := t.events) src fold
  simp only [List.map_cons,m,List.map_nil,List.append_nil] at eq
  change (((Time.fixed 0).eval b).cycles :: _).max? = _ at eq
  rw [Time.eval_fixed] at eq
  exact eq

abbrev Body (s : Schema) (E : Type := UserOp rack {schema := s}) := Block rack {schema := s} E

/-- The control-free source grammar. Offsets restore the previous cursor,
and both arms of a parallel block contribute to the same epoch. -/
inductive Straight (s : Schema) {E : Type} : Body s E → Prop
  | wait : Straight s (.wait d)
  | stamp : Straight s (.emit (.stamp name))
  | edge : Straight s (.emit (.edge (.master 0 rfl i) v))
  | pulse : Straight s (.pulse (.master 0 rfl i) d)
  | located : Straight s x → Straight s (.located loc x)
  | stage : Straight s x → Straight s (.stage name x)
  | atTime : Straight s x → Straight s (.atTime d x)
  | offset : Straight s x → Straight s (.offset early d x)
  | seq : Straight s x → Straight s y → Straight s (.seq x y)
  | par : Straight s x → Straight s y → Straight s (.par x y)

theorem Lines.append {xs ys : List (Action s E)} {cs ds}
    (h : Lines xs cs) (k : Lines ys ds) : Lines (xs ++ ys) (cs ++ ds) := by
  induction h with
  | nil => exact k
  | stamp _ ih => exact .stamp ih
  | pin _ ih => exact .pin ih

theorem Straight.lines {x : Body s E} {b : Binding s} {path base now} {reg : Region rack}
    (shape : Straight s x)
    (source : Observation.execute b {} 0 path base now x = some reg) :
    (x.reference b base now).cursor = reg.cursor ∧
      Lines (x.reference b base now).events reg.commands := by
  induction shape generalizing path base now reg with
  | wait =>
    rw [Observation.execute] at source
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp source
    cases eq
    exact ⟨rfl,.nil⟩
  | stamp =>
    rw [Observation.execute] at source
    cases source
    exact ⟨rfl,.stamp .nil⟩
  | edge =>
    rw [Event.edge,Observation.execute] at source
    cases source
    exact ⟨rfl,.pin .nil⟩
  | pulse =>
    rw [Observation.execute] at source
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp source
    cases eq
    exact ⟨rfl,.pin (.pin .nil)⟩
  | located _ ih | stage _ ih =>
    rw [Observation.execute] at source
    rw [Block.reference]
    exact ih source
  | atTime _ ih =>
    rw [Observation.execute] at source
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp source
    rw [Block.reference]
    exact ih h
  | offset _ ih =>
    rw [Observation.execute] at source
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp source
    obtain ⟨run,hr,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    rw [Block.reference]
    exact ⟨rfl,(ih hr).2⟩
  | seq _ _ il ir =>
    rw [Observation.execute] at source
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp source
    obtain ⟨z,hz,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    obtain ⟨u,l⟩ := il ha
    obtain ⟨v,r⟩ := ir hz
    rw [Block.reference]
    simp only [u,Region.append,v]
    exact ⟨trivial,l.append r⟩
  | «par» _ _ il ir =>
    rw [Observation.execute] at source
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp source
    obtain ⟨z,hz,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    obtain ⟨u,l⟩ := il ha
    obtain ⟨v,r⟩ := ir hz
    rw [Block.reference]
    simp only [u,Region.join,v]
    exact ⟨trivial,l.append r⟩

end CatSeq.Source.Mono
