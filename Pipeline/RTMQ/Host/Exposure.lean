import Pipeline.RTMQ.Host.Projection

namespace CatSeq.Source.Mono
open RTMQ.IR RTMQ.Spec Template Observation

def bit (pin : Fin 32) : Word := 1 <<< pin.val

def level (pin : Fin 32) (high : Bool) : Word := if high then bit pin else 0

def cmd (t : Int) (pin : Fin 32) (v : Bool) : Pin :=
  ⟨⟨t⟩,.master 0 rfl pin,v⟩

/-- One source tick. Each pin appears once and belongs to the same nibble. -/
inductive Burst (t : Int) (g : Nat) : List Pin → Word → Word → Prop
  | first {p v} (group : p.val / 4 = g) :
      Burst t g [cmd t p v] (bit p) (level p v)
  | more {cs m w p v} (earlier : Burst t g cs m w)
      (group : p.val / 4 = g) (free : m &&& bit p = 0) :
      Burst t g (cs ++ [cmd t p v]) (m ||| bit p) (w ||| level p v)

inductive Bursts : List Pin → List Edit → Prop
  | nil : Bursts [] []
  | cons {t g cs m v rest es} (edit : Burst t g cs m v)
      (mask : withinNibble m g) (value : withinNibble v g)
      (tail : Bursts rest es) : Bursts (cs ++ rest) (⟨t,m,v⟩::es)

theorem bit_eq (p i : Fin 32) : (bit p)[i] = decide (i = p) := by
  simp [bit]
  change (BitVec.ofNat 32 (1 <<< p.val)).getLsbD i.val = _
  rw [BitVec.getLsbD_ofNat]
  apply Bool.eq_iff_iff.mpr
  simp [i.isLt,Fin.ext_iff,Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

theorem singleton (p : Fin 32) (v : Bool) :
    Clean (bit p) (level p v) := by
  constructor
  · intro zero
    have h := bit_eq p p
    rw [zero] at h
    simp at h
  intro i
  cases v <;> simp [level]

theorem Burst.clean {t g cs m v} (h : Burst t g cs m v) : Clean m v := by
  induction h with
  | first => exact singleton _ _
  | @more cs m w p v _ _ _ ih =>
    constructor
    · intro z
      apply ih.1
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have zero := congrArg (fun x : Word => x[i]) z
      simp at zero
      simp [zero.1]
    · intro i
      have left := ih.2 i
      have right := (singleton p v).2 i
      simp only [Fin.getElem_fin,BitVec.getElem_or,Bool.or_eq_true]
      exact fun hit => hit.imp left right

private theorem extend_bits (i p : Fin 32) (m w : Word) (high v : Bool)
    (free : m &&& bit p = 0) (clean : Clean m w) :
    ((m ||| bit p)[i] = true ∧ (w ||| level p high)[i] = v) ↔
      (m[i] = true ∧ w[i] = v) ∨ (i = p ∧ high = v) := by
  have one : (bit p)[i.val] = decide (i = p) := bit_eq p i
  have dis := congrArg (fun x : Word => x[i.val]) free
  have known : w[i.val] = true → m[i.val] = true := clean.2 i
  simp only [Fin.getElem_fin,BitVec.getElem_or,one,level]
  by_cases h : i = p
  · subst i
    simp at one
    simp [one] at dis
    have z : w[p.val] = false := by simp [dis] at known; exact known
    cases high <;> simp [one,dis,z,eq_comm]
  · cases high <;> simp [one,h]

theorem Burst.hit {t g cs m v} (h : Burst t g cs m v) (i : Fin 32) (u : Int) (b : Bool) :
    Hit cs i u b ↔ t = u ∧ m[i] = true ∧ v[i] = b := by
  have single (p : Fin 32) (high : Bool) :
      Hit [cmd t p high] i u b ↔ t = u ∧ i = p ∧ high = b := by
    simp [Hit,cmd,TtlOut.master]
    grind
  induction h with
  | @first p high _ =>
    rw [single,bit_eq]
    have one : (bit p)[i.val] = decide (i = p) := bit_eq p i
    by_cases eq : i = p
    · subst i; simp at one; cases high <;> simp [level,one,eq_comm]
    · simp [eq]
  | @more xs m w p high earlier _ free ih =>
    rw [extend_bits i p m w high b free earlier.clean]
    change (_ ∈ xs ++ [cmd t p high]) ↔ _
    rw [List.mem_append]
    change (Hit xs i u b ∨ Hit [cmd t p high] i u b) ↔ _
    exact (or_congr ih (single p high)).trans and_or_left.symm

theorem Bursts.describe {cs es} (groups : Bursts cs es) (ordered : Chronological es) :
    Describes cs es := by
  induction groups with
  | nil => exact ⟨ordered,by simp,by simp [Hits,Hit]⟩
  | @cons t g cs m v rest es h mask value _ ih =>
    have tail := ih (List.pairwise_cons.mp ordered).2
    refine ⟨ordered,List.forall_mem_cons.mpr
      ⟨⟨h.clean,h.clean.1,mask.2.1,value.2.1,MasterOp.nibble mask value⟩,tail.valid⟩,?_⟩
    intro i u b
    have split : Hit (cs ++ rest) i u b ↔ Hit cs i u b ∨ Hit rest i u b := List.mem_append
    rw [split,h.hit,← tail.pins]
    simp only [Hits,List.mem_cons,or_and_right,exists_or,exists_eq_left]

def demand : List Edit → Nat → List Demand
  | [],_ => []
  | e :: es,n => ⟨e.offset,n,e.offset+1⟩ :: demand es (n+1)

def pending (e : Pin) : Int × Fin 32 × Bool :=
  (e.time.cycles,⟨e.channel.pin.index,by cases e.channel.pin <;> simp [TtlPin.index] <;> omega⟩,e.high)

theorem pending_cmd (t : Int) (p : Fin 32) (h : Bool) :
    pending (cmd t p h) = (t,p,h) := by
  simp [pending,cmd,TtlOut.master,TtlPin.index]

private def scan := MasterScan.add (r := rack) 0

private theorem scan_cmd (z : MasterScan) (t : Int) (p : Fin 32) (h : Bool) :
    scan z (cmd t p h) = do
      let ds ← match z.last with
        | some (prev,g) =>
          if t == prev then do
            guard (p.val/4 == g)
            let d :: ds := z.demands | none
            pure ({d with targetEnd := max (t+1) d.targetEnd} :: ds)
          else pure (⟨t,z.demands.length,t+1⟩ :: z.demands)
        | none => pure [⟨t,0,t+1⟩]
      return ⟨ds,some (t,p.val/4),(t,p,h) :: z.pending⟩ := by
  simp +ground [scan,MasterScan.add,cmd,TtlOut.master,pinOffset,TtlPin.index,
    BoardDescriptor.issueOffset,BoardDescriptor.issueDelay,rack,guard]
  cases z.last with
  | none => rfl
  | some pair => cases pair; rfl

private def Before (z : MasterScan) (t : Int) :=
  (z.last = none → z.demands = []) ∧ ∀ u g, z.last = some (u,g) → u < t

private theorem Burst.scan {t g cs m v} (h : Burst t g cs m v)
    (z : MasterScan) (before : Before z t) :
    cs.foldlM scan z = some ⟨⟨t,z.demands.length,t+1⟩::z.demands,some (t,g),
      (cs.map pending).reverse ++ z.pending⟩ := by
  induction h with
  | @first p high group =>
    simp only [List.foldlM_cons,scan_cmd,List.map_cons,pending_cmd,List.map_nil,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,group]
    cases eq : z.last with
    | none => simp [before.1 eq]
    | some prev =>
      obtain ⟨u,k⟩ := prev
      simp [Int.ne_of_gt (before.2 u k eq)]
  | @more cs m w p high _ group _ ih =>
    simp only [List.foldlM_append,ih,Option.bind_eq_bind,Option.bind_some,
      List.foldlM_cons,scan_cmd,List.map_append,List.map_cons,pending_cmd,List.map_nil,group]
    simp [guard]

theorem Bursts.scan {cs es} (h : Bursts cs es) (order : Chronological es)
    (z : MasterScan) (before : ∀ e ∈ es, Before z e.offset) :
    ∃ last, cs.foldlM scan z = some ⟨(demand es z.demands.length).reverse ++ z.demands,last,
      (cs.map pending).reverse ++ z.pending⟩ := by
  induction h generalizing z with
  | nil => exact ⟨z.last,rfl⟩
  | @cons t g cs m v rest es head _ _ _ ih =>
    obtain ⟨lt,order⟩ := List.pairwise_cons.mp order
    rw [List.foldlM_append,head.scan z (before ⟨t,m,v⟩ (by simp))]
    simp only [Option.bind_eq_bind,Option.bind_some]
    let next : MasterScan := ⟨⟨t,z.demands.length,t+1⟩::z.demands,some (t,g),
      (cs.map pending).reverse ++ z.pending⟩
    have prior : ∀ e ∈ es, Before next e.offset := by
      intro e he
      simp [Before,next]
      exact lt e he
    obtain ⟨last,ok⟩ := ih order next prior
    exact ⟨last,by simpa [next,demand] using ok⟩

theorem Burst.time {t g cs m v} (h : Burst t g cs m v) :
    ∀ c ∈ cs, c.time.cycles = t := by
  induction h with
  | first => simp [cmd]
  | more _ _ _ ih => exact List.forall_mem_append.mpr ⟨ih,by simp [cmd]⟩

theorem Bursts.cover {cs es} (h : Bursts cs es) (n : Nat) :
    ∀ c ∈ cs, ∃ t ∈ starts es n, -c.time.cycles ≤ t := by
  induction h generalizing n with
  | nil => simp
  | @cons t g cs m v rest es group _ _ _ ih =>
    intro c hc
    rcases List.mem_append.mp hc with left|right
    · exact ⟨n-t,by simp [starts],by rw [group.time c left]; omega⟩
    obtain ⟨u,hu,ok⟩ := ih (n+1) c right
    exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩

theorem ordered_perm (reg : Region rack) : (reg.ordered pinOffset).Perm reg.commands := by
  have add (c : Pin) (xs : List Pin) : (Region.ordered.insert pinOffset c xs).Perm (c::xs) := by
    induction xs with
    | nil => exact .refl _
    | cons a xs ih =>
      rw [Region.ordered.insert]
      split
      · exact .refl _
      · exact (ih.cons a).trans (.swap ..)
  unfold Region.ordered
  generalize reg.commands = cs
  induction cs with
  | nil => exact .refl _
  | cons c cs ih => exact (add c _).trans (ih.cons c)

theorem Bursts.describe_source {reg : Region rack} {es}
    (h : Bursts (reg.ordered pinOffset) es) (order : Chronological es) :
    Describes reg.commands es := by
  have desc := h.describe order
  exact {desc with pins := fun i t v => (desc.pins i t v).trans (ordered_perm reg).mem_iff}

private theorem demands_map (es : List Edit) (n : Nat) :
    (demand es n).map (fun d => (d.prefixCycles : Int) - d.offset) = starts es n ∧
    (demand es n).map Demand.targetEnd = ends es ∧
    ∀ d ∈ demand es n, d.targetEnd = d.offset + 1 := by
  induction es generalizing n with
  | nil => simp [demand,starts,ends]
  | cons e es ih =>
    obtain ⟨a,b,c⟩ := ih (n+1)
    simp [demand,starts,a,b,show ends (e::es) = (e.offset + 1)::ends es from rfl]
    exact c

private theorem fold_le {α β : Type} [Max β] [LE β] [Std.IsLinearOrder β] [Std.LawfulOrderMax β]
    (f : α → β) (xs : List α) (n k : β) :
    xs.foldl (fun a x => max a (f x)) n ≤ k ↔ n ≤ k ∧ ∀ x ∈ xs, f x ≤ k := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.forall_mem_cons]
    simp [Std.max_le_iff,and_assoc]

private theorem max_refl {x : Int} {xs : List Int} {v}
    (h : (x::xs.reverse).max? = some v) :
    x ≤ v ∧ (∀ z ∈ xs, z ≤ v) ∧ (v = x ∨ v ∈ xs) := by
  obtain ⟨mem,all⟩ := List.max?_eq_some_iff.mp h
  simp only [List.mem_cons,List.mem_reverse] at mem all
  exact ⟨all _ (.inl rfl),fun z hz => all z (.inr hz),mem⟩

private theorem lead_time {reg : Region rack} {es shift lead}
    (h : Bursts (reg.ordered pinOffset) es)
    (pre : (0 :: (reg.commands.map fun e => -e.time.cycles).reverse).max? = some shift)
    (bound : (shift :: (starts es 0).reverse).max? = some lead) :
    (↑((demand es 0).reverse.foldl
      (fun t d => max t ((d.prefixCycles : Int) - d.offset).toNat) 0) : Int) = lead := by
  obtain ⟨sx,sc,sa⟩ := max_refl pre
  obtain ⟨le,all,eq⟩ := max_refl bound
  let need (d : Demand) := (d.prefixCycles : Int) - d.offset
  let n := (demand es 0).reverse.foldl (fun t d => max t (need d).toNat) 0
  have vals : (demand es 0).map need = starts es 0 := (demands_map es 0).1
  have upper : n ≤ lead.toNat := by
    refine (fold_le (fun d => (need d).toNat) _ _ _).mpr ⟨Nat.zero_le _,?_⟩
    intro d hd
    apply Int.toNat_le_toNat
    apply all
    rw [← vals]
    exact List.mem_map_of_mem (List.mem_reverse.mp hd)
  have ge : ∀ x ∈ starts es 0, x ≤ n := by
    rw [← vals]
    rintro x hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    have hn := ((fold_le (fun d => (need d).toNat) _ 0 n).mp
      (show n ≤ n from Nat.le_refl _)).2 d (List.mem_reverse.mpr hd)
    omega
  change (n : Int) = _
  rcases eq with rfl|mem
  · rcases sa with rfl|sa
    · omega
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp sa
    obtain ⟨t,ht,hc⟩ := h.cover 0 c ((ordered_perm reg).mem_iff.mpr hc)
    have := ge _ ht
    omega
  · have := ge _ mem
    omega

private theorem tail_time (cursor : Duration) {es finish}
    (bound : (cursor.cycles :: (ends es).reverse).max? = some finish) :
    (demand es 0).reverse.foldl (fun a d => max a d.targetEnd) cursor.cycles = finish := by
  obtain ⟨lo,all,mem⟩ := max_refl bound
  rw [← (demands_map es 0).2.1] at all mem
  apply Int.le_antisymm
  · refine (fold_le Demand.targetEnd _ _ _).mpr ⟨lo,?_⟩
    exact fun d hd => all _ (List.mem_map_of_mem (List.mem_reverse.mp hd))
  have h := (fold_le Demand.targetEnd (demand es 0).reverse cursor.cycles _).mp (Int.le_refl _)
  rcases mem with rfl | mem
  · exact h.1
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
  exact h.2 d (List.mem_reverse.mpr hd)

theorem Inline.drain_bound {s : Schema} {b : Binding s} {finish drain arm steps es}
    (h : Inline b finish drain arm steps es) : arm ≤ finish := by
  induction h with
  | done _ le => exact le
  | step _ _ _ _ ih => omega

theorem exact_clock {reg : Region rack} {es shift lead finish}
    (h : Bursts (reg.ordered pinOffset) es)
    (pre : (0 :: (reg.commands.map fun e => -e.time.cycles).reverse).max? = some shift)
    (bound : (shift :: (starts es 0).reverse).max? = some lead)
    (stop : (reg.cursor.cycles :: (ends es).reverse).max? = some finish)
    (room : -lead ≤ finish) (start : Start) :
    let time := clock start reg.cursor (demand es 0).reverse
    (time.origin : Int) = start.ready + lead ∧
    time.finish = ((time.origin : Int) + finish).toNat := by
  have leadEq := lead_time h pre bound
  have finishEq := tail_time reg.cursor stop
  let origin := (clock start reg.cursor (demand es 0).reverse).origin
  have eq : (origin : Int) = start.ready + lead := by
    unfold origin clock
    dsimp only
    rw [Int.natCast_add,leadEq]
  refine ⟨eq,?_⟩
  simp only [clock,finishEq]
  apply Nat.max_eq_right
  apply (fold_le (fun d : Demand => ((origin : Int) + d.offset + 1).toNat) _ _ _).mpr
  refine ⟨by change _ ≤ ((origin : Int) + finish).toNat; omega,?_⟩
  intro d hd
  obtain ⟨_,all,_⟩ := max_refl stop
  have last : d.targetEnd ≤ finish := by
    apply all
    rw [← (demands_map es 0).2.1]
    exact List.mem_map_of_mem (List.mem_reverse.mp hd)
  have := (demands_map es 0).2.2 d (List.mem_reverse.mp hd)
  change _ ≤ ((origin : Int) + finish).toNat
  omega

def writeAt (o : Nat) (c : Pin) : PinWrite :=
  let (t,p,v) := pending c
  ⟨(o + t).toNat,p,v⟩

theorem write_cmd (o : Nat) (t : Int) (p : Fin 32) (v : Bool) :
    writeAt o (cmd t p v) = ⟨(o + t).toNat,p,v⟩ := by
  simp [writeAt,pending_cmd]

def Fresh (seen : Word) (xs : List RTMQ.Lowering.ImageReplay.Event) (tick : Nat) :=
  match xs with
  | [] => seen = 0
  | last :: _ => last.cycle < tick

private theorem pin_mask (w : Word) (p : Fin 32) (v : Bool) :
    masked w (bit p) (level p v) = if v then w ||| bit p else w &&& ~~~bit p := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  cases v <;> simp [masked,level] <;> cases a : (bit p)[i] <;> simp

private theorem combine_mask (w m x : Word) (p : Fin 32) (v : Bool)
    (free : m &&& bit p = 0) (clean : Clean m x) :
    masked w (m ||| bit p) (x ||| level p v) =
      masked (masked w m x) (bit p) (level p v) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have a := congrArg (fun y : Word => y[i]) free
  have b : x[i] = true → m[i] = true := clean.2 ⟨i,hi⟩
  simp [masked] at a ⊢
  cases v <;> cases hm : m[i] <;> cases hp : (bit p)[i] <;> simp_all [level]

theorem Burst.latch {t g cs m v} (h : Burst t g cs m v) (o : Nat)
    (z : Latch) (fresh : Fresh z.seen z.out (o+t).toNat) :
    (cs.map (writeAt o)).foldlM Latch.apply z =
      some ⟨masked z.level m v,m,
        ⟨(o+t).toNat,.ttl (masked z.level m v)⟩ :: z.out⟩ := by
  induction h with
  | @first p high group =>
    rw [pin_mask]
    obtain ⟨w,seen,out⟩ := z
    cases out with
    | nil =>
      change seen = 0 at fresh
      subst seen
      simp [write_cmd,Latch.apply,guard,bit]
    | cons head xs =>
      change head.cycle < _ at fresh
      simp [write_cmd,Latch.apply,guard,bit,Nat.le_of_lt fresh,Nat.ne_of_lt fresh]
  | @more cs m w p high earlier _ free ih =>
    simp only [List.map_append,List.foldlM_append,ih,Option.bind_eq_bind,Option.bind_some,
      List.map_cons,List.map_nil,write_cmd,combine_mask z.level m w p high free earlier.clean]
    rw [pin_mask]
    simp [bit] at free
    simp [Latch.apply,guard,bit,free]

/-- This fragment predicate is determined by source syntax and the concrete
pin commands. It contains no target instructions or exposure comparison. -/
def Supported {s : Schema} [Source.Vocabulary rack {schema := s} E] (p : Build rack {schema := s} E α) (b : Binding s) (initial : Word) :=
  ∃ a tree block reg es, p.run = .ok (a,tree) ∧ tree.epochs = .last block ∧
    Straight s block ∧ Observation.execute b {} 0 [] 0 0 block = some reg ∧
    (reg.exit (masterLevels 0 initial)).isSome ∧
    Bursts (reg.ordered pinOffset) es ∧ Chronological es

theorem scan_exact {reg : Region rack} {es}
    (h : Bursts (reg.ordered pinOffset) es) (order : Chronological es)
    (start : Start) (initial : Word) :
    let time := clock start reg.cursor (demand es 0).reverse
    projectMaster (r := rack) 0 start initial reg =
      (latchTrace initial ((reg.ordered pinOffset).map (writeAt time.origin))).map
        (Exposure.mk time) := by
  obtain ⟨last,ok⟩ := h.scan order {} (by simp [Before])
  unfold scan at ok
  unfold projectMaster
  simp +ground [rack,guard,Option.pure_def,Option.bind_eq_bind,Option.bind_some,ok,
    List.length_nil,List.append_nil,List.reverse_reverse,List.map_map,Function.comp_def,Option.map_eq_bind]
  rfl

end CatSeq.Source.Mono
