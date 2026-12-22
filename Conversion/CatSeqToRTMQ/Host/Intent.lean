import Conversion.CatSeqToRTMQ.Host.RFSelection

/-! A concrete issue is one nonempty bucket of simultaneous calibrated edits.
PDM uses the individual masked edits. A tone bucket uses the union of all
requested ports and all its lanes. No issue-packet fields occur in the model. -/
namespace CatSeq.Source.RF
open RTMQ.IR RTMQ.Spec Template BoardSelection
variable {r : Rig} {caps : RwgCaps} {s : Schema}

structure Intent where
  op : RwgOp
  mask : Word
  bank : List (Fin 128 × ToneSpec)

def applyGate (v : Word) (x : Intent) : Word :=
  match x.op with
  | .pdmWrite bits => (v &&& ~~~x.mask) ||| (bits &&& x.mask)
  | _ => v

def portsOf (x : Intent) : BitVec 4 :=
  match x.op with
  | .rwgCommit ports _ _ _ => ports
  | _ => 0

def union (xs : List Intent) := xs.foldr (fun x acc => portsOf x ||| acc) 0

theorem union_append (xs ys : List Intent) : union (xs ++ ys) = union xs ||| union ys := by
  induction xs with
  | nil => simp [union]
  | cons x xs ih =>
    change portsOf x ||| union (xs ++ ys) = (portsOf x ||| union xs) ||| union ys
    rw [ih,BitVec.or_assoc]

def Gate (x : Intent) (out : Word) :=
  ∃ v, x.op = .pdmWrite v ∧ out &&& x.mask = v &&& x.mask

theorem masked (old v mask : Word) :
    ((old &&& ~~~mask) ||| (v &&& mask)) &&& mask = v &&& mask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not]
  by_cases h : i < 32
  · cases mask.getLsbD i <;> simp [h]
  · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]

def Update (x : Intent) := ∃ p, x.op = .rwgCommit p 0 0 0

inductive Combines (old : Word) (xs : List Intent) : RwgOp → Word → Prop where
  | gate (all : ∀ x ∈ xs, Gate x (xs.foldl applyGate old)) :
      Combines old xs (.pdmWrite (xs.foldl applyGate old)) (xs.foldl applyGate old)
  | update (all : ∀ x ∈ xs, Update x) :
      Combines old xs (.rwgCommit (union xs) 0 0 0) old

structure Issue where
  cycle : Int
  op : RwgOp
  bank : List (Fin 128 × ToneSpec)

/-- Source edits may be permuted only with their individual times intact. -/
inductive Timeline : Word → List (Int × Intent) → List Issue → Word → Prop where
  | nil : Timeline v [] [] v
  | cons (present : xs ≠ []) (ok : Combines prior xs op mid)
      (more : Timeline mid edits issues final) :
    Timeline prior (xs.map (t,·) ++ edits)
      (⟨t,op,xs.flatMap Intent.bank⟩::issues) final

abbrev Write (r : Rig) (s : Schema) (caps : RwgCaps) := ProjectedWrite r s (.rwg caps)
abbrev Row (r : Rig) (s : Schema) (caps : RwgCaps) := Device.Row (Time s) (Write r s caps) (.rwg caps)

def intent (word : Capture s → ToneSpec) (w : Write r s caps) : Intent :=
  ⟨w.timed.payload,w.pdmMask,w.captures.map fun c => (c.lane,word c)⟩

def issue (word : Capture s → ToneSpec) (b : Binding s) (w : Write r s caps) : Issue :=
  ⟨(w.issue.eval b).cycles,w.timed.payload,(intent word w).bank⟩

variable {word : Capture s → ToneSpec}

inductive Merged (word : Capture s → ToneSpec) (x : Row r s caps) : Prop where
  | gate (op : x.timed.payload = .peripheral (.pdmWrite v))
      (all : ∀ w ∈ x.attachments, ∀ old, Gate (intent word w) (Device.pdmAfter old x))
      (effect : ∀ prior, Device.pdmAfter prior x = (x.attachments.map (intent word)).foldl applyGate prior) :
    Merged word x
  | update (op : x.timed.payload = .peripheral (.rwgCommit ports 0 0 0))
      (all : ∀ w ∈ x.attachments, Update (intent word w))
      (portsEq : ports = union (x.attachments.map (intent word))) :
    Merged word x

theorem singleton {w : Write r s caps} (ok : SoundRF caps w) : Merged word (toRow w) := by
  have cmd := ok.1
  generalize hx : w.timed.payload = op at cmd
  cases cmd with
  | pdm =>
    rename_i v
    refine .gate (v := v) (by simp [toRow,TimedOp.withPayload,hx]) ?_ ?_
    · simp [toRow,Gate,intent,hx,Device.pdmAfter,TimedOp.withPayload,masked]
    · simp [Device.pdmAfter,toRow,TimedOp.withPayload,applyGate,intent,hx]
  | @strobe _ p nz =>
    refine .update (ports := p) (by simp [toRow,TimedOp.withPayload,hx]) ?_ ?_
    · simp [toRow,Update,intent,hx]
    · simp [toRow,union,portsOf,intent,hx]

theorem join {i : BoardId r} {x y z : Row r s caps}
    (earlier : Merged word x) (later : Merged word y)
    (ok : Device.Joined i (physicalClock s) x y z) : Merged word z := by
  cases earlier with
  | @gate v a ga fa =>
    cases later with
    | update b =>
      cases ok with
      | commit _ _ _ _ left right _ merged =>
        rw [a] at left;rw [b] at right
        cases left;cases right;contradiction
    | @gate w b gb fb =>
      have together := fun v => (ok.pdm a b v).2
      cases ok with
      | @commit _ _ _ _ _ _ _ left right _ merged =>
        rw [a] at left;rw [b] at right
        cases left;cases right
        change (do
          let a ← mergePdm v x.pdmMask y.pdmMask w
          pure (RwgOp.pdmWrite a)) = Except.ok _ at merged
        obtain ⟨_,_,merged⟩ := Block.bind_ok merged
        cases merged
        refine .gate rfl ?_ ?_
        · intro z hz old
          rcases List.mem_append.mp hz with ha|hb
          · rw [(together old).2]
            exact ga z ha _
          · rw [(together old).1]
            exact gb z hb _
        · intro old
          rw [(together old).1,fa,fb]
          simp [Device.combine]
  | @update p a ga fa =>
    cases later with
    | gate b =>
      cases ok with
      | commit _ _ _ _ left right _ merged =>
        rw [a] at left;rw [b] at right
        cases left;cases right;contradiction
    | @update q b gb fb =>
      cases ok with
      | @commit _ _ _ _ _ _ _ left right _ merged =>
        rw [a] at left;rw [b] at right
        cases left;cases right
        change commitTogether (board := i) [⟨p,0,0,0,none⟩,⟨q,0,0,0,none⟩] = .ok _ at merged
        rw [merged_ports] at merged
        cases merged
        refine .update rfl (List.forall_mem_append.mpr ⟨ga,gb⟩) ?_
        simp [Device.combine,union_append,fa,fb]

variable {i : BoardId r} {raw ws : List (Write r s caps)} {rows : List (Row r s caps)}

theorem grouped (g : Device.Grouping i (physicalClock s) (raw.map toRow) rows)
    (clean : ∀ w ∈ raw, SoundRF caps w) : ∀ x ∈ rows, Merged word x := by
  induction g with
  | start p =>
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (p.mem_iff.mp hx)
    exact singleton (clean w hw)
  | join l r _ joined ih =>
    simp only [List.mem_append,List.mem_cons,or_imp,forall_and,forall_eq] at *
    exact ⟨ih.1,join ih.2.1 ih.2.2.1 joined,ih.2.2.2⟩

theorem Merged.step {x : Row r s caps} (m : Merged word x) (prior : Word) {op : RwgOp}
    (eq : Device.emitted prior x = .peripheral op) :
    Combines prior (x.attachments.map (intent word)) op (Device.pdmAfter prior x) := by
  cases m with
  | gate pay all effect =>
    simp only [Device.emitted,pay] at eq
    cases eq
    rw [effect]
    apply Combines.gate
    rw [List.forall_mem_map]
    intro z hz
    rw [← effect]
    exact all z hz prior
  | update pay all ports =>
    simp only [Device.emitted,pay] at eq
    cases eq
    simp only [Device.pdmAfter,pay,ports]
    exact .update (by simpa only [List.forall_mem_map])

def read (b : Binding s) (t : Time s) := (t.eval b).cycles

def tagged (word : Capture s → ToneSpec) (b : Binding s) (row : Row r s caps) :=
  (row.attachments.map (intent word)).map (read b (row.tick (physicalClock s)),·)

theorem timeline (ok : ∀ x ∈ rows, Merged word x) (prior : Word)
    (h : Collected (Device.stream prior rows) ws) (b : Binding s) :
    Timeline prior (rows.flatMap (tagged word b)) (ws.map (issue word b))
      (rows.foldl Device.pdmAfter prior) := by
  induction rows generalizing prior ws with
  | nil =>
    cases ws with
    | nil => exact .nil
    | cons => contradiction
  | cons x xs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      unfold Collected at h
      rw [Device.stream,List.map_cons,List.map_cons] at h
      obtain ⟨head,tail⟩ := List.cons.inj h
      have pay : IslandOp.peripheral w.timed.payload = Device.emitted prior x :=
        congrArg (fun y => y.1.payload) head
      have capsEq : w.captures = x.attachments.flatMap (·.captures) :=
        congrArg (fun y => y.2.1) head
      have tick : (w.issue.eval b).cycles = read b (x.tick (physicalClock s)) :=
        congrArg (fun y => (y.1.symbolic.eval b).cycles) head
      have eq : issue word b w =
          ⟨read b (x.tick (physicalClock s)),w.timed.payload,
            (x.attachments.map (intent word)).flatMap Intent.bank⟩ := by
        simp [issue,intent,capsEq,tick,List.map_flatMap,List.flatMap_map]
      rw [List.map_cons,eq,List.flatMap_cons,List.foldl_cons]
      exact .cons (by simpa using x.present) ((ok x (.head _)).step prior pay.symm)
        (ih (fun u hu => ok u (.tail _ hu)) _ tail)

def demand (word : Capture s → ToneSpec) (b : Binding s) (w : Write r s caps) :=
  ((w.issue.eval b).cycles,intent word w)

theorem delivered {entry exit} (d : RwgDelivery i entry exit (.rwg caps) raw ws)
    (clean : ∀ w ∈ raw, SoundRF caps w) (b : Binding s) :
    ∃ es, es.Perm (raw.map (demand word b)) ∧
      Timeline entry.pdm es (ws.map (issue word b)) exit := by
  cases d with
  | @delivered _ xs raw ws group collected final _ =>
    subst exit
    refine ⟨_,?_,timeline (grouped group clean) _ collected b⟩
    have faithful : Device.Faithful (physicalClock s) (read b) :=
      fun _ _ h g => Int.le_antisymm (Time.before_sound h b) (Time.before_sound g b)
    have perm := (group.effects (read b) faithful).map
      (fun z => (z.1,intent word z.2))
    simp only [List.map_flatMap,List.flatMap_map] at perm
    have left : xs.flatMap (tagged word b) =
        xs.flatMap (fun x => (x.effects (physicalClock s) (read b)).map
          (fun z => (z.1,intent word z.2))) := by
      apply congrArg (fun f => xs.flatMap f)
      funext x
      simp [tagged,Device.Row.effects,List.map_map,Function.comp_def]
    rw [left]
    apply perm.trans
    apply List.Perm.of_eq
    clear perm group clean
    induction raw with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.map_cons]
      exact congrArg (List.cons _) ih

theorem Timeline.exists_issue {prior edits slots final t x}
    (h : Timeline prior edits slots final) (hit : (t,x) ∈ edits) :
    ∃ q ∈ slots, q.cycle = t := by
  induction h with
  | nil => contradiction
  | cons _ _ _ ih =>
    rcases List.mem_append.mp hit with a|b
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp a
      exact ⟨_,.head _,congrArg Prod.fst eq⟩
    obtain ⟨q,hq,e⟩ := ih b
    exact ⟨_,.tail _ hq,e⟩

theorem unique {qs : List Issue} (strict : qs.Pairwise fun x y => x.cycle < y.cycle)
    {q z} (a : q ∈ qs) (b : z ∈ qs) (same : q.cycle = z.cycle) : q = z := by
  induction qs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨lead,order⟩ := List.pairwise_cons.mp strict
    rcases List.mem_cons.mp a with rfl|ha <;> rcases List.mem_cons.mp b with rfl|hb
    · rfl
    · have := lead _ hb;omega
    · have := lead _ ha;omega
    · exact ih order ha hb


theorem Timeline.calibrated {prior edits slots final}
    (h : Timeline prior edits slots final)
    (strict : slots.Pairwise fun x y => x.cycle < y.cycle)
    (zero : Int) (nonnegative : ∀ x ∈ slots, 0 ≤ zero + x.cycle)
    {t act} (present : (t,act) ∈ edits) {delay desired : Int} (offset : t + delay = desired) :
    ∃ q ∈ slots, q.cycle = t ∧
      ((zero + q.cycle).toNat : Int) + delay = zero + desired ∧
      ∀ z ∈ slots, z.cycle = t → z = q := by
  obtain ⟨q,hq,eq⟩ := h.exists_issue present
  have h := nonnegative q hq
  exact ⟨q,hq,eq,by omega,fun z hz e => unique strict hz hq (e.trans eq.symm)⟩

end CatSeq.Source.RF
