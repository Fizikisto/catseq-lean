import Pipeline.RTMQ.Observation.PointRequests

namespace CatSeq.Device
open RTMQ.IR RTMQ.Spec
variable {τ α : Type} {r : Rig} {i : BoardId r} {shift : τ → Nat → τ} {read : τ → Int}
  {k : BoardKind} {xs ys : List (Row τ α k)}

theorem Grouping.strict (g : Grouping i (.concrete shift read) xs ys)
    (strict : xs.Pairwise (fun x y => issueKey shift read x < issueKey shift read y)) :
    ys.Perm xs := by
  induction g with
  | start p => exact p
  | @join a b z left right _ pair ih =>
    have ne := strict.imp (fun p => Int.ne_of_lt p)
    have neq := (ih.pairwise_iff (fun {_ _} => Ne.symm)).mpr ne
    have adj := (List.pairwise_append.mp neq).2.1
    have diff := (List.pairwise_cons.mp adj).1 b (.head _)
    cases pair with
    | commit ab ba =>
      exact False.elim (diff (Int.le_antisymm (of_decide_eq_true ab) (of_decide_eq_true ba)))

theorem History.keys {a b : State} (h : History protect a xs b ys) :
    ys.map (issueKey shift read) = xs.map (issueKey shift read) := by
  induction h with
  | done => rfl
  | next _ _ ih => rw [List.map_cons,List.map_cons,ih];rfl

theorem Resolved.strict {a : State} (h : Resolved i (.concrete shift read) protect a xs)
    (strict : xs.Pairwise (fun x y => issueKey shift read x < issueKey shift read y)) :
    History protect a xs h.exit h.rows := by
  obtain ⟨groups,_,run⟩ := h.history
  have perm := groups.property.strict strict
  have sorted : groups.val.Pairwise (fun x y => issueKey shift read x ≤ issueKey shift read y) := by
    have ord := h.concrete_order.1
    have trans : (h.rows.map (issueKey shift read)).Pairwise (· ≤ ·) := List.pairwise_map.mpr ord
    rw [run.keys] at trans
    exact List.pairwise_map.mp trans
  have eq := restore (issueKey shift read) strict sorted perm
  rw [eq] at run
  exact run
end CatSeq.Device

namespace Pipeline.RTMQ.Point
open CatSeq CatSeq.CompileM CatSeq.Source CatSeq.Template RTMQ.Spec RTMQ.IR RTMQ.Lowering
open Host.Coherent
variable {caps : RwgCaps} {s : SeqState (rack caps)} {k : BoardKind}

abbrev Input (k : BoardKind) := Device.Row Anchor (Pending k) k
def key (x : Input k) := x.timed.desired.b

def RowsAt (caps : RwgCaps) (i : BoardId (rack caps)) (xs : List (Pending (rack caps).boards[i].kind))
    (ys : List (Input (rack caps).boards[i].kind)) :=
  ∃ f, xs.mapM (pendingRow (rack caps).boards[i] f _) = .ok ys

structure AtTime (shift : Nat) (x : Input k) (y : Site k) : Prop where
  valid : 0 ≤ key x + shift
  desired : y.desired = Scheduling.CycleExpr.fixed (key x + shift).toNat
  channel : y.channel = x.timed.channel
  op : y.op = x.timed.payload

def timerShift (t : Anchor) (d : Nat) : Anchor := ⟨t.b - d⟩

theorem resolved {i : BoardId (rack caps)} {sites shift}
    (entry : s.islandEntryShadow = {})
    (placed : ∃ needs, resolveSites i s shift = .ok (sites,needs)) :
    ∃ xs ys, RowsAt caps i (s.sites i).reverse xs ∧ Mono.Rows (AtTime shift) ys sites ∧
      ((∀ z ∈ xs, z.timed.delay = 0) → (xs.Pairwise (fun x y => key x < key y)) →
      ∃ protect, ∃ initial : Device.State, ∃ last, initial.pdm = 0x1111 ∧ Device.History protect initial xs last ys) := by
  obtain ⟨needs,ok⟩ := placed
  unfold resolveSites at ok
  rw [entry] at ok
  simp only [bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i inputs hi
  split at ok <;> try contradiction
  rename_i result hr
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i placedRows hs
  cases ok
  have ok := hs
  clear hs
  refine ⟨inputs,result.rows,⟨_,hi⟩,?_,?_⟩
  · generalize result.rows = ys at ok ⊢
    induction ys generalizing sites with
    | nil => cases ok;exact .nil
    | cons x xs ih =>
      erw [List.mapM_cons] at ok
      simp only [bind,Except.bind,pure,Except.pure,lowerAnchor] at ok
      split at ok <;> try contradiction
      rename_i _ hx
      split at hx <;> try contradiction
      rename_i _ hfirst
      split at hfirst <;> try contradiction
      rename_i valid
      cases hfirst
      cases hx
      split at ok <;> try contradiction
      rename_i _ tail
      cases ok
      exact .cons ⟨Int.le_of_not_gt valid,rfl,rfl,rfl⟩ (ih tail)
  intro delay strict
  refine ⟨_,_,_,?_,Device.Resolved.strict (shift := timerShift) (read := Anchor.b) result ?_⟩
  · rfl
  exact strict.imp_of_mem (by
    intro a b ha hb lt
    simp only [Device.issueKey,Device.Row.tick,Device.Clock.concrete,timerShift,delay _ ha,
      delay _ hb,Int.natCast_zero,Int.sub_zero]
    exact lt)


structure Switch where
  tick : Int
  port : Fin 4
  enabled : Bool

structure SetDac where
  tick : Int
  channel : Fin 6
  value : BitVec 20

inductive Commands : Events caps → List Switch → List SetDac → Prop
  | done : Commands [] [] []
  | gate {l : Lane caps} {t : Duration} {v es gs ds} (rest : Commands es gs ds) :
      Commands ((Gate l v,t)::es) (⟨t.cycles,l.rf.port,v⟩::gs) ds
  | analog {c : Fin 6} {v} {t : Duration} {es gs ds} (rest : Commands es gs ds) :
      Commands ((Analog caps c v,t)::es) gs (⟨t.cycles,c,v⟩::ds)
  | stamp {n t es gs ds} (rest : Commands es gs ds) :
      Commands ((.stamp n,t)::es) gs ds

variable {es : Events caps} {gs : List Switch} {ds : List SetDac}

theorem Commands.admitted (c : Commands es gs ds) : ∀ z ∈ es, Admitted z.1 := by
  induction c with
  | done => simp
  | gate _ ih => exact List.forall_mem_cons.mpr ⟨.gate _ _,ih⟩
  | analog _ ih => exact List.forall_mem_cons.mpr ⟨.analog _ _,ih⟩
  | stamp _ ih => exact List.forall_mem_cons.mpr ⟨.stamp _,ih⟩

def Switch.matchesRow (x : Input (.rwg caps)) (g : Switch) :=
  key x = g.tick ∧ x.timed.delay = 0 ∧ x.pdmMask = Source.portMask g.port ∧
    x.timed.payload = .peripheral (.pdmWrite (pdmValue g.port g.enabled))

def SetDac.matchesRow (x : Input .rsp) (d : SetDac) :=
  key x = d.tick ∧ x.timed.delay = 0 ∧ x.timed.payload = .peripheral (.dacInp d.channel d.value)

theorem Commands.rows {rs ps xs ys} (c : Commands es gs ds) (h : PendingRows es rs ps)
    (r : RowsAt caps 1 rs xs) (p : RowsAt caps 2 ps ys) :
    Mono.Rows Switch.matchesRow xs gs ∧ Mono.Rows SetDac.matchesRow ys ds := by
  induction c generalizing rs ps xs ys with
  | done =>
    cases h
    obtain ⟨_,r⟩ := r
    obtain ⟨_,p⟩ := p
    cases r;cases p
    exact ⟨.nil,.nil⟩
  | stamp _ ih => cases h; exact ih (by assumption) r p
  | @gate l _ _ _ _ _ _ ih =>
    cases l
    cases h with
    | gate time channel pay tail =>
      obtain ⟨f,ok⟩ := r
      erw [List.mapM_cons] at ok
      obtain ⟨_,head,rest⟩ := Block.bind_ok ok
      obtain ⟨_,more,eq⟩ := Block.bind_ok rest
      cases eq
      obtain ⟨a,b⟩ := ih tail ⟨f,more⟩ p
      simp only [pendingRow,pay] at head
      cases head
      exact ⟨.cons ⟨time,rfl,by dsimp only;rw [channel];rfl,rfl⟩ a,b⟩
  | analog _ ih =>
    cases h with
    | analog time channel pay tail =>
      obtain ⟨f,ok⟩ := p
      erw [List.mapM_cons] at ok
      obtain ⟨_,head,rest⟩ := Block.bind_ok ok
      obtain ⟨_,more,eq⟩ := Block.bind_ok rest
      cases eq
      obtain ⟨a,b⟩ := ih tail r ⟨f,more⟩
      simp only [pendingRow,pay] at head
      cases head
      exact ⟨a,.cons ⟨time,rfl,rfl⟩ b⟩


def Switch.write (old : Word) (g : Switch) :=
  (old &&& ~~~Source.portMask g.port) ||| (pdmValue g.port g.enabled &&& Source.portMask g.port)

def switches (old : Word) : List Switch → List (Int × RwgOp)
  | [] => []
  | g :: gs => (g.tick,.pdmWrite (g.write old)) :: switches (g.write old) gs

def analogs (ds : List SetDac) := ds.map fun d => (d.tick,RspOp.dacInp d.channel d.value)

def Delivers (x : Input k) (o : Int × BoardOp k) :=
  key x = o.1 ∧ x.timed.payload = .peripheral o.2

def Located (shift : Nat) (site : Site k) (o : Int × BoardOp k) :=
  0 ≤ o.1+shift ∧ site.desired = Scheduling.CycleExpr.fixed (o.1+shift).toNat ∧
    site.op = .peripheral o.2

private theorem normalized {xs ys ops shift} (h : Mono.Rows (AtTime (k := k) shift) xs ys)
    (link : Mono.Rows Delivers xs ops) : Mono.Rows (Located shift) ys ops := by
  induction h generalizing ops with
  | nil => cases link;exact .nil
  | cons a _ ih =>
    cases link with
    | cons b tail =>
      exact .cons ⟨by rw [← b.1];exact a.valid,by rw [← b.1];exact a.desired,a.op.trans b.2⟩ (ih tail)

private theorem strict_keys {xs ys} {matchRow : Input k → α → Prop} {time : α → Int}
    (h : Mono.Rows matchRow xs ys) (strict : ys.Pairwise (fun a b => time a < time b))
    (spec : ∀ x y, matchRow x y → key x = time y ∧ x.timed.delay = 0) :
    (∀ z ∈ xs, z.timed.delay = 0) ∧ xs.Pairwise (fun x y => key x < key y) := by
  have all : xs.map key = ys.map time ∧ ∀ z ∈ xs, z.timed.delay = 0 := by
    clear strict
    induction h with
    | nil => exact ⟨rfl,by simp⟩
    | cons one _ ih =>
      obtain ⟨same,zero⟩ := spec _ _ one
      exact ⟨by rw [List.map_cons,List.map_cons,same,ih.1], List.forall_mem_cons.mpr ⟨zero,ih.2⟩⟩
  have order : (ys.map time).Pairwise (· < ·) := List.pairwise_map.mpr strict
  rw [← all.1] at order
  exact ⟨all.2,List.pairwise_map.mp order⟩

private theorem applied {xs old} (h : Mono.Rows (Switch.matchesRow (caps := caps)) xs gs) :
    Mono.Rows Delivers (Device.stream old xs) (switches old gs) := by
  induction h generalizing old with
  | nil => exact .nil
  | cons one _ ih =>
    obtain ⟨t,_,mask,pay⟩ := one
    rw [Device.stream,switches]
    refine .cons ⟨t,?_⟩ ?_
    · change Device.emitted old _ = _
      simp only [Device.emitted,pay,Device.pdmAfter,mask];rfl
    · simp only [Device.pdmAfter,pay,mask]
      exact ih

structure Ordered (gs : List Switch) (ds : List SetDac) : Prop where
  rf : gs.Pairwise (fun x y => x.tick < y.tick)
  dac : ds.Pairwise (fun x y => x.tick < y.tick)

theorem Commands.deliver {m} (c : Commands es gs ds)
    (order : Ordered gs ds) (h : RequestsAt s es) (pos : Positioned s m) :
    m.sites 0 = [] ∧
    Mono.Rows (Located (k := .rwg caps) (startShift s)) (m.sites 1) (switches 0x1111 gs) ∧
    Mono.Rows (Located (k := .rsp) (startShift s)) (m.sites 2) (analogs ds) := by
  obtain ⟨x,y,⟨_,inputs⟩,m0,ok⟩ := resolved h.entry (pos.sites 0)
  rw [h.master,List.reverse_nil,List.mapM_nil] at inputs
  cases inputs
  obtain ⟨_,_,_,_,hist⟩ := ok (fun _ hx => by cases hx) .nil
  cases hist
  have no : m.sites 0 = [] := by
    generalize m.sites 0 = rows at m0 ⊢
    cases m0; rfl
  obtain ⟨_,_,ir,rf,hr⟩ := resolved h.entry (pos.sites 1)
  obtain ⟨_,_,ip,ad,hp⟩ := resolved h.entry (pos.sites 2)
  obtain ⟨a,b⟩ := c.rows h.order ir ip
  obtain ⟨r1,r2⟩ := strict_keys (time := Switch.tick) a order.rf (fun _ _ x => ⟨x.1,x.2.1⟩)
  obtain ⟨p1,p2⟩ := strict_keys (time := SetDac.tick) b order.dac (fun _ _ x => ⟨x.1,x.2.1⟩)
  obtain ⟨_,_,_,zero,rhist⟩ := hr r1 r2
  obtain ⟨_,_,_,_,phist⟩ := hp p1 p2
  refine ⟨no,normalized rf ?_,normalized ad ?_⟩
  · rw [rhist.rwg.1,zero]
    exact applied a
  · rw [phist.rsp]
    clear hp ad phist c order ip p1 p2
    induction b with
    | nil => exact .nil
    | cons one _ ih => exact .cons ⟨one.1,one.2.2⟩ ih

end Pipeline.RTMQ.Point
