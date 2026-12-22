import Pipeline.RTMQ.Host.RspBoard

open CatSeq
namespace Pipeline.RTMQ.Host.Coherent.Response
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source BoardSelection IslandScheduler
variable {s : Schema} {caps : RwgCaps} {x : RspState}
abbrev node (caps : RwgCaps) : BoardId (rack caps) := 2

inductive Request (x : RspState) : DeviceOp (rack caps) s → RspOp → Prop where
  | dac : Request x (.dac c (.lit v)) (.dacInp c.channel v)
  | flags : Request x (.flags i h adc (.lit v)) (RspOp.control adc v)
  | servo (ok : ∀ d ∈ ds, Stable x d) : Request x (.servo c a ds) (.servo c.channel a ds)

def Supports (x : RspState) (e : BoardSelection.Input (rack caps) s) :=
  owner e.1.1 = some (node caps) →
    ∃ action cmd, e.1.1 = .device action ∧ Request x action cmd

abbrev Group (caps : RwgCaps) (s : Schema) := ProjectedWrite (rack caps) s .rsp

variable {w : Group caps s} {cmd : RspOp}

theorem Request.admit {op : DeviceOp (rack caps) s} (request : Request x op cmd) : Admit x cmd := by
  cases request with
  | dac => exact ⟨.dac,by intros; contradiction⟩
  | @flags _ _ adc =>
    cases adc
    · exact ⟨.dds,by intros; contradiction⟩
    · exact ⟨.adc,by intros; contradiction⟩
  | servo ok =>
    refine ⟨.servo,?_⟩
    intro i a ds eq
    cases eq
    exact ok

private theorem transport {i : BoardId (rack caps)} (eq : i = node caps)
    (kind : (rack caps).boards[i].kind = .rsp) (op : RspOp) :
    Eq.ndrec (motive := fun j : BoardId (rack caps) => BoardOp (rack caps).boards[j].kind)
      (cast (congrArg BoardOp kind.symm) (α := BoardOp .rsp) op) eq = (op : BoardOp .rsp) := by
  subst i
  rfl

theorem Request.emit {op : DeviceOp (rack caps) s} {before parked writes lanes t}
    (request : Request x op cmd)
    (em : Emission (node caps) t before parked op writes lanes) (b : Binding s) :
    ∃ w : Group caps s, writes = [w] ∧ w.timed.payload = cmd ∧ w.call = none ∧
      (w.issue.eval b).cycles = (t.eval b).cycles := by
  cases request <;> cases em
  all_goals try contradiction
  all_goals
    rename_i eq compiled
    simp only [Op.projectOrdinary] at compiled
    cases compiled
    refine ⟨_,rfl,?_,rfl,?_⟩
    · rename_i he
      apply transport
      rw [he];rfl
    · simp [drive,ProjectedWrite.issue,TimedOp.symbolic,TimedOp.project,Op.access,node,rack]
      change (t.eval b).cycles - 0 - 0 = _
      omega

def edits (b : Binding s) (writes : List (Group caps s)) :=
  writes.map fun item => ((item.issue.eval b).cycles,item.timed.payload)

abbrev InputAt (caps : RwgCaps) (s : Schema) := UserEvent (rack caps) {schema := s} × Duration

inductive Requests (x : RspState) :
    List (InputAt caps s) → List (Int × RspOp) → Prop where
  | nil : Requests x [] []
  | skip {e : InputAt caps s} (away : owner e.1 ≠ some (node caps)) (rest : Requests x es ops) :
    Requests x (e::es) ops
  | localWrite {op : DeviceOp (rack caps) s} {t : Duration} (here : op.board = node caps)
      (request : Request x op command) (rest : Requests x es ops) :
    Requests x ((.device op,t)::es) ((t.cycles,command)::ops)

def timed (b : Binding s) (e : BoardSelection.Input (rack caps) s) : InputAt caps s :=
  (e.1.1,e.1.2.eval b)

private theorem times (b : Binding s) (es : List (UserEvent (rack caps) {schema := s} × Time s))
    (n : Nat) :
    (es.zipIdx n).map (timed b) = es.map fun (e,t) => (e,t.eval b) := by
  induction es generalizing n with
  | nil => rfl
  | cons e es ih => simp [timed,List.zipIdx_cons,ih]

theorem raw {entry st es last ws}
    (run : BoardSelection.Run (node caps) (s := s) entry st es last ws)
    (support : ∀ e ∈ es, Supports x e) (b : Binding s) :
    Requests x (es.map (timed b)) (edits b ws) ∧ ∀ w ∈ ws, Admit x w.timed.payload ∧ w.call = none := by
  induction run with
  | done => exact ⟨.nil,by simp⟩
  | next one _ ih =>
    obtain ⟨req,ok⟩ := ih (fun e he => support _ (.tail _ he))
    have enabled := support _ (.head _)
    cases one with
    | away other => exact ⟨.skip other req,ok⟩
    | call he =>
      obtain ⟨_,_,eq,_⟩ := enabled (by simp [owner,he])
      contradiction
    | device op he _ _ em =>
      obtain ⟨op',cmd,eq,h⟩ := enabled (by simp [owner,he])
      cases eq
      have em := em.resolve_right fun f => by obtain ⟨_,⟨_,miss,_⟩,_⟩ := f; cases h <;> contradiction
      obtain ⟨w,rfl,pay,call,time⟩ := h.emit em b
      refine ⟨?_,List.forall_mem_cons.mpr ⟨⟨by rw [pay];exact h.admit,call⟩,ok⟩⟩
      change Requests _ _ (((w.issue.eval b).cycles,w.timed.payload) :: edits b _)
      rw [time,pay]
      exact .localWrite he h req

variable {ws groups : List (Group caps s)}
private theorem noMerge {a c z : Device.Row (Time s) (Group caps s) .rsp}
    (h : Device.Joined (node caps) (physicalClock s) a c z)
    (member : a ∈ ws.map toRow)
    (ok : ∀ w ∈ ws, Admit x w.timed.payload ∧ w.call = none) : False := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp member
  have op := (ok _ hu).1.1
  cases h with
  | @commit o v w _ _ _ _ ha _ _ merged =>
    have same : u.timed.payload = o := IslandOp.peripheral.inj ha
    rw [same] at op
    cases op <;> contradiction

theorem regroup {xs : List (Device.Row (Time s) (Group caps s) .rsp)}
    (h : Device.Grouping (node caps) (physicalClock s) (ws.map toRow) xs)
    (ok : ∀ w ∈ ws, Admit x w.timed.payload ∧ w.call = none) :
    xs.Perm (ws.map toRow) := by
  induction h with
  | start perm => exact perm
  | join left _ _ merged ih =>
    exact False.elim (noMerge merged
      (ih.mem_iff.mp (List.mem_append_right left (.head _))) ok)

private def fingerprint (w : Group caps s) :=
  ((toRow w).timed,w.captures,w.pdmMask,w.parked,w.call)

theorem project {t : UserTrace (rack caps) {schema := s} (Time s)} {exit}
    (proj : BoardProjection (node caps) t {} groups exit)
    (support : ∀ e ∈ t.events.zipIdx, Supports x e) (b : Binding s) :
    (∃ ops, Requests x (t.eval b).events ops ∧ (edits b groups).Perm ops) ∧
    ∀ w ∈ groups, Admit x w.timed.payload ∧ w.call = none := by
  obtain ⟨rawWs,_,a,⟨_,machine⟩,_,_,collect,_⟩ := proj
  obtain ⟨requests,ok⟩ := raw machine support b
  rw [times] at requests
  have perm := regroup a.rsp ok
  let f := fun row : Device.Row (Time s) (Group caps s) .rsp =>
    (row.timed,row.attachments.flatMap (·.captures),row.pdmMask,row.parked,(row.attachments.head row.present).call)
  have mapped : (groups.map fingerprint).Perm ((rawWs : List (Group caps s)).map fingerprint) := by
    have hc : groups.map fingerprint = a.rows.map f := collect
    rw [hc]
    apply (perm.map f).trans
    apply List.Perm.of_eq
    refine (List.map_map (l := (rawWs : List (Group caps s))) (f := toRow) (g := f)).trans ?_
    apply List.map_congr_left
    intro w _
    simp [fingerprint,toRow,f]
  constructor
  · refine ⟨_,requests,?_⟩
    let pick := fun (z : TimedOp (Time s) (IslandOp .rsp)) =>
      match z.payload with
      | .peripheral op => some ((z.symbolic.eval b).cycles,op)
      | _ => none
    have rows (xs : List (Group caps s)) :
        (xs.map fingerprint).filterMap (fun z => pick z.1) = edits b xs := by
      induction xs with
      | nil => rfl
      | cons w xs ih =>
        rw [List.map_cons,List.filterMap_cons]
        exact congrArg (List.cons ((w.issue.eval b).cycles,w.timed.payload)) ih
    rw [← rows groups,← rows rawWs]
    exact mapped.filterMap _
  intro w hw
  obtain ⟨v,hv,e⟩ := List.mem_map.mp (mapped.mem_iff.mp (List.mem_map_of_mem hw))
  have pay := congrArg (fun z => z.1.payload) e
  have eq : v.timed.payload = w.timed.payload := IslandOp.peripheral.inj pay
  have call : v.call = w.call := congrArg (fun z => z.2.2.2.2) e
  rw [← eq,← call]
  exact ok _ hv

inductive Observed (zero : Int) :
    RspState → List (Int × RspOp) → RspState → List ImageReplay.Event → Prop where
  | nil {x : RspState} : Observed zero x [] x []
  | cons {x : RspState} (first : Observe x (zero + t).toNat op y o)
      (rest : Observed zero y ops u obs) :
      Observed zero x ((t,op)::ops) u (⟨(zero + t).toNat,o⟩::obs)

def Reference (x : RspState) (zero : Int)
    (es : List (InputAt caps s)) (out : RspState) (obs : List ImageReplay.Event) :=
  ∃ requests ops, Requests x es requests ∧ List.Perm ops requests ∧
    ops.Pairwise (fun z y => z.1 < y.1) ∧ (∀ z ∈ ops, 0 ≤ zero + z.1) ∧
    Observed zero (view x) ops (view out) obs

theorem rsp_projected {a : Island (rack caps) s} (rx : RspState) (b : Binding s)
    (time : Nat) (placed : a.Placed (fun _ => {}) 2)
    (support : ∀ e ∈ a.trace.events.zipIdx, Supports rx e) :
    ∃ (out : RspState) (obs : List ImageReplay.Event),
      Reference rx (origin a b time) (a.trace.eval b).events out obs ∧
      ScheduledRows b a 2 rx out time obs := by
  obtain ⟨ws,out,obs,p,h,real⟩ := projected rx b time placed
    (fun _ proj => (project proj support b).2)
  obtain ⟨ops,req,perm⟩ := (project p support b).1
  obtain ⟨lo,ordered⟩ := placed.window p b
  refine ⟨_,_,⟨_,_,req,perm,List.pairwise_map.mpr ordered,?_,?_⟩,real⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    have bound : -(a.origin.eval b).cycles ≤ (w.issue.eval b).cycles := lo w hw
    change 0 ≤ origin a b time + (w.issue.eval b).cycles
    unfold origin
    omega
  clear lo ordered
  clear real req perm p
  generalize view rx = entry, view out = final at *
  induction h with
  | nil => exact .nil
  | cons step _ ih => exact .cons step ih

end Pipeline.RTMQ.Host.Coherent.Response
