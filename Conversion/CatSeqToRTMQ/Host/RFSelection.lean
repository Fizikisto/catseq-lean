import Conversion.CatSeqToRTMQ.Schedule.Projection
import Conversion.CatSeqToRTMQ.Host.Setup

/-! Source RF operands remain valid through rebinds, same-tick grouping,
    PDM history resolution and collection. -/
namespace CatSeq.Source
open RTMQ.IR RTMQ.Spec Template
variable {s : Schema} {r : Rig} {caps : RwgCaps}

namespace BoardSelection

def Certified (caps : RwgCaps) (x : Capture s) :=
  x.caps = caps ∧ x.AmpField ∧ x.Controls

private theorem capture_certified {c : RfChan r} {before after : Facts r {schema := s}}
    {action : ToneOp (Expr {schema := s})} {x}
    (ok : capture c before after action = .ok x) : Certified c.caps x := by
  have static (target : Tone {schema := s}) (h : compileTone c target = .ok x) : Certified c.caps x :=
    ⟨(static_controls h).1,static_field h,(static_controls h).2.1⟩
  simp only [capture,bind,Except.bind] at ok
  all_goals repeat' first | contradiction | (split at ok)
  all_goals first | exact static _ ok |
    exact ⟨(linear_controls ok).1,linear_field ok,(linear_controls ok).2.2⟩

def CleanLanes (caps : RwgCaps) (l : Std.TreeMap (Fin 128) (Capture s)) :=
  ∀ (lane : Fin 128) (x : Capture s), l[lane]? = some x → Certified caps x

private theorem establish_clean {entry : BoardCarry r s} {st : State r s}
    (clean : CleanLanes caps st.carry.lanes) {op before parked}
    (h : establish entry st op = (before,parked)) : CleanLanes caps before.lanes := by
  unfold establish at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      intro lane x hit
      simp only [Std.TreeMap.getElem?_erase] at hit
      split at hit <;> first | contradiction | exact clean _ _ hit
    cases h; exact clean
  cases h; exact clean

private theorem sparse_clean {before : BoardCarry r s} {c : RfChan r} {x}
    (clean : CleanLanes c.caps before.lanes) (now : Certified c.caps x) :
    Certified c.caps (sparse before c x) ∧
    CleanLanes c.caps (before.lanes.insert c.sbg (sparse before c x)) := by
  have built : Certified c.caps (sparse before c x) := by
    cases h : before.lanes[c.sbg]? with
    | none => rw [sparse_none x h];exact now
    | some p =>
      rw [sparse_some x h]
      have prev := clean _ _ h
      exact ⟨now.1,Capture.after_field now.2.1,now.2.2.after prev.2.2 (now.1.trans prev.1.symm)⟩
  refine ⟨built,?_⟩
  intro lane y hit
  rw [Std.TreeMap.getElem?_insert] at hit
  split at hit
  · cases hit; exact built
  exact clean _ _ hit

def RFInput (i : BoardId r) (x : Input r s) : Prop :=
  owner x.1.1 = some i → ∃ c a, x.1.1 = .device (.rf c a)

inductive Command : (k : BoardKind) → BoardOp k → Prop where
  | pdm {board : RwgCaps} : Command (.rwg board) (.pdmWrite v)
  | strobe {board : RwgCaps} {p : BitVec 4} (nz : p ≠ 0) : Command (.rwg board) (.rwgCommit p 0 0 0)

def SoundRF (caps : RwgCaps) (w : ProjectedWrite r s k) :=
  Command k w.timed.payload ∧ w.call = none ∧ ∀ x ∈ w.captures, Certified caps x

private theorem gate_cmd {k : BoardKind} (eq : k = .rwg caps) (v : Word) :
    Command k (cast (congrArg BoardOp eq.symm) (RwgOp.pdmWrite v)) := by
  subst k
  exact .pdm

private theorem update_cmd {k : BoardKind} (eq : k = .rwg caps) (p : Fin 4) :
    Command k (eq.symm ▸ RwgOp.rwgCommit (1 <<< p.val) 0 0 0) := by
  subst k
  exact .strobe ((by decide : ∀ j : Fin 4, (1 : BitVec 4) <<< j.val ≠ 0) p)

private theorem Step.sound {i : BoardId r} {entry : BoardCarry r s} {st z e ws}
    (step : Step i entry st rest e z ws) (hw : r.boards[i].kind = .rwg caps)
    (clean : CleanLanes caps st.carry.lanes) (only : RFInput i e) :
    CleanLanes caps z.carry.lanes ∧ ∀ w ∈ ws, SoundRF caps w := by
  cases step with
  | away => exact ⟨clean,by simp⟩
  | call h =>
    obtain ⟨_,_,eq⟩ := only (by simp [owner,h])
    contradiction
  | device op h pre _ em =>
    have initial := establish_clean clean pre
    obtain ⟨c,a,rf⟩ := only (by simp [owner,h])
    cases rf
    have he : c.board = i := h
    have eq : r.boards[i].kind = .rwg c.caps := he ▸ c.kindEq
    have matched := BoardKind.rwg.inj (hw.symm.trans eq)
    subst caps
    rcases em with em|⟨_,_,_,rfl,rfl⟩
    case inr => exact ⟨initial,by simp⟩
    cases em with
    | omitted => exact ⟨initial,by simp⟩
    | port h =>
      exact ⟨initial,fun _ m => by
        obtain rfl := List.mem_singleton.mp m
        exact ⟨gate_cmd eq _,rfl,by simp [gate,drive]⟩⟩
    | tone h _ _ ok =>
      have cap := sparse_clean (c := c) initial (capture_certified ok)
      refine ⟨cap.2,?_⟩
      intro w hw
      obtain rfl := List.mem_singleton.mp hw
      exact ⟨update_cmd eq c.port,rfl,fun x hx => (List.mem_singleton.mp hx).symm ▸ cap.1⟩
    | ordinary _ _ h => contradiction

theorem Run.sound {i : BoardId r} {entry : BoardCarry r s} {st z es ws}
    (run : Run i entry st es z ws) (hw : r.boards[i].kind = .rwg caps)
    (clean : CleanLanes caps st.carry.lanes) (only : ∀ e ∈ es, RFInput i e) :
    ∀ w ∈ ws, SoundRF caps w := by
  induction run with
  | done => simp
  | next one _ ih =>
    obtain ⟨next,head⟩ := one.sound hw clean (only _ (.head _))
    intro w hw
    exact (List.mem_append.mp hw).elim (head w)
      (ih next (fun e he => only e (.tail _ he)) w)

end BoardSelection

open BoardSelection

theorem merged_ports (i : BoardId r) (p q : BitVec 4) :
    commitTogether (board := i) [⟨p,0,0,0,none⟩,⟨q,0,0,0,none⟩] =
      .ok (.rwgCommit ((0 ||| p) ||| q) 0 0 0) := by
  simp +ground [commitTogether,List.forIn_cons,List.forIn_nil,bind_pure_comp]
  rfl

private theorem merge_cmd {x y z : RwgOp} {i : BoardId r} {u v}
    (a : Command (.rwg caps) x) (b : Command (.rwg caps) y)
    (h : TimedOp.merge i .commit (some (u,v)) (.rwg caps) x y = .ok z) :
    Command (.rwg caps) z := by
  cases a <;> cases b
  · rename_i x y
    change (do
      let w ← mergePdm x u v y
      pure (RwgOp.pdmWrite w)) = Except.ok z at h
    obtain ⟨_,_,h⟩ := Block.bind_ok h
    cases h
    exact .pdm
  · contradiction
  · contradiction
  · rename_i p nz q _
    change commitTogether (board := i) [⟨p,0,0,0,none⟩,⟨q,0,0,0,none⟩] = .ok z at h
    rw [merged_ports] at h
    cases h
    apply Command.strobe
    intro e
    have g := congrArg (fun v => p &&& v) e
    simp [BitVec.and_or_distrib_left] at g
    grind

private def GoodRow (x : Device.Row (Time s) (ProjectedWrite r s (.rwg caps)) (.rwg caps)) :=
  (∃ op, x.timed.payload = .peripheral op ∧ Command (.rwg caps) op) ∧
  ∀ w ∈ x.attachments, SoundRF caps w

private theorem GoodRow.merge {i : BoardId r}
    {a b z : Device.Row (Time s) (ProjectedWrite r s (.rwg caps)) (.rwg caps)}
    (join : Device.Joined i (physicalClock s) a b z)
    (one : GoodRow a) (two : GoodRow b) : GoodRow z := by
  obtain ⟨⟨x,hx,cx⟩,ok⟩ := one
  obtain ⟨⟨y,hy,cy⟩,good⟩ := two
  cases join with
  | commit _ _ _ _ ha hb _ merge =>
    rw [hx] at ha
    rw [hy] at hb
    cases ha; cases hb
    refine ⟨⟨_,rfl,merge_cmd cx cy merge⟩,?_⟩
    intro w hw
    exact (List.mem_append.mp hw).elim (ok w) (good w)

private theorem GoodRow.group {i : BoardId r}
    {xs ys : List (Device.Row (Time s) (ProjectedWrite r s (.rwg caps)) (.rwg caps))}
    (g : Device.Grouping i (physicalClock s) xs ys) (clean : ∀ a ∈ xs, GoodRow a) :
    ∀ a ∈ ys, GoodRow a := by
  induction g with
  | start p => exact fun a h => clean _ (p.mem_iff.mp h)
  | join l r _ joined ih =>
    simp only [List.mem_append,List.mem_cons,or_imp,forall_and,forall_eq] at *
    exact ⟨ih.1,merge joined ih.2.1 ih.2.2.1,ih.2.2.2⟩

private theorem GoodRow.delivered
    {xs : List (Device.Row (Time s) (ProjectedWrite r s (.rwg caps)) (.rwg caps))}
    (clean : ∀ a ∈ xs, GoodRow a) (prior : Word) :
    ∀ a ∈ Device.stream prior xs, GoodRow a := by
  induction xs generalizing prior with
  | nil => simp [Device.stream]
  | cons a xs ih =>
    rw [Device.stream,List.forall_mem_cons]
    obtain ⟨⟨op,eq,cmd⟩,ok⟩ := clean _ (.head _)
    refine ⟨⟨?_,ok⟩,ih (fun y hy => clean y (.tail _ hy)) _⟩
    change ∃ w, Device.emitted prior a = .peripheral w ∧ Command (.rwg caps) w
    cases cmd with
    | pdm => exact ⟨.pdmWrite (Device.pdmAfter prior a),by simp [Device.emitted,eq],.pdm⟩
    | strobe nz => exact ⟨_,by simp [Device.emitted,eq],.strobe nz⟩

theorem RwgDelivery.sound {i : BoardId r} {entry : Device.State} {exit k}
    {raw groups : List (ProjectedWrite r s k)}
    (delivery : RwgDelivery i entry exit k raw groups)
    (kind : k = .rwg caps) (source : ∀ w ∈ raw, SoundRF caps w) : ∀ w ∈ groups, SoundRF caps w := by
  cases delivery with
  | @delivered board grouped raw groups grouping collected final sorted =>
    cases kind
    intro w hw
    obtain ⟨row,hit,eq⟩ := List.mem_map.mp (collected ▸ List.mem_map_of_mem
      (f := fun w => ((toRow w).timed,w.captures,w.pdmMask,w.parked,w.call)) hw)
    simp only [Prod.mk.injEq] at eq
    have clean : ∀ x ∈ raw.map toRow, GoodRow x := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      have known := source _ hz
      refine ⟨⟨_,rfl,known.1⟩,?_⟩
      simpa only [toRow,List.forall_mem_singleton] using known
    obtain ⟨⟨op,kind,cmd⟩,members⟩ :=
      GoodRow.delivered (GoodRow.group grouping clean) entry.pdm row hit
    have payload := congrArg TimedOp.payload eq.1
    rw [kind] at payload
    have word : op = w.timed.payload := IslandOp.peripheral.inj payload
    rw [word] at cmd
    refine ⟨cmd,?_,?_⟩
    · rw [← eq.2.2.2.2]
      exact (members _ (List.head_mem row.present)).2.1
    rw [← eq.2.1]
    intro x hx
    obtain ⟨z,hz,hx⟩ := List.mem_flatMap.mp hx
    exact (members z hz).2.2 _ hx

theorem BoardProjection.soundRF {i : BoardId r} {t : UserTrace r {schema := s} (Time s)}
    {entry exit : BoardCarry r s} {groups}
    (p : BoardProjection i t entry groups exit)
    (kind : r.boards[i].kind = .rwg caps)
    (clean : CleanLanes caps entry.lanes)
    (only : ∀ e ∈ t.events.zipIdx, RFInput i e) :
    ∀ w ∈ groups, SoundRF caps w := by
  obtain ⟨raw,last,run,delivery⟩ := p.pdm kind
  exact delivery.sound kind (run.sound kind clean only)

theorem Capture.Controls.valid {x : Capture s} (ok : x.Controls) (b : Binding s)
    (i : Fin 11) (ctrl : i = 1 ∨ i = 6) :
    validControl x.caps.maxRampOrder.val (x.concrete b).rows[i] := by
  rcases ctrl with rfl|rfl
  · have h := ok.fte b
    change validControl _ (x.reloadF.elim x.fte (·.eval b)) = true
    cases e : x.reloadF <;> rw [e] at h <;> exact h
  have h := ok.ape b
  change validControl _ (x.reloadA.elim x.ape (·.eval b)) = true
  cases e : x.reloadA <;> rw [e] at h <;> exact h

end CatSeq.Source
