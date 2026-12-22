import Pipeline.RTMQ.Host.Registers

open CatSeq Conversion.CatSeqToRTMQ.Host
namespace Pipeline.RTMQ.Host.Coherent
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source IslandScheduler ImageReplay

variable {s : Schema} {caps : RwgCaps} {b : Binding s} {zero : Int} {cs : Captures s}
    {items past future : List (Item s)} {x : Item s} {cal : Calendar Work}
    {args : Operands} {emit : Row → List Instr}

/-- The read/write facts of the actual allocation record. -/
structure CalendarProof (caps : RwgCaps) (cs : Captures s) (b : Binding s) (zero : Int)
    (cal : Calendar Work) (items : List (Item s))
    (emit : Row → List Instr) : Prop extends Clock b zero cal items where
  sources : ∀ a ∈ cal.allocations, SourceRow caps cs a
  images : ∀ i ∈ items, RowImage cs b i.1 (emit i.1)
  plan : ∃ varying book leases sites rows last,
    Allocated 0 cal caps varying book leases sites rows last ∧ cal.allocations.Perm rows

namespace CalendarProof

variable (p : CalendarProof caps cs b zero cal (past ++ x::future) emit)

include p in
theorem fixed {ws} (payload : x.1.payload = .words ws) : emit x.1 = ws :=
  (p.images x (List.mem_append_right _ (.head _))).unique (.fixed _ payload)

include p in
theorem tone (state : RwgState caps) (t : ToneRow) (pay : x.1.payload = .tone [t])
    (values : ∀ key (lane : Fin 128) (c : Capture s) vars, cs[(key,lane.val)]? = some (c,vars) →
      args key lane = c.concrete b)
    (ready : (state.portReady.getD (t.lane.val/32) 0 : Int) ≤ zero + begins b x) :
    Form cs b x (zero + begins b x) state
      {state with tones := stageRow args state.tones x.1.allocation}
      (held b zero past) (held b zero (past ++ [x])) [] ∧
    Action (zero + begins b x) (emit x.1) state
      {state with tones := stageRow args state.tones x.1.allocation}
      (held b zero past) (held b zero (past ++ [x])) [] := by
  have here : x ∈ past ++ x::future := List.mem_append_right _ (.head _)
  have mem := p.toClock.member here
  have src := p.sources _ mem
  obtain ⟨_,_,_,_,_,_,alloc,perm⟩ := p.plan
  have image := p.images x here
  generalize emit x.1 = words at image ⊢
  cases image with
  | fixed _ h => rw [pay] at h; contradiction
  | tone c vars r hit amp h =>
    rw [pay] at h
    have eq : t = rowAt (c.concrete s.lowerBinding) r := List.cons.inj (Work.tone.inj h) |>.1
    subst t
    have legal := src.legal pay hit b
    have valid : Rwg.Legal caps (rowAt (c.concrete b) r) := legal
    have selected : x.1.allocation.selects r.lane := .inr ⟨_,pay,rfl⟩
    have op := values _ r.lane _ _ hit
    have out : stageRow args state.tones x.1.allocation =
        Rwg.store state.tones (rowAt (c.concrete b) r) := by
      simp only [stageRow,CalendarEntry.allocation,pay,rowAt,op]
    rw [out]
    have adv := held.selected (b := b) (zero := zero) p.toClock.prior selected
    have selectOk : (rowAt (c.concrete b) r).narrowLiteral = false → r.select = false →
        ∀ u m ready, held b zero past u m ready → retains r.lane u :=
      fun _ omitted _ _ _ live => p.toClock.cursor alloc perm pay omitted live
    refine ⟨.tone _ ?_ valid selectOk adv ready,Action.row _ _ _ _ _ valid selectOk adv ready⟩
    intro work result
    rw [pay,recover] at result
    simp only [List.mapM_cons,List.mapM_nil] at result
    erw [hit] at result
    obtain ⟨parts,first,done⟩ := Block.bind_ok result
    obtain ⟨ws,made,tail⟩ := Block.bind_ok first
    cases tail
    cases done
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    exact row_form c b r amp made

include p in
theorem select (state : RwgState caps) (lane : Fin 128)
    (pay : x.1.payload = .words [selectBank fteAddr lane.val]) :
    Action (zero + begins b x) (emit x.1) state state
      (held b zero past) (held b zero (past ++ [x])) [] := by
  rw [p.fixed pay]
  exact Action.select state lane _ _ (held.selected p.toClock.prior (.inl pay)) _

include p in
theorem load (state : RwgState caps) (j : Reg) (v : Word)
    (pay : x.1.payload = .words (loadImm j v))
    (lo : 2 ≤ j.toNat) (hi : j.toNat < fixedGprLimit) :
    Action (zero + begins b x) (emit x.1) state state
      (held b zero past) (held b zero (past ++ [x])) [] := by
  rw [p.fixed pay]
  exact Action.load state j v _ _ _ lo hi (held.load p.toClock.prior pay)


def Loads (cal : Calendar Work) (key : Nat) (j : Reg) (v : Word) :=
  ∃ a ∈ cal.allocations, a.payload = .words (loadImm j v) ∧ a.due.b = key

/-- The only two encodings of the Host update mask: operands available
without setup, or the shared mask and value load in the final calendar. -/
inductive Mask (caps : RwgCaps) (cal : Calendar Work) (key : Nat) (v : Word) :
    AmkMask → AmkSrc → Prop where
  | direct (valid : ∀ s : Rwg.Machine caps,
      Straight.maskValue s m = some v ∧ Straight.sourceValue s a = some v) : Mask caps cal key v m a
  | shared (pool : j ∈ ([6,8,10,16] : List Reg))
      (lo : Loads cal key j v) : Mask caps cal key v (.reg j) (.reg j)

include p in
theorem arguments {m v a} (encoding : Mask caps cal x.1.start.b v m a)
    (s : Straight.State (RwgState caps)) (live : (held b zero past).holds s)
    (now : s.wallClock = (zero + begins b x).toNat) :
    Straight.maskValue s m = some v ∧ Straight.sourceValue s a = some v := by
  cases encoding with
  | direct valid => exact valid s
  | shared pool lo =>
    obtain ⟨u,hu,pay,due⟩ := lo
    obtain ⟨_,_,_,_,_,_,alloc,perm⟩ := p.plan
    have bounds : ∀ r ∈ ([6,8,10,16] : List Reg), 2 ≤ r.toNat ∧ r.toNat < fixedGprLimit := by decide
    have loaded := p.toClock.read alloc perm (perm.mem_iff.mp hu) pay due live
    have read := loaded.read (s := s) (bounds _ pool).1 (bounds _ pool).2 (Nat.le_of_eq now.symm)
    exact ⟨read,read⟩

private theorem nextLive {w : Instr} (word : x.1.payload = .words [w])
    (passive : selectorNeutral w) :
    ∀ c m r, held b zero past c m r → held b zero (past ++ [x]) c m r := by
  apply held.silent
  · intro lane sel
    rcases sel with eq|⟨_,eq,_⟩ <;> change x.1.payload = _ at eq <;> rw [word] at eq
    · cases eq
      contradiction
    contradiction
  intro j
  rintro ⟨v,pay⟩
  unfold loadImm at pay
  split at pay <;> simp [CalendarEntry.allocation,word,loadWord] at pay
  subst w
  contradiction

private theorem extend {state out : RwgState caps} {a z : Live} {t code obs}
    (effect : Action t code state out a a obs)
    (live : ∀ c m r, a c m r → z c m r) : Action t code state out a z obs := by
  intro s hs fresh board clock held room
  obtain ⟨u,run,after,ok,trace⟩ := effect s hs fresh board clock held room
  exact ⟨u,run,after,live _ _ _ ok,trace⟩

def strobeWord (marks : Word) (ports : BitVec 4) :=
  masked (marks <<< 16) (sbgBits ports 0 0) (sbgBits ports 0 0)

include p in
theorem strobe (state : RwgState caps) {ports m a}
    (pay : x.1.payload = .words [.amk sbgAddr m a .next])
    (encoding : Mask caps cal x.1.start.b (sbgBits ports 0 0) m a)
    (nonzero : ports ≠ 0)
    (marks : state.marks &&& 15 = state.marks)
    (owned : state.marks &&& ~~~state.markOwned = 0)
    (unused : state.ttl &&& state.markOwned = 0)
    (ready : ∀ i : Fin 4, ports.getLsbD i.val → state.strobeReady[i] ≤ (zero + begins b x).toNat) :
    let t := (zero + begins b x).toNat
    Action (zero + begins b x) (emit x.1) state (Rwg.sample state t ports 0 0 0)
      (held b zero past) (held b zero (past ++ [x]))
      (captures caps state.tones t ports (strobeWord state.marks ports)) := by
  intro t
  have nz : sbgBits ports 0 0 ≠ 0 := by
    exact (by decide : ∀ v : BitVec 4, v ≠ 0 → sbgBits v 0 0 ≠ 0) ports nonzero
  have same : Rwg.updateMarks state.marks 0 0 = state.marks := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Rwg.updateMarks,masked,hi]
    exact fun _ => (by decide : ∀ j : Fin 32, (4294967295#32).getLsbD j.val = true) ⟨i,hi⟩
  have positive := p.base x (List.mem_append_right _ (.head _))
  have stamp : (t : Int) = zero + begins b x := by
    unfold t begins
    omega
  rw [p.fixed pay,← stamp]
  apply extend _ (nextLive pay rfl)
  apply Action.strobe state t ports 0 0 0 _ m a nz marks _ unused _ _ (p.arguments encoding)
  · rwa [same]
  · rw [same];simp
  · simpa using ready


include p in
theorem pdm (state : RwgState caps) (v : Word)
    (pay : x.1.payload = .words [.clo pdmAddr (v.extractLsb' 0 20) .next])
    (upper : v.extractLsb' 20 12 = 0) :
    Action (zero + begins b x) (emit x.1) state {state with pdm := v &&& 0x7777}
      (held b zero past) (held b zero (past ++ [x]))
      [⟨(zero + begins b x).toNat,.pdm (v &&& 0x7777)⟩] := by
  have positive := p.base x (List.mem_append_right _ (.head _))
  rw [p.fixed pay]
  apply extend _ (nextLive pay rfl)
  have act := Action.pdm state v (held b zero past) (zero + begins b x).toNat true (fun _ => upper)
  simpa only [↓reduceIte,List.length_nil,Int.natCast_zero,Int.sub_zero,List.nil_append,
    Int.toNat_of_nonneg (show 0 ≤ zero + begins b x by unfold begins;omega)] using act

theorem pdmPair {y : Item s}
    (p : CalendarProof caps cs b zero cal (past ++ x::y::future) emit)
    (state : RwgState caps) (v : Word)
    (hi : x.1.payload = .words [.chi pdmAddr (v.extractLsb' 20 12)])
    (lo : y.1.payload = .words [.clo pdmAddr (v.extractLsb' 0 20) .next])
    (adj : begins b x + 1 = begins b y) :
    Action (zero + begins b x) (emit x.1 ++ emit y.1) state {state with pdm := v &&& 0x7777}
      (held b zero past) (held b zero (past ++ [x,y]))
      [⟨(zero + begins b y).toNat,.pdm (v &&& 0x7777)⟩] := by
  have positive := p.base x (List.mem_append_right _ (.head _))
  have later : CalendarProof caps cs b zero cal ((past ++ [x]) ++ y::future) emit := by
    simpa using p
  rw [p.fixed hi,later.fixed lo,show past ++ [x,y] = (past ++ [x]) ++ [y] by simp]
  apply extend
  · have time : ((zero + begins b y).toNat : Int) - 1 = zero + begins b x := by
      unfold begins at *
      omega
    have act := Action.pdm state v (held b zero past) (zero + begins b y).toNat false (by simp)
    simpa only [Bool.false_eq_true,↓reduceIte,List.length_singleton,Int.natCast_one,time] using act
  intro c m r live
  apply nextLive lo rfl _ _ _
  apply held.silent _ _ c m r live
  · intro lane
    simp [Allocation.selects,CalendarEntry.allocation,hi,selectBank]
  · intro j
    rintro ⟨v,pay⟩
    unfold loadImm at pay
    split at pay <;> simp [CalendarEntry.allocation,hi,loadWord] at pay

end CalendarProof
end Pipeline.RTMQ.Host.Coherent
