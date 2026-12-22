import RTMQ.Analysis.DeviceTrace

/-! Digital control history of a running SBG. The machine snapshots staging
rows. A zero reload flag means continuity, even if a different word is
present in SRAM. We record the last actual load, never a prediction of a
free-running coefficient at the next boundary. -/
namespace RTMQ.Lowering.ImageReplay.Active
open RTMQ.Spec RTMQ.IR

abbrev Rows := Vector Word 11

structure Axis where
  order : Nat
  scale : BitVec 3
  loaded : Fin 4 → Option (Nat × Word)

def Axis.apply (old : Axis) (t : Nat) (ctrl : Word) (data : Fin 4 → Word) : Axis :=
  { order := if ctrl.getLsbD 24 then derivativeOrder ctrl else old.order
    scale := if ctrl.getLsbD 24 then ctrl.extractLsb' 20 3 else old.scale
    loaded := fun j => if ctrl.getLsbD (28+j.val) then some (t,data j) else old.loaded j }

structure Lane where
  freq : Axis
  amp : Axis
  phaseReset : Option (Nat × Word)
  offset : Word

def Lane.apply (prior : Lane) (t : Nat) (rows : Rows) : Lane :=
  let reset := rows[1].getLsbD 4
  { freq := prior.freq.apply t rows[1] fun j => rows[2+j.val]'(by omega)
    amp := prior.amp.apply t rows[6] fun j => rows[7+j.val]'(by omega)
    phaseReset := if reset then some (t,rows[0]) else prior.phaseReset
    offset := if reset then 0 else rows[0] }

def onLane (update : α → Nat → Rows → α) (p : Fin 4) (i : Fin 32) (x : α) (e : Event) : α :=
  match e.output with
  | .capture q lanes =>
    if p = q then (lanes[i.val]?).elim x (update x e.cycle) else x
  | _ => x

def run (p : Fin 4) (i : Fin 32) (x : Lane) (es : List Event) :=
  es.foldl (onLane Lane.apply p i) x

theorem append (p : Fin 4) (i : Fin 32) (x : Lane) (es fs : List Event) :
    run p i x (es ++ fs) = run p i (run p i x es) fs :=
  List.foldl_append

theorem coefficient (x : Axis) (t : Nat) (ctrl : Word) (data : Fin 4 → Word) (j : Fin 4) :
    (x.apply t ctrl data).loaded j =
    if ctrl.getLsbD (28+j.val) then some (t,data j) else x.loaded j := rfl

theorem install (x : Axis) (t : Nat) (ctrl : Word) (data : Fin 4 → Word) :
    let a := x.apply t ctrl data
    (a.order,a.scale) = if ctrl.getLsbD 24 then (derivativeOrder ctrl,ctrl.extractLsb' 20 3)
      else (x.order,x.scale) := by
  simp only [Axis.apply]
  split <;> rfl

def laneId (p : Fin 4) (i : Fin 32) : Fin 128 := ⟨32*p.val+i.val,by omega⟩

theorem lane_get (caps : RwgCaps) (table : ToneTable) (p : Fin 4) (i : Fin 32)
    (supported : i.val < caps.tonesPerPort) :
    (lanes caps table p)[i.val]? = some (Rwg.slice table (laneId p i)) := by
  have h : i.val < min caps.tonesPerPort 32 := by omega
  simp [lanes,h,List.getElem_range,laneId,Nat.mod_eq_of_lt i.isLt]

theorem visit (update : α → Nat → Rows → α) (caps : RwgCaps) (table : ToneTable) (p : Fin 4) (i : Fin 32)
    (supported : i.val < caps.tonesPerPort) (t : Nat) (ports : BitVec 4)
    (ps : List (Fin 4)) (unique : ps.Nodup) (x : α) :
    (ps.filterMap (capture caps table t ports)).foldl (onLane update p i) x =
      if p ∈ ps ∧ ports.getLsbD p.val then update x t (Rwg.slice table (laneId p i)) else x := by
  induction ps generalizing x with
  | nil => simp
  | cons q ps ih =>
    obtain ⟨away,dist⟩ := List.nodup_cons.mp unique
    rw [List.filterMap_cons]
    unfold capture at *
    cases h : ports.getLsbD q.val with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      rw [ih dist]
      by_cases eq : p = q
      · subst p; simp only [h,Bool.false_eq_true,and_false,↓reduceIte]
      · simp [eq]
    | true =>
      simp only [↓reduceIte]
      change (ps.filterMap _).foldl (onLane update p i) (onLane update p i x ⟨t,.capture q _⟩) = _
      rw [ih dist]
      by_cases eq : p = q
      · simp [onLane,eq,h,away,lane_get caps table q i supported]
      · simp [onLane,eq]

theorem at_strobe (caps : RwgCaps) (table : ToneTable) (p : Fin 4) (i : Fin 32)
    (supported : i.val < caps.tonesPerPort) (t : Nat) (ports : BitVec 4) (ctrl : Word) (x : Lane) :
    run p i x (captures caps table t ports ctrl) =
      if ports.getLsbD p.val then x.apply t (Rwg.slice table (laneId p i)) else x := by
  have trace := visit Lane.apply caps table p i supported t ports (List.finRange 4)
    (by decide) x
  simp only [List.mem_finRange,true_and] at trace
  exact trace

/-- An implemented lane's sampled rows and both hardware protection deadlines. -/
structure Latched where
  captured : Option Rows
  writeAt : Nat
  strobeAt : Nat

def latched (x : RwgState caps) (p : Fin 4) (i : Fin 32) : Latched :=
  ⟨x.captured[laneId p i],x.portReady[p],x.strobeReady[p]⟩

def latch (_ : Latched) (t : Nat) (rows : Rows) : Latched :=
  ⟨some rows,t+parUpdCycles,t+parUpdCycles⟩

theorem latched_sample (x : RwgState caps) (p : Fin 4) (i : Fin 32)
    (supported : i.val < caps.tonesPerPort) (t : Nat) (ports : BitVec 4) (ctrl : Word) :
    latched (Rwg.sample x t ports 0 0 0) p i =
      (captures caps x.tones t ports ctrl).foldl (onLane latch p i) (latched x p i) := by
  have h := visit latch caps x.tones p i supported t ports (List.finRange 4) (by decide) (latched x p i)
  simp only [List.mem_finRange,true_and] at h
  refine Eq.trans ?_ h.symm
  have port : (laneId p i).val / 32 = p.val := by unfold laneId; simp; omega
  have lane : (laneId p i).val % 32 = i.val := by unfold laneId; simp
  cases sel : ports.getLsbD p.val <;> simp at sel <;> simp [latched,latch,Rwg.sample,port,lane,sel,supported]

private theorem decode (w : Word) :
    let f := w.extractLsb' 25 3
    derivativeOrder w =
      if f.getLsbD 2 then 3 else if f.getLsbD 1 then 2 else if f.getLsbD 0 then 1 else 0 := by
  simp only [derivativeOrder,BitVec.getLsbD_extractLsb']
  rfl

theorem mode {limit : Nat} {w : Word} (ok : validControl limit w) :
    let n := (w.extractLsb' 25 3).toNat
    (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4) ∧
      derivativeOrder w = (if n = 4 then 3 else n) ∧ derivativeOrder w ≤ limit := by
  simp only [validControl,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  have bits := ok.1.1
  have bound := ok.1.2
  simp only [beq_iff_eq] at bound
  rw [decode]
  have aux : ∀ v : BitVec 3, [0,1,2,4].contains v.toNat →
      (v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 4) ∧
      (if v.getLsbD 2 then 3 else if v.getLsbD 1 then 2 else if v.getLsbD 0 then 1 else 0) =
      (if v.toNat = 4 then 3 else v.toNat) := by decide
  exact ⟨(aux _ bits).1,(aux _ bits).2,(aux _ bits).2.symm ▸ bound⟩

end RTMQ.Lowering.ImageReplay.Active
