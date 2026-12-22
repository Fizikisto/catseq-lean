import RTMQ.Dialect.Board.Operation

/-! Board-only same-cycle edits shared by channel and realtime projection. -/
namespace RTMQ.IR
open RTMQ.Spec

structure RwgCommit {rig : Rig} (board : BoardId rig) where
  (parUpd ioUpdate markMask markValue : BitVec 4 := 0)
  commitTarget : Option (Fin 128) := none

def RwgCommit.mark (p : Fin 4) (high : Bool) : RwgCommit board :=
  let mask : BitVec 4 := 1 <<< p.val
  {markMask := mask, markValue := if high then mask else 0}

def commitTogether (updates : List (RwgCommit board)) : Except String RwgOp := do
  let mut c : RwgCommit board := {}
  for u in updates do
    if (c.markValue ^^^ u.markValue) &&& c.markMask &&& u.markMask != 0 then
      throw "conflicting RWG mark commands"
    c := ⟨c.parUpd ||| u.parUpd, c.ioUpdate ||| u.ioUpdate,
          c.markMask ||| u.markMask, c.markValue ||| (u.markValue &&& u.markMask), none⟩
  return .rwgCommit c.parUpd c.ioUpdate c.markMask c.markValue

/-- Compose a masked PDM edit in the physical issue group. Overlapping edits
    must agree. Bits outside the edit retain the incoming board state. -/
def mergePdm (prior touched mask value : Word) : Except String Word :=
  if (prior ^^^ value) &&& touched &&& mask != 0 then .error "conflicting same-port PDM commands"
  else .ok ((prior &&& ~~~mask) ||| (value &&& mask))

/-- A compatible edit installs the requested fields, preserves every
    untouched bit, and respects all earlier edits in this issue group. -/
theorem mergePdm_fields (prior touched mask value : Word)
    (compatible : (prior ^^^ value) &&& touched &&& mask = 0) :
    ∃ out, mergePdm prior touched mask value = .ok out ∧
      out &&& mask = value &&& mask ∧ out &&& ~~~mask = prior &&& ~~~mask ∧
      out &&& touched = prior &&& touched := by
  refine ⟨(prior &&& ~~~mask) ||| (value &&& mask), ?_, ?_, ?_, ?_⟩
  · simp [mergePdm, compatible]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro bit inRange
    have h := congrArg (fun x : Word => x[bit]) compatible
    simp [inRange] at h ⊢
    cases hm : mask[bit] <;> cases ht : touched[bit] <;> simp_all

private def mergeMask (mk : BitVec n → BitVec n → α) (m v p w : BitVec n) : Except String α :=
  if m &&& p == 0 then .ok (mk (m ||| p) ((v &&& m) ||| (w &&& p)))
  else .error "same-cycle pin collision"

def mergeOps (i : BoardId rig) : (k : BoardKind) → BoardOp k → BoardOp k → Except String
    (BoardOp k)
  | .master, .ttlWrite m v, .ttlWrite p w => mergeMask MasterOp.ttlWrite m v p w
  | .rsp, .extDio m v, .extDio p w => mergeMask RspOp.extDio m v p w
  | .rwg _, .ttlWrite m v, .ttlWrite p w => mergeMask RwgOp.ttlWrite m v p w
  | .rwg _, .rwgCommit a b c d, .rwgCommit e f g h =>
    commitTogether (board := i) [⟨a, b, c, d, none⟩, ⟨e, f, g, h, none⟩]
  | _, _, _ => .error "incompatible same-cycle operations"

/-- Flag-CSR AMK equality concerns the resulting register only. A merged
    instruction issues one trigger, while sequential writes issue two. -/
private theorem masked_disjoint (old m v p w : Word) (disjoint : m &&& p = 0) :
    let result := masked old (m ||| p) ((v &&& m) ||| (w &&& p))
    result = masked (masked old m v) p w ∧ result = masked (masked old p w) m v := by
  dsimp only
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro bit inRange
  all_goals
    have apart := congrArg (fun x : Word => x[bit]) disjoint
    simp [masked, inRange] at apart ⊢
    cases hm : m[bit] <;> cases hp : p[bit] <;> simp_all

/-- Disjoint TTL edits give the same AMK register value in either order. -/
theorem mergeOps_masterTtl_masked (i : BoardId rig) (old m v p w : Word)
    (disjoint : m &&& p = 0) :
    ∃ mask value, mergeOps i .master (.ttlWrite m v) (.ttlWrite p w) = .ok (.ttlWrite mask value) ∧
      masked old mask value = masked (masked old m v) p w ∧
      masked old mask value = masked (masked old p w) m v := by
  refine ⟨m ||| p, (v &&& m) ||| (w &&& p), ?_, ?_⟩
  · change (if m &&& p == 0 then _ else _) = _
    exact ite_eq_left (beq_iff_eq.mpr disjoint)
  exact masked_disjoint old m v p w disjoint

/-- The operation accumulated at one physical Master key. The incoming
latch need not be zero. A collision fails at exactly the production merge. -/
def mergeTtlGroup (m v : Word) :
    List (Word × Word) → Except String (Word × Word)
  | [] => .ok (m,v)
  | (p,w) :: xs => match mergeMask Prod.mk m v p w with
    | .ok (u,z) => mergeTtlGroup u z xs
    | .error e => .error e

theorem mergeTtlGroup_step (i : BoardId r) (m v p w : Word) (xs : List (Word × Word)) :
    mergeTtlGroup m v ((p,w) :: xs) =
      match mergeOps i .master (.ttlWrite m v) (.ttlWrite p w) with
      | .ok (.ttlWrite u z) => mergeTtlGroup u z xs
      | .error e => .error e
      | .ok _ => .error "unexpected TTL result" := by
  rw [mergeTtlGroup]
  have step : mergeOps i .master (.ttlWrite m v) (.ttlWrite p w) =
      mergeMask MasterOp.ttlWrite m v p w := rfl
  rw [step]
  unfold mergeMask
  by_cases ok : (m &&& p == 0) = true
  · rw [ite_eq_left ok,ite_eq_left ok]
  · rw [ite_eq_right ok,ite_eq_right ok]

theorem mergeTtlGroup_sound (old m v : Word)
    (xs : List (Word × Word)) (out : Word × Word)
    (h : mergeTtlGroup m v xs = .ok out) :
    masked old out.1 out.2 =
      xs.foldl (fun z x => masked z x.1 x.2) (masked old m v) ∧
    out.1 = xs.foldl (fun z x => z ||| x.1) m := by
  induction xs generalizing m v with
  | nil => simp [mergeTtlGroup] at h; subst out; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨p,w⟩ := x
    rw [mergeTtlGroup] at h
    unfold mergeMask at h
    by_cases ok : (m &&& p == 0) = true
    · rw [ite_eq_left ok] at h
      have eq := (masked_disjoint old m v p w (beq_iff_eq.mp ok)).1
      rw [List.foldl_cons, List.foldl_cons]
      dsimp only
      rw [← eq]
      exact ih _ _ h
    · rw [ite_eq_right ok] at h; contradiction

/-- RWG TTL masks and values are zero-extended exactly as in RwgOp.lower. -/
theorem mergeOps_rwgTtl_masked (i : BoardId rig) (caps : RwgCaps) (old : Word)
    (m v p w : BitVec 4) (disjoint : m &&& p = 0) :
    ∃ mask value, mergeOps i (.rwg caps) (.ttlWrite m v) (.ttlWrite p w) = .ok (.ttlWrite mask value) ∧
      masked old (mask.zeroExtend 32) (value.zeroExtend 32) =
        masked (masked old (m.zeroExtend 32) (v.zeroExtend 32)) (p.zeroExtend 32) (w.zeroExtend 32) ∧
      masked old (mask.zeroExtend 32) (value.zeroExtend 32) =
        masked (masked old (p.zeroExtend 32) (w.zeroExtend 32)) (m.zeroExtend 32) (v.zeroExtend 32) := by
  refine ⟨m ||| p, (v &&& m) ||| (w &&& p), ?_, ?_⟩
  · change (if m &&& p == 0 then _ else _) = _
    exact ite_eq_left (beq_iff_eq.mpr disjoint)
  simp only [BitVec.zeroExtend, BitVec.setWidth_or, BitVec.setWidth_and]
  apply masked_disjoint
  rw [← BitVec.setWidth_and, disjoint]
  rfl

/-- EXT_DIO direction bits 5 and 13 follow the same masks as data bits.
    Every bit outside both masks, including an unselected direction, survives. -/
theorem mergeOps_rspExtDio_masked (i : BoardId rig) (old m v p w : Word)
    (disjoint : m &&& p = 0) :
    ∃ mask value, mergeOps i .rsp (.extDio m v) (.extDio p w) = .ok (.extDio mask value) ∧
      masked old mask value = masked (masked old m v) p w ∧
      masked old mask value = masked (masked old p w) m v ∧
      masked old mask value &&& ~~~(m ||| p) = old &&& ~~~(m ||| p) := by
  obtain ⟨vw, wv⟩ := masked_disjoint old m v p w disjoint
  refine ⟨m ||| p, (v &&& m) ||| (w &&& p), ?_, vw, wv, ?_⟩
  · change (if m &&& p == 0 then _ else _) = _
    exact ite_eq_left (beq_iff_eq.mpr disjoint)
  apply BitVec.eq_of_getLsbD_eq
  intro bit inRange
  cases hm : m[bit] <;> cases hp : p[bit] <;> simp [masked, inRange, hm, hp]

theorem mergeOps_rspExtDio_collision (i : BoardId rig) (m v p w : Word)
    (overlap : m &&& p ≠ 0) :
    mergeOps i .rsp (.extDio m v) (.extDio p w) = .error "same-cycle pin collision" := by
  change (if m &&& p == 0 then _ else _) = _
  exact ite_eq_right (fun h => overlap (beq_iff_eq.mp h))

theorem mergeOps_rwgTtl_collision (i : BoardId rig) (caps : RwgCaps) (m v p w : BitVec 4)
    (overlap : m &&& p ≠ 0) :
    mergeOps i (.rwg caps) (.ttlWrite m v) (.ttlWrite p w) = .error "same-cycle pin collision" := by
  change (if m &&& p == 0 then _ else _) = _
  exact ite_eq_right (fun h => overlap (beq_iff_eq.mp h))

end RTMQ.IR
