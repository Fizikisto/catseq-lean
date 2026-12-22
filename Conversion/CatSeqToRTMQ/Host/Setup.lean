import Conversion.CatSeqToRTMQ.Schedule.RF
import RTMQ.Conversion.BoardToSchedule.RwgSparse

namespace CatSeq.Source
open RTMQ.IR RTMQ.Spec Template
variable {s : Schema}

def Capture.concrete (x : Capture s) (b : Binding s) : ToneSpec :=
  { pof := x.pof.eval b, ft0 := x.ftw.eval b, ap0 := x.ap0.eval b
    fte := x.reloadF.elim x.fte (·.eval b), ape := x.reloadA.elim x.ape (·.eval b)
    ft1 := x.frequency.elim 0 (fun f => (f.eval b).2)
    ap1 := x.amplitude.elim 0 (fun a => (a.eval b).2.truncate 20) }

end CatSeq.Source

namespace Conversion.CatSeqToRTMQ.Host
open RTMQ.IR RTMQ.Spec CatSeq CatSeq.Template CatSeq.Source
variable {s : Schema}

/-- Only the immediate can depend on a shot. The destination and flow are
fixed by lowering, even when the entire immediate becomes zero. -/
inductive Setup (s : Schema) where
  | fixed (instr : Instr)
  | chi (addr : CsrAddr) (high : Operand s (BitVec 12))
  | clo (addr : CsrAddr) (low : Operand s (BitVec 20)) (flow : Flow)

def Setup.eval (b : Binding s) : Setup s → Instr
  | .fixed i => i
  | .chi a x => .chi a (x.eval b)
  | .clo a x f => .clo a (x.eval b) f

private def wide (c : Capture s) (a : CsrAddr) : Option (Operand s Word) :=
  if a == ft0Addr then some c.ftw
  else if a == ft1Addr then c.frequency.map (·.map Prod.snd)
  else if a == ap1Addr then c.amplitude.map (·.map Prod.snd)
  else if a == fteAddr then c.reloadF
  else if a == apeAddr then c.reloadA
  else none

/-- A wide operand is indivisible. Host relocates its two immediate slots,
Onboard reserves the high cycle and installs one full word on the low cycle. -/
inductive Materialization (s : Schema) where
  | fixed (instr : Instr)
  | wide (addr : CsrAddr) (value : Operand s Word)
  | narrow (addr : CsrAddr) (value : Operand s (BitVec 20))

namespace Materialization

def cost : Materialization s → Nat
  | .wide .. => 2
  | _ => 1

def slots : Materialization s → List (Setup s)
  | .fixed w => [.fixed w]
  | .wide a v => [.chi a (v.map (·.extractLsb' 20 12)),.clo a (v.map (·.truncate 20)) .next]
  | .narrow a v => [.clo a v .next]

theorem accounted (xs : List (Materialization s)) :
    (xs.flatMap slots).length = (xs.map cost).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [slots,cost,ih] <;> omega

theorem wide_slots (a : CsrAddr) (v : Operand s Word) (b : Binding s) :
    (slots (.wide a v)).map (Setup.eval b) = writeWord a (v.eval b) := by
  simp [slots,Setup.eval,Operand.map,writeWord,BitVec.truncate,BitVec.extractLsb']

theorem narrow_slots (a : CsrAddr) (v : Operand s (BitVec 20)) (b : Binding s) :
    (slots (.narrow a v)).map (Setup.eval b) = [.clo a (v.eval b) .next] := rfl

def foldConstant (x : Materialization s) : List (Materialization s) :=
  match x with
  | .wide a v => if invariant s v.keys then (writeWord a (v.eval s.lowerBinding)).map fixed else [x]
  | .narrow a v => if invariant s v.keys then [.fixed (.clo a (v.eval s.lowerBinding) .next)] else [x]
  | .fixed _ => [x]

private theorem constant (v : Operand s α) (h : invariant s v.keys) (b : Binding s) :
    v.eval s.lowerBinding = v.eval b :=
  v.stable _ _ (invariant_agree h _ _)

theorem fold_sound (x : Materialization s) (b : Binding s) :
    (x.foldConstant.flatMap slots).map (Setup.eval b) = x.slots.map (Setup.eval b) := by
  cases x with
  | fixed => rfl
  | narrow a v =>
    simp only [foldConstant]
    split
    · rw [constant v ‹_› b]; rfl
    · simp
  | wide a v =>
    simp only [foldConstant]
    split
    · rw [constant v ‹_› b,wide_slots]
      rfl
    · simp

/-- Register delivery is another view of the same fields. One parameter
slot feeds a whole wide write, including when its high bits vanish. -/
def inputs : List (Materialization s) → List (CsrAddr × Operand s Word)
  | [] => []
  | .fixed _ :: xs => inputs xs
  | .wide a v :: xs => (a,v) :: inputs xs
  | .narrow a v :: xs => (a,v.map (·.zeroExtend 32)) :: inputs xs

theorem fold_charge (x : Materialization s) (b : Binding s) :
    (x.foldConstant.map cost).sum = x.cost ∧
    (x.foldConstant.flatMap slots).map (Setup.eval b) = x.slots.map (Setup.eval b) := by
  refine ⟨?_,fold_sound x b⟩
  have h := congrArg List.length (fold_sound x b)
  rw [List.length_map, List.length_map, accounted] at h
  rw [h]
  cases x <;> rfl

theorem inputs_stable (xs : List (Materialization s)) (a b : Binding s)
    (same : Agree ((inputs xs).flatMap (·.2.keys)) a b) :
    (inputs xs).map (·.2.eval a) = (inputs xs).map (·.2.eval b) := by
  apply List.map_congr_left
  intro v hv
  exact v.2.stable _ _ fun i hi => same i (List.mem_flatMap.mpr ⟨v,hv,hi⟩)

end Materialization

/-- Interpret the checked target row layout once, before budgeting. Reject
an unmatched immediate instead of letting a delivery backend guess its width. -/
private def planRows (c : Capture s) : List Instr → Except String (List (Materialization s))
  | [] => pure []
  | .chi a h :: .clo b l .next :: rest => do
    unless a == b do throw "mismatched RF pair"
    let pair := match wide c a with
      | some v => Materialization.foldConstant (.wide a v)
      | none => [.fixed (.chi a h),.fixed (.clo a l .next)]
    return pair ++ (← planRows c rest)
  | .clo a _ .next :: rest => do
    let value ← if a == ap0Addr then pure c.ap0 else if a == pofAddr then pure c.pof
      else throw "unexpected narrow RF row"
    return Materialization.foldConstant (.narrow a value) ++ (← planRows c rest)
  | (w@(.sfs ..)) :: rest => do return .fixed w :: (← planRows c rest)
  | _ => throw "invalid RF row layout"

def lowerRow (c : Capture s) (row : ToneRow) := planRows c row.words

def varyingRows (work : List (Materialization s)) : List CsrAddr :=
  work.filterMap fun
    | .wide a _ | .narrow a _ => some a
    | .fixed _ => none

def lowerCapture (c : Capture s) : Except String (List (Materialization s)) := do
  let spec : ToneSpec := {fte := c.fte, ape := c.ape}
  let some plan := RwgOp.lower c.caps (.rwgStage c.lane spec) 19
    | throw "unsupported RF capture"
  planRows c plan.words

theorem stop_slots (c : Capture s) (f : c.frequency = none) (a : c.amplitude = none) :
    planRows c (writeWord ft1Addr 0 ++ writeWord ap1Addr 0) =
      .ok ((writeWord ft1Addr 0 ++ writeWord ap1Addr 0).map Materialization.fixed) := by
  simp [planRows,wide,f,a,writeWord,ft1Addr,ft0Addr,ap1Addr]
  rfl

def rowAt (t : ToneSpec) (r : ToneRow) : ToneRow :=
  {r with value := t.rows[r.row]}

private def rowAddr (i : Fin 11) := pofAddr + BitVec.ofNat 8 i.val

private theorem wide_index (c : Capture s) (b : Binding s) (ok : c.AmpField)
    (i : Fin 11) (notP : i ≠ 0) (notA : i ≠ 7) :
    (wide c (rowAddr i)).elim (c.concrete s.lowerBinding).rows[i] (·.eval b) =
      (c.concrete b).rows[i] := by
  have cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by
    omega
  rcases cases with h|h|h|h|h|h|h|h|h <;> subst i
  · change c.reloadF.elim (c.reloadF.elim c.fte (·.eval s.lowerBinding)) (·.eval b) =
      c.reloadF.elim c.fte (·.eval b)
    cases c.reloadF <;> rfl
  · rfl
  · change (c.frequency.map (·.map Prod.snd)).elim
      (c.frequency.elim 0 (fun x => (x.eval s.lowerBinding).2)) (·.eval b) =
        c.frequency.elim 0 (fun x => (x.eval b).2)
    cases c.frequency <;> rfl
  · rfl
  · rfl
  · change c.reloadA.elim (c.reloadA.elim c.ape (·.eval s.lowerBinding)) (·.eval b) =
      c.reloadA.elim c.ape (·.eval b)
    cases c.reloadA <;> rfl
  · change (c.amplitude.map (·.map Prod.snd)).elim
      ((c.amplitude.elim (0#20) (fun x => (x.eval s.lowerBinding).2.truncate 20)).zeroExtend 32)
      (·.eval b) = (c.amplitude.elim (0#20) (fun x => (x.eval b).2.truncate 20)).zeroExtend 32
    cases h : c.amplitude with
    | none => rfl
    | some a => exact (ok a h b).symm
  · rfl
  · rfl

private def Format (r : ToneRow) : Prop := r.row = 0 ∨ r.row = 7 → r.narrowLiteral

private theorem formatted (t : ToneSpec) {r : ToneRow} (same : r.value = t.rows[r.row]) :
    Format r := by
  have shift (v : BitVec 20) : (v.zeroExtend 32) >>> 20 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_setWidth]
    change (v.toNat % 2^32) / 2^20 = 0
    omega
  intro small
  simp only [ToneRow.narrowLiteral,same]
  rcases small with h|h <;> simp only [h]
  · change (true && (t.pof.zeroExtend 32 >>> 20 == 0)) = true
    rw [shift];rfl
  · change (true && (t.ap0.zeroExtend 32 >>> 20 == 0)) = true
    rw [shift];rfl

private theorem narrowAt (c : Capture s) (b : Binding s) (r : ToneRow) :
    (rowAt (c.concrete b) r).narrowLiteral = (r.row == 0 || r.row == 7) := by
  by_cases h : r.row = 0 ∨ r.row = 7
  · rw [formatted (c.concrete b) (r := rowAt (c.concrete b) r) rfl h]
    simp [h]
  · simp_all [rowAt,ToneRow.narrowLiteral]

/-- In addition to the Host word equality, record where a complete operand
can be supplied by the register window. A selector is always literal. -/
def rowPrefix (r : ToneRow) :=
  if r.narrowLiteral || r.select then [selectBank fteAddr r.lane] else []

def RowForm (b : Binding s) (r : ToneRow) (xs : List (Materialization s)) : Prop :=
  xs = r.words.map .fixed ∨
    (∃ v : Operand s (BitVec 20), r.narrowLiteral = true ∧ (v.eval b).zeroExtend 32 = r.value ∧
      xs = (rowPrefix r).map .fixed ++ [.narrow (rowAddr r.row) v]) ∨
    (∃ v : Operand s Word, r.narrowLiteral = false ∧ v.eval b = r.value ∧
      xs = (rowPrefix r).map .fixed ++ [.wide (rowAddr r.row) v])

private theorem wide_form (c : Capture s) (b : Binding s) (a : CsrAddr) (v : Word)
    {xs : List (Materialization s)} (ok : planRows c (writeWord a v) = .ok xs) :
    let x := (wide c a).elim v (·.eval b)
    xs = (writeWord a x).map .fixed ∨
      ∃ u : Operand s Word, u.eval b = x ∧ xs = [.wide a u] := by
  simp only [writeWord,wordHigh,wordLow,planRows,beq_self_eq_true,↓reduceIte] at ok
  cases h : wide c a <;> rw [h] at ok
  · cases ok; exact .inl rfl
  · rename_i u
    cases ok
    simp only [List.append_nil,Materialization.foldConstant]
    split
    · left; rw [Materialization.constant u ‹_› b];rfl
    · exact .inr ⟨_,rfl,rfl⟩

private theorem prefix_form (c : Capture s) (i : Fin 128) (words : List Instr)
    {xs : List (Materialization s)}
    (ok : planRows c (selectBank fteAddr i :: words) = .ok xs) :
    ∃ ys, planRows c words = .ok ys ∧ xs = .fixed (selectBank fteAddr i) :: ys := by
  rw [selectBank,planRows] at ok
  obtain ⟨ys,h,k⟩ := Block.bind_ok ok
  cases k
  exact ⟨ys,h,rfl⟩

theorem row_form (c : Capture s) (b : Binding s) (r : ToneRow) (valid : c.AmpField)
    {xs : List (Materialization s)}
    (ok : lowerRow c (rowAt (c.concrete s.lowerBinding) r) = .ok xs) :
    RowForm b (rowAt (c.concrete b) r) xs := by
  unfold lowerRow ToneRow.words at ok
  unfold RowForm ToneRow.words rowPrefix
  rw [narrowAt] at ok ⊢
  split at ok
  · rename_i h
    rw [h]
    obtain ⟨ys,hp,rfl⟩ := prefix_form c _ _ ok
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h|h <;> simp only [rowAt,h] at hp ⊢
    · have e : ys = Materialization.foldConstant (.narrow pofAddr c.pof) ++ [] :=
        (Except.ok.inj hp).symm
      rw [e,List.append_nil,Materialization.foldConstant]
      split
      · left; rw [Materialization.constant c.pof ‹_› b]
        change [_, _] = [_, Materialization.fixed (.clo pofAddr (((c.pof.eval b).zeroExtend 32).truncate 20) .next)]
        simp
      · exact .inr (.inl ⟨c.pof,trivial,rfl,rfl⟩)
    · have e : ys = Materialization.foldConstant (.narrow ap0Addr c.ap0) ++ [] :=
        (Except.ok.inj hp).symm
      rw [e,List.append_nil,Materialization.foldConstant]
      split
      · left; rw [Materialization.constant c.ap0 ‹_› b]
        change [_, _] = [_, Materialization.fixed (.clo ap0Addr (((c.ap0.eval b).zeroExtend 32).truncate 20) .next)]
        simp
      · exact .inr (.inl ⟨c.ap0,trivial,rfl,rfl⟩)
  · rename_i h
    rw [Bool.eq_false_iff.mpr h]
    simp at h
    have field := wide_index c b valid r.row h.1 h.2
    simp only [rowAt] at ok ⊢
    rcases Bool.eq_false_or_eq_true r.select with flag | flag <;>
      simp only [flag,Bool.false_eq_true,ite_false,ite_true,Bool.false_or] at ok ⊢
    · obtain ⟨ys,hp,rfl⟩ := prefix_form c _ _ ok
      have f := wide_form c b _ _ hp
      rw [← field]
      rcases f with e|⟨v,w,e⟩
      · left; rw [e];rfl
      · exact .inr (.inr ⟨v,trivial,w,by rw [e];rfl⟩)
    · have f := wide_form c b _ _ ok
      rw [← field]
      apply f.imp_right
      rintro ⟨v,h⟩
      exact .inr ⟨v,trivial,h⟩

/-- A complete scheduled row, including any lane selector, binds to exactly
the instructions for the requested coefficients. -/
theorem row_bound (c : Capture s) (b : Binding s) (r : ToneRow) (valid : c.AmpField)
    {xs : List (Materialization s)}
    (ok : lowerRow c (rowAt (c.concrete s.lowerBinding) r) = .ok xs) :
    (xs.flatMap Materialization.slots).map (Setup.eval b) = (rowAt (c.concrete b) r).words := by
  have h := row_form c b r valid ok
  generalize rowAt (c.concrete b) r = y at *
  rcases h with rfl|⟨v,n,val,rfl⟩|⟨v,n,val,rfl⟩
  · generalize y.words = ws; clear ok
    induction ws with
    | nil => rfl
    | cons a ws ih =>
      simp only [List.map_cons,List.flatMap_cons,Materialization.slots,List.cons_append,
        List.nil_append,ih,Setup.eval]
  · simp [rowPrefix,Materialization.slots,Setup.eval,ToneRow.words,n,← val,rowAddr]
  · cases k : y.select <;>
      simp [rowPrefix,Materialization.slots,Setup.eval,ToneRow.words,n,k,← val,rowAddr,
        writeWord,Operand.map,BitVec.truncate,BitVec.extractLsb']

private theorem nonvarying {a : CsrAddr} (v : Operand s α) (b : Binding s)
    (k : Operand s α → Materialization s)
    (address : a ∈ varyingRows [k v])
    (stable : a ∉ varyingRows (k v).foldConstant)
    (dynamic : invariant s v.keys = false → (k v).foldConstant = [k v]) :
    v.eval s.lowerBinding = v.eval b := by
  cases h : invariant s v.keys with
  | true => exact v.stable _ _ (invariant_agree h _ _)
  | false => exact (stable ((dynamic h).symm ▸ address)).elim

private theorem wide_stable (c : Capture s) (b : Binding s) (i : Fin 11)
    (ok : c.AmpField) (notP : i ≠ 0) (notA : i ≠ 7)
    (h : ∀ v, wide c (rowAddr i) = some v →
      rowAddr i ∉ varyingRows (Materialization.wide (rowAddr i) v).foldConstant) :
    (c.concrete s.lowerBinding).rows[i] = (c.concrete b).rows[i] := by
  have lower := wide_index c s.lowerBinding ok i notP notA
  have now := wide_index c b ok i notP notA
  cases eq : wide c (rowAddr i) with
  | none => rw [eq] at now; exact now
  | some v =>
    rw [eq] at lower now
    exact lower.symm.trans ((nonvarying v b (.wide (rowAddr i))
      (by simp [varyingRows]) (h v eq) (by intro e; simp [Materialization.foldConstant,e])).trans now)

private theorem wide_tail (c : Capture s) (a : CsrAddr) (v : Word) {tail}
    {xs : List (Materialization s)} (ok : planRows c (writeWord a v ++ tail) = .ok xs) :
    ∃ ys zs, planRows c tail = .ok zs ∧ xs = ys ++ zs ∧
      ∀ w, wide c a = some w → ys = (Materialization.wide a w).foldConstant := by
  simp only [writeWord,wordHigh,wordLow,List.cons_append,List.nil_append,planRows,beq_self_eq_true,↓reduceIte] at ok
  obtain ⟨zs,h,done⟩ := Block.bind_ok ok
  cases done
  refine ⟨_,zs,h,rfl,?_⟩
  intro w eq
  rw [eq]

private theorem varies_append (xs ys : List (Materialization s)) :
    varyingRows (xs ++ ys) = varyingRows xs ++ varyingRows ys := List.filterMap_append

private def Steady (base bound : ToneSpec) (xs : List (Materialization s)) (r : ToneRow) :=
  rowAddr r.row ∉ varyingRows xs →
    base.rows[r.row] = bound.rows[r.row]

private theorem wide_step (c : Capture s) (b : Binding s) (r : ToneRow)
    (ok : c.AmpField) (notP : r.row ≠ 0) (notA : r.row ≠ 7)
    {tail} {xs : List (Materialization s)}
    (run : planRows c (writeWord (rowAddr r.row) r.value ++ tail) = .ok xs) :
    ∃ ys, planRows c tail = .ok ys ∧ (∀ a ∈ varyingRows ys, a ∈ varyingRows xs) ∧
      Steady (c.concrete s.lowerBinding) (c.concrete b) xs r := by
  obtain ⟨zs,ys,h,rfl,w⟩ := wide_tail _ _ _ run
  refine ⟨ys,h,?_,?_⟩
  · rw [varies_append]; exact fun _ h => List.mem_append_right _ h
  intro fixed
  exact wide_stable c b _ ok notP notA (by
    intro v eq
    rw [← w v eq]
    simp only [varies_append,List.mem_append,not_or] at fixed
    exact fixed.1)

private theorem narrow_step (c : Capture s) (b : Binding s) (r : ToneRow)
    (small : r.row = 0 ∨ r.row = 7) {tail} {xs : List (Materialization s)}
    (run : planRows c (.clo (rowAddr r.row) (r.value.truncate 20) .next :: tail) = .ok xs) :
    ∃ ys, planRows c tail = .ok ys ∧ (∀ a ∈ varyingRows ys, a ∈ varyingRows xs) ∧
      Steady (c.concrete s.lowerBinding) (c.concrete b) xs r := by
  have narrow {a : CsrAddr} {v : Operand s (BitVec 20)} {zs}
      (fixed : a ∉ varyingRows ((Materialization.narrow a v).foldConstant ++ zs)) :
      v.eval s.lowerBinding = v.eval b := by
    exact nonvarying (a := a) v b (.narrow a) (by simp [varyingRows])
      (by simp only [varies_append,List.mem_append,not_or] at fixed; exact fixed.1)
      (by intro h; simp [Materialization.foldConstant,h])
  rw [planRows] at run
  rcases small with e|e <;> simp +ground [e,rowAddr] at run
  all_goals
    obtain ⟨ys,body,done⟩ := Block.bind_ok run
    cases done
    refine ⟨ys,body,?_,?_⟩
    · rw [varies_append]; exact fun _ h => List.mem_append_right _ h
    unfold Steady
    simp +ground only [e,rowAddr,pofAddr]
    intro fixed
    exact congrArg (BitVec.zeroExtend 32) (narrow fixed)

private theorem parse_row (c : Capture s) (b : Binding s) (r : ToneRow) (ok : c.AmpField)
    (matchRow : Format r) {tail} {xs : List (Materialization s)}
    (run : planRows c (r.words ++ tail) = .ok xs) :
    ∃ ys, planRows c tail = .ok ys ∧ (∀ a ∈ varyingRows ys, a ∈ varyingRows xs) ∧
      Steady (c.concrete s.lowerBinding) (c.concrete b) xs r := by
  unfold ToneRow.words at run
  split at run
  · rename_i narrow
    have small : r.row = 0 ∨ r.row = 7 := by
      simpa only [Bool.or_eq_true,beq_iff_eq] using (Bool.and_eq_true_iff.mp narrow).1
    rw [List.cons_append,List.cons_append,List.nil_append,selectBank,planRows] at run
    obtain ⟨ys,parsed,h⟩ := Block.bind_ok run
    cases h
    exact narrow_step (xs := ys) c b r small parsed
  · rename_i wide
    have h := mt matchRow wide
    rw [not_or] at h
    split at run
    · rw [List.cons_append,selectBank,planRows] at run
      obtain ⟨ys,parsed,h'⟩ := Block.bind_ok run
      cases h'
      exact wide_step (xs := ys) c b r ok h.1 h.2 parsed
    · exact wide_step c b r ok h.1 h.2 run

private theorem parse_rows (c : Capture s) (b : Binding s) (ok : c.AmpField)
    (rs : List ToneRow) (layout : ∀ r ∈ rs, Format r) {xs : List (Materialization s)}
    (run : planRows c (rs.flatMap ToneRow.words) = .ok xs) :
    ∀ r ∈ rs, Steady (c.concrete s.lowerBinding) (c.concrete b) xs r := by
  induction rs generalizing xs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons] at run
    obtain ⟨ys,h,sub,here⟩ := parse_row _ b _ ok (layout _ (.head _)) run
    intro row mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact here
    · exact fun fixed => ih (fun _ hx => layout _ (.tail _ hx)) h row m (fun hv => fixed (sub _ hv))

open RTMQ.Lowering.Rwg in
private theorem steady_packet (c : Capture s) (b : Binding s) (ok : c.AmpField)
    (t : ToneSpec) (rs : List ToneRow) (values : ∀ r ∈ rs, r.value = t.rows[r.row])
    {xs : List (Materialization s)} (run : planRows c (packet c.lane rs) = .ok xs) :
    ∀ r ∈ rs, Steady (c.concrete s.lowerBinding) (c.concrete b) xs r := by
  cases rs with
  | nil => simp
  | cons r rs =>
    let f := {r with select := true}
    have fmt : ∀ x ∈ f::rs, Format x := by
      intro x mem
      rcases List.mem_cons.mp mem with rfl|h
      · exact formatted t (r := f) (values r (.head _))
      · exact formatted t (values _ (.tail _ h))
    have each := parse_rows c b ok (f::rs) fmt run
    intro x mem
    rcases List.mem_cons.mp mem with rfl|h
    · exact each f (.head _)
    · exact each _ (.tail _ h)

open RTMQ.Lowering.Rwg in
theorem lowerCapture_stable (c : Capture s) (b : Binding s) (ok : c.AmpField)
    {xs : List (Materialization s)} (cold : lowerCapture c = .ok xs)
    (i : Fin 11) (w : ToneSpec.rowWritable c.caps i)
    (fixed : addr i ∉ varyingRows xs) :
    (c.concrete s.lowerBinding).rows[i] = (c.concrete b).rows[i] := by
  unfold lowerCapture at cold
  dsimp only at cold
  split at cold <;> try contradiction
  rename_i p lower
  rw [lower_words _ _ _ _ _ _ lower] at cold
  let t : ToneSpec := {fte := c.fte, ape := c.ape}
  let known : KnownRows := .replicate 11 none
  have dirty : dirtyRow known t.rows i := by simp [dirtyRow,known]
  have mem := covered t c.caps c.lane known i w dirty
  exact steady_packet c b ok t _ (fun _ h => (member h).2.1) cold _ mem fixed

open RTMQ.Lowering.Rwg

private theorem legal_pair {c : Capture s} {a : CsrAddr} {v}
    (mapped : wide c a = some v) : ∃ j, a = addr j := by
  unfold wide at mapped
  split at mapped
  · exact ⟨2,eq_of_beq ‹_›⟩
  split at mapped
  · exact ⟨3,eq_of_beq ‹_›⟩
  split at mapped
  · exact ⟨8,eq_of_beq ‹_›⟩
  split at mapped
  · exact ⟨1,eq_of_beq ‹_›⟩
  split at mapped
  · exact ⟨6,eq_of_beq ‹_›⟩
  contradiction

private theorem legal_rows (c : Capture s) (words : List Instr) {xs : List (Materialization s)}
    (run : planRows c words = .ok xs) : ∀ a ∈ varyingRows xs, ∃ j, a = addr j := by
  induction words using planRows.induct c generalizing xs with
  | case1 => cases run; simp [varyingRows]
  | case2 a h b l rest yes ih =>
    rw [planRows] at run
    rw [ite_eq_left yes] at run
    obtain ⟨tail,ok,done⟩ := Block.bind_ok run
    cases done
    rw [varies_append]
    intro d hd
    rcases List.mem_append.mp hd with mem|mem
    · cases eq : wide c a with
      | none => simp [eq,varyingRows] at mem
      | some v =>
        simp only [eq,Materialization.foldConstant] at mem
        split at mem
        · simp [varyingRows,writeWord] at mem
        · simp [varyingRows] at mem
          exact mem.symm ▸ legal_pair eq
    · exact ih ok d mem
  | case3 _ _ _ _ _ no _ => rw [planRows,ite_eq_right no] at run; cases run
  | case4 a v rest yes ih | case5 a v rest _ yes ih =>
    have addrOk : ∃ j, a = addr j := by
      first | exact ⟨7,eq_of_beq yes⟩ | exact ⟨0,eq_of_beq yes⟩
    rw [planRows] at run
    split at run
    all_goals
      try split at run <;> try contradiction
      simp only [pure_bind] at run
      obtain ⟨tail,ok,done⟩ := Block.bind_ok run
      cases done
      rw [varies_append]
      intro d hd
      rcases List.mem_append.mp hd with mem|mem
      · simp only [Materialization.foldConstant] at mem
        split at mem <;> simp [varyingRows] at mem
        subst d
        exact addrOk
      · exact ih ok d mem
  | case6 _ _ _ noA noP _ =>
    rw [planRows,ite_eq_right noA,ite_eq_right noP] at run
    cases run
  | case7 _ _ _ ih =>
    rw [planRows] at run
    obtain ⟨ys,ok,done⟩ := Block.bind_ok run
    cases done
    exact ih (xs := ys) ok
  | case8 t a b d e =>
    rw [planRows] at run <;> try assumption
    cases run

theorem lowerCapture_addresses {c : Capture s} {xs : List (Materialization s)}
    (cold : lowerCapture c = .ok xs) :
    ∀ a ∈ varyingRows xs, ∃ j, a = addr j := by
  unfold lowerCapture at cold
  dsimp only at cold
  split at cold <;> try contradiction
  exact legal_rows _ _ cold

end Conversion.CatSeqToRTMQ.Host
