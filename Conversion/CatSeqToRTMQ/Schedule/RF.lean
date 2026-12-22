import CatSeq.Analysis.Timing
import CatSeq.Dialect.Time.FromExpr
import Conversion.CatSeqToRTMQ.Device.Linear
import Conversion.CatSeqToRTMQ.Device.Shadow
import CatSeq.Dialect.Param.Operand

/-! Project an RF capture to whole board operands before choosing delivery. -/
namespace CatSeq.Source
open RTMQ.IR RTMQ.Spec Template

variable {s : Schema} {Γ : Scope} {r : Rig}

/-- Each projected source field already has an inclusive range. -/
private theorem frequencyScalar (v : Template.Value) (h : fieldType v.kind = .frequency) :
    (cast (congrArg Ty.Value h) (fieldValue v) : Freq).uHz = v.scalar := by
  cases v <;> first | rfl | cases h

def Expr.frequencyAffine (x : Expr Γ .frequency) :
    Except String { a : Affine Γ.schema.fields.length //
      ∀ b env, x.eval b env = .ok (Freq.ofUHz (a.eval fun i => b.values[i].scalar)) } :=
  match x with
  | .lit f => .ok ⟨.constant f.uHz, by simp [Expr.eval, Freq.ofUHz]⟩
  | .input i => .ok ⟨.input i.index, by
      intro b env
      simp only [Expr.eval, Affine.eval_input]
      have h := frequencyScalar b.values[i.index] ((congrArg fieldType (b.typed i.index)).trans i.typed)
      rw [← h]
      rfl⟩
  | .binary .addFreq l r => do
    let a ← l.frequencyAffine
    let b ← r.frequencyAffine
    return ⟨a.val + b.val, by
      intro shot env
      simp only [Expr.eval, a.property, b.property, Affine.eval_add]
      rfl⟩
  | .binary .scaleFreq (.lit n) x => do
    let a ← x.frequencyAffine
    return ⟨(n.toNat : Int) * a.val, by
      intro shot env
      simp only [Expr.eval, a.property, Affine.eval_scale]
      rfl⟩
  | .binary .scaleFreq .. => .error "project variable frequency products on the Host"
  | .ref _ | .result _ => .error "realtime frequency requires a CALL contract"

def compileFtw (c : RfChan r) (x : Expr Γ .frequency) :
    Except String { code : Operand Γ.schema Word // ∀ b env,
      (Expr.encode (.ftw c.passFactor) x).eval b env = .ok (code.eval b) } := do
  let a ← x.frequencyAffine
  let scaled := (c.passFactor : Int) * a.val
  let lo := scaled.eval (scaled.minimizer Γ.schema.box)
  let hi := scaled.eval (scaled.maximizer Γ.schema.box)
  if safe : lo.natAbs < RwgControl.clockUHz / 2 ∧ hi.natAbs < RwgControl.clockUHz / 2 then
    let f (b : Binding Γ.schema) := Freq.ofUHz (a.val.eval fun i => b.values[i].scalar)
    have ok (b : Binding Γ.schema) : ((f b).uHz * c.passFactor).natAbs < RwgControl.clockUHz / 2 := by
      have h : lo ≤ scaled.eval (fun i => b.values[i].scalar) ∧
          scaled.eval (fun i => b.values[i].scalar) ≤ hi := scaled.eval_bounds _ b.valid
      simp only [scaled, Affine.eval_scale] at h
      simp only [f, Freq.ofUHz, Int.mul_comm _ (c.passFactor : Int)]
      omega
    let source : Operand Γ.schema Int := .affine a.val
    let word : Operand Γ.schema Word := ⟨source.keys, fun b => (f b).toFtw c.passFactor c.passPositive (ok b), by
      intro b d h
      have eq : f b = f d := congrArg Freq.ofUHz (source.stable b d h)
      simp only [eq]⟩
    return ⟨word, by
      intro b env
      exact (Expr.ftw_eval x _ b env (f b) (a.property b env) _).2
        (Freq.toFtw_agrees _ _ c.passPositive (ok b))⟩
  else throw "frequency range exceeds the channel tuning range"

private def inputOperand (i : Input s t) : Operand s t.Value :=
  ⟨[i.index], i.read, by
    intro a b h
    have eq := h i.index (by simp)
    unfold Input.read
    apply eq_of_heq
    refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
    rw [eq]⟩

private def amplitude : Expr Γ .amplitude → Except String (Operand Γ.schema Amp)
  | .lit a => pure (.fixed a)
  | .input i => pure (inputOperand i)
  | .ref _ | .result _ => throw "realtime amplitude requires a CALL contract"

private def phase : Expr Γ .phase → Except String (Operand Γ.schema Phase)
  | .lit p => pure (.fixed p)
  | .input i => pure (inputOperand i)
  | .ref _ | .result _ => throw "realtime phase requires a CALL contract"

/-- A code delta is affine in AP0 space, before any division. -/
private def ampCode : Expr Γ .amplitude → Except String (Affine Γ.schema.fields.length)
  | .lit a => pure (.constant a.toAp0.toNat)
  | .input i => pure (.input i.index)
  | .ref _ | .result _ => throw "realtime amplitude requires a CALL contract"

/-- Bound the largest absolute delta and smallest time independently.
The selected scale may still change with the binding. -/
private def slope (bits mul den : Nat) (delta : Affine s.fields.length) (dt : Time s) :
    Except String (Option (Operand s (Word × Word))) := do
  let peak := max (delta.eval (delta.minimizer s.box)).natAbs
    (delta.eval (delta.maximizer s.box)).natAbs
  -- Only an identically zero delta over the entire schema may release a sibling.
  if peak == 0 then return none
  let short := dt.lower.cycles.toNat
  if h : 0 < bits ∧ 0 < den*short ∧
      peak * (mul * rampScale 0) ≤ (2^(bits-1)-1) * (den*short) then
    let raw : Operand s (Option (Word × BitVec bits)) :=
      (Operand.affine delta).zipWith (fun d n => Linear.select bits mul den d n.toNat)
        (Operand.affine dt.ticks)
    have ok (b : Binding s) : (raw.eval b).isSome := by
      let vals := fun i : s.Index => b.values[i].scalar
      have range := delta.eval_bounds s.box b.valid
      have bound (x y z : Int) (ok : x ≤ y ∧ y ≤ z) : y.natAbs ≤ max x.natAbs z.natAbs := by
        have hx := Int.natAbs_eq_iff.mp (rfl : x.natAbs = x.natAbs)
        have hy := Int.natAbs_eq_iff.mp (rfl : y.natAbs = y.natAbs)
        have hz := Int.natAbs_eq_iff.mp (rfl : z.natAbs = z.natAbs)
        omega
      have mag : (delta.eval vals).natAbs ≤ peak := bound _ _ _ range
      have time : short ≤ (dt.ticks.eval vals).toNat := Int.toNat_le_toNat (dt.eval_bounds b).1
      have denom := Nat.mul_le_mul_left den time
      exact Linear.valid bits mul den (delta.eval vals) _ h.1 (Nat.lt_of_lt_of_le h.2.1 denom)
        (Nat.le_trans (Nat.mul_le_mul_right _ mag)
          (Nat.le_trans h.2.2 (Nat.mul_le_mul_left _ denom)))
    let coeff (b : Binding s) := (raw.eval b).get (ok b)
    let pair : Operand s (Word × BitVec bits) := ⟨raw.keys, coeff, by
      intro a b eq
      apply Option.some.inj
      unfold coeff
      rw [Option.some_get, Option.some_get, raw.stable a b eq]⟩
    return some (pair.map fun v => (v.1,v.2.zeroExtend 32))
  else throw "ramp coefficient out of range over the declared domain"

/-- A complete static capture. Keep the lane and controls with all three
operands so a consumer never has to reconstruct a tuning word from slots. -/
structure Capture (s : Schema) where
  caps : RwgCaps
  lane : Fin 128
  fte : Word
  ape : Word
  ftw : Operand s Word
  ap0 : Operand s (BitVec 20)
  pof : Operand s (BitVec 20)
  frequency : Option (Operand s (Word × Word)) := none
  amplitude : Option (Operand s (Word × Word)) := none
  resolvedF : Option (Operand s SbgAxis) := none
  resolvedA : Option (Operand s SbgAxis) := none
  reset : Bool := false

def Capture.reloadF (x : Capture s) := x.resolvedF.map (·.map SbgAxis.control)
def Capture.reloadA (x : Capture s) := x.resolvedA.map (·.map SbgAxis.control)

def Capture.freqBase (x : Capture s) := x.ftw.zipWith Prod.mk x.pof
def Capture.ampBase (x : Capture s) := x.ap0.map fun a => ((0 : Word),a)

/-- An unselected axis is the first static load of its base. Subsequent
issues carry the complete physical predecessor, including dormant rows. -/
def Capture.axis (x : Option (Operand s SbgAxis)) (w : Word)
    (base : Operand s (Word × BitVec 20)) :=
  x.getD (base.map fun t => SbgAxis.record {} (some t) w)

def Capture.freqState (x : Capture s) := axis x.resolvedF x.fte x.freqBase
def Capture.ampState (x : Capture s) := axis x.resolvedA x.ape x.ampBase

def Capture.reload (caps : RwgCaps) (prior : Operand s SbgAxis)
    (base : Operand s (Word × BitVec 20))
    (next : Option (Operand s (Word × Word))) (reset : Bool) :=
  let target := next.elim (Operand.fixed (RwgControl.control 0)) (·.map Prod.fst)
  prior.zipWith (fun axis (v,ctrl) => axis.step caps (some v) ctrl reset)
    (base.zipWith Prod.mk target)

/-- Reserve every writable row on entry. This makes no assumptions about a
previous shot or a previous binding. Keep the backend's selector order and
the explicit zero writes for derivatives. -/
def compileTone (c : RfChan r) (t : Tone Γ) :
    Except String (Capture Γ.schema) := do
  let ftw ← compileFtw c t.freq
  let amp ← amplitude t.amp
  let angle ← phase t.phase
  -- A local lower bound alone cannot protect aliased handles across epochs.
  unless c.safety == .muteOnStop do
    throw "protected RF capture requires a resident port entry contract"
  let ctrl := SbgAxis.resolve {} c.caps (0,0) (RwgControl.control 0) false
  return ⟨c.caps, c.sbg, ctrl ||| (if t.reset then 16 else 0), ctrl,
    ftw.val, amp.map (·.toAp0), angle.map (·.toPof), none, none, none, none, t.reset⟩

def compileLinear (c : RfChan r) (x y : Tone Γ) (duration : Expr Γ .duration) :
    Except String (Capture Γ.schema) := do
  let dt := (← duration.toTime).val
  unless dt.lower.cycles > 0 do throw "ramp duration must be positive throughout the domain"
  let base ← compileTone c {x with reset := false}
  discard (compileFtw c y.freq)
  let df := (← y.freq.frequencyAffine).val - (← x.freq.frequencyAffine).val
  let da := (← ampCode y.amp) - (← ampCode x.amp)
  let f ← slope RwgControl.freqBits (RwgControl.freqMultiplier c.passFactor) RwgControl.clockUHz df dt
  let a ← slope RwgControl.ampBits 1 1 da dt
  -- A slope slot exists only when its delta can be nonzero on the domain.
  c.checkOrders f.isSome.toNat a.isSome.toNat
  return {base with
    frequency := f, amplitude := a,
    resolvedF := f.map (fun v => Capture.reload base.caps (.fixed {}) base.freqBase (some v) false)
    resolvedA := a.map (fun v => Capture.reload base.caps (.fixed {}) base.ampBase (some v) false)}

theorem Capture.static_omission (caps : RwgCaps) (prior : Operand s SbgAxis)
    (y : Operand s (Word × BitVec 20)) (reset : Bool) (b : Binding s)
    (skip : ((reload caps prior y none reset).eval b).control.getLsbD 28 = false) :
    (prior.eval b).base = some (y.eval b) ∧ (prior.eval b).order = 0 ∧ reset = false := by
  have h := SbgAxis.omission (prior.eval b) caps (y.eval b) (RwgControl.control 0) reset (by decide) skip
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem Capture.stop_live (caps : RwgCaps) (prior : Operand s SbgAxis)
    (y : Operand s (Word × BitVec 20)) (reset : Bool) (b : Binding s)
    (live : 0 < (prior.eval b).order) (supported : 0 < caps.maxRampOrder.val) :
    ((reload caps prior y none reset).eval b).control.getLsbD 29 = true := by
  change (captureControl caps (RwgControl.control 0) (prior.eval b).control
    (prior.eval b).order ((prior.eval b).base == some (y.eval b)) reset).getLsbD 29 = true
  have pos : 0 < min caps.maxRampOrder.val (prior.eval b).order := by omega
  have le := caps.maxRampOrder.isLt
  have steady : (derivativeOrder (RwgControl.control 0) == 0) = true := by decide
  simp only [captureControl,axisReload,rampClearOrder,steady,
    show ((prior.eval b).order == 0) = false by simp; omega,
    Bool.and_false,Bool.false_eq_true,↓reduceIte]
  have lt : min caps.maxRampOrder.val (prior.eval b).order < 4 := by omega
  generalize min caps.maxRampOrder.val (prior.eval b).order = m at *
  have bound : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases bound with h|h|h <;> subst m <;> cases reset <;> decide

/-- Each axis steps from its last physical issue, independently of
the logical value supplied by a same-tick ramp anchor. -/
def Capture.after (now prev : Capture s) : Capture s :=
  {now with
    resolvedF := some (reload now.caps prev.freqState now.freqBase now.frequency now.reset)
    resolvedA := some (reload now.caps prev.ampState now.ampBase now.amplitude false)}

/-- Parameterized coefficients have a fixed placement width. The
amplitude coefficient occupies the low 20 bits of its 32-bit slot. -/
def Capture.AmpField (c : Capture s) :=
  ∀ a, c.amplitude = some a → ∀ b, ((a.eval b).2.truncate 20).zeroExtend 32 = (a.eval b).2


theorem Capture.after_field {c d : Capture s} (h : c.AmpField) : (c.after d).AmpField := h

theorem static_field {c : RfChan r} {t : Tone Γ} {x}
    (ok : compileTone c t = .ok x) : x.AmpField := by
  unfold compileTone at ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  cases eq : c.safety == .muteOnStop <;>
    simp only [eq,Bool.false_eq_true,ite_false,ite_true] at ok <;> cases ok
  intro a ha
  contradiction

private theorem slope_field {da : Affine s.fields.length} {dt : Time s} {a}
    (ok : slope RwgControl.ampBits 1 1 da dt = .ok (some a)) (b : Binding s) :
    ((a.eval b).2.truncate 20).zeroExtend 32 = (a.eval b).2 := by
  unfold slope at ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok <;> cases ok
  simp [Operand.map,RwgControl.ampBits]

theorem linear_field {c : RfChan r} {x y : Tone Γ} {width : Expr Γ .duration} {z}
    (ok : compileLinear c x y width = .ok z) : z.AmpField := by
  unfold compileLinear at ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  dsimp only at ok
  split at ok <;> try contradiction
  repeat' obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  rename_i amp slopeOk _ _ _
  cases ok
  intro a eq
  change amp = some a at eq
  rw [eq] at slopeOk
  exact slope_field slopeOk

private theorem preserve_control {n : Fin 4} {x y : Word} (ok : validControl n.val x)
    (same : y.extractLsb' 25 3 = 0) (high : y >>> (29+n.val) = 0) :
    validControl n.val (x ||| y) := by
  simpa [validControl,BitVec.extractLsb'_or,same,
    BitVec.ushiftRight_or_distrib,high] using! ok

private theorem reload_allowed (n : Fin 4) (order : Nat) (within : order ≤ n.val) :
    let v := BitVec.ofNat 32 (2^order - 1) <<< 29
    v.extractLsb' 25 3 = 0 ∧ v >>> (29+n.val) = 0 := by
  have bound : order < 4 := by omega
  exact (by decide : ∀ a k : Fin 4, k.val ≤ a.val →
    let v := BitVec.ofNat 32 (2^k.val - 1) <<< 29
    v.extractLsb' 25 3 = 0 ∧ v >>> (29+a.val) = 0) n ⟨order,bound⟩ within

/-- Changing the sparse base, reset bit or derivative stop mask cannot
request an unsupported reload order. -/
theorem capture_valid {caps : RwgCaps} {ctrl previous : Word}
    (order : Nat) (same reset : Bool)
    (current : validControl caps.maxRampOrder.val ctrl)
    (prior : validControl caps.maxRampOrder.val previous) :
    validControl caps.maxRampOrder.val (captureControl caps ctrl previous order same reset) := by
  let n := caps.maxRampOrder
  have sparse (u : Bool) : validControl n.val (axisReload ctrl previous order u) := by
    unfold axisReload
    split
    · exact (by decide : ∀ a : Fin 4, validControl a.val 0 = true) n
    split
    · apply preserve_control current
      · rw [BitVec.extractLsb'_and,show (0xe0000000 : Word).extractLsb' 25 3 = 0 from rfl]; simp
      · rw [BitVec.ushiftRight_and_distrib]
        simp only [validControl,Bool.and_eq_true_iff,beq_iff_eq] at prior
        rw [prior.2]; simp
    exact current
  have stop (u flag : Bool) : validControl n.val
      (stopDerivatives (axisReload ctrl previous order u) (rampClearOrder caps order flag)) := by
    unfold stopDerivatives
    split
    · exact sparse u
    have within : rampClearOrder caps order flag ≤ n.val := by
      unfold rampClearOrder
      split
      · exact Nat.min_le_left _ _
      exact Nat.zero_le _
    have allowed := reload_allowed n _ within
    apply preserve_control _ allowed.1 allowed.2
    apply preserve_control (sparse u) rfl
    exact (by decide : ∀ a : Fin 4, (0x01000000 : Word) >>> (29 + a.val) = 0) n
  unfold captureControl
  dsimp only
  apply preserve_control (stop _ _)
  · split <;> rfl
  split
  · exact (by decide : ∀ a : Fin 4, (16 : Word) >>> (29 + a.val) = 0) n
  simp

theorem linear_control_form {bits mul den d ticks w v}
    (select : Linear.select bits mul den d ticks = some (w,v)) :
    (d = 0 ∧ w = RwgControl.control 0) ∨ ∃ k, w = RwgControl.control 1 k := by
  unfold Linear.select at select
  split at select
  · cases select; exact .inl ⟨by simpa using ‹(d == 0) = true›,rfl⟩
  right
  let attempt (n : Fin 8) := do
    let x ← signedRounded? bits (d * (mul * rampScale n : Nat)) (den*ticks)
    return (RwgControl.control 1 n,x)
  have picked : ∃ n, attempt n = some (w,v) := by
    change ((List.finRange 8).reverse.dropLast.findSome? attempt).or (attempt 0) = _ at select
    cases h : (List.finRange 8).reverse.dropLast.findSome? attempt with
    | none => rw [h] at select; exact ⟨0,select⟩
    | some x =>
      rw [h] at select
      change some x = _ at select
      cases select
      obtain ⟨i,_,hi⟩ := List.exists_of_findSome?_eq_some h
      exact ⟨i,hi⟩
  obtain ⟨k,h⟩ := picked
  simp only [attempt,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨x,_,eq⟩ := h
  cases eq; exact ⟨k,rfl⟩

theorem selected_control {bits mul den d ticks w v}
    (select : Linear.select bits mul den d ticks = some (w,v))
    {n : Fin 4} (linear : 0 < n.val) : validControl n.val w := by
  rcases linear_control_form select with ⟨_,rfl⟩|⟨k,rfl⟩
  · exact (by decide : ∀ a : Fin 4, validControl a.val (RwgControl.control 0) = true) n
  exact (by decide : ∀ a : Fin 4, 0 < a.val → ∀ k : Fin 8,
    validControl a.val (RwgControl.control 1 k) = true) n linear k

private theorem slope_control {bits mul den : Nat} {delta : Affine s.fields.length}
    {dt : Time s} {o : Operand s (Word × Word)}
    (ok : slope bits mul den delta dt = .ok (some o)) (b : Binding s)
    {n : Fin 4} (linear : 0 < n.val) : validControl n.val (o.eval b).1 := by
  unfold slope at ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok <;> cases ok
  have aux (d : Int) (t : Nat) (h : (Linear.select bits mul den d t).isSome) :
      validControl n.val ((Linear.select bits mul den d t).get h).1 := by
    exact selected_control (Option.some_get h).symm linear
  exact aux _ _ _
def Capture.Authorizes (n : Fin 4) (opt : Option (Operand s (Word × Word))) :=
  ∀ a, opt = some a → ∀ b, validControl n.val (a.eval b).1

/-- Both raw ramp controls and the sparse controls actually delivered
must fit this port at every legal binding. -/
structure Capture.Controls (x : Capture s) : Prop where
  freq : Authorizes x.caps.maxRampOrder x.frequency
  amp : Authorizes x.caps.maxRampOrder x.amplitude
  fte : ∀ b, validControl x.caps.maxRampOrder.val ((x.reloadF.getD (.fixed x.fte)).eval b)
  ape : ∀ b, validControl x.caps.maxRampOrder.val ((x.reloadA.getD (.fixed x.ape)).eval b)

theorem Capture.Controls.reload {caps : RwgCaps} {old : Operand s SbgAxis} {opt}
    (ok : ∀ b, validControl caps.maxRampOrder.val (old.eval b).control)
    (auth : Capture.Authorizes caps.maxRampOrder opt)
    (y : Operand s (Word × BitVec 20)) (reset : Bool) (b : Binding s) :
    validControl caps.maxRampOrder.val ((Capture.reload caps old y opt reset).eval b).control := by
  cases opt with
  | none =>
    exact capture_valid (old.eval b).order ((old.eval b).base == some (y.eval b))
      reset (ctrl := RwgControl.control 0)
      ((by decide : ∀ n : Fin 4, validControl n.val (RwgControl.control 0) = true) caps.maxRampOrder)
      (ok b)
  | some op =>
    exact capture_valid (old.eval b).order ((old.eval b).base == some (y.eval b))
      reset (auth op rfl b) (ok b)

theorem Capture.freq_control (x : Capture s) (b : Binding s) :
    (x.freqState.eval b).control = ((x.reloadF.getD (.fixed x.fte)).eval b) := by
  unfold freqState reloadF
  cases x.resolvedF <;> rfl

theorem Capture.amp_control (x : Capture s) (b : Binding s) :
    (x.ampState.eval b).control = ((x.reloadA.getD (.fixed x.ape)).eval b) := by
  unfold ampState reloadA
  cases x.resolvedA <;> rfl

theorem Capture.Controls.after {now prev : Capture s}
    (a : now.Controls) (b : prev.Controls) (eq : now.caps = prev.caps) : (now.after prev).Controls := by
  refine ⟨a.freq,a.amp,?_,?_⟩
  · exact reload (caps := now.caps) (old := prev.freqState)
      (fun t => by rw [eq,prev.freq_control]; exact b.fte t) a.freq now.freqBase now.reset
  · exact reload (caps := now.caps) (old := prev.ampState)
      (fun t => by rw [eq,prev.amp_control]; exact b.ape t) a.amp now.ampBase false

private theorem initial_control (caps : RwgCaps) (reset : Bool) :
    validControl caps.maxRampOrder.val
      (SbgAxis.resolve {} caps (0,0) (RwgControl.control 0) false ||| (if reset then 16 else 0)) := by
  apply preserve_control (capture_valid _ _ _ _ _)
  · split <;> rfl
  · split
    · exact (by decide : ∀ n : Fin 4, (16 : Word) >>> (29+n.val) = 0) caps.maxRampOrder
    simp
  · exact (by decide : ∀ n : Fin 4, validControl n.val (RwgControl.control 0) = true) caps.maxRampOrder
  · exact (by decide : ∀ n : Fin 4, validControl n.val 0 = true) caps.maxRampOrder

theorem static_controls {c : RfChan r} {t : Tone Γ} {x}
    (ok : compileTone c t = .ok x) : x.caps = c.caps ∧ x.Controls ∧
    x.frequency = none ∧ x.amplitude = none ∧ x.reloadF = none ∧ x.reloadA = none := by
  unfold compileTone at ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  cases eq : c.safety == .muteOnStop <;>
    simp only [eq,Bool.false_eq_true,ite_false,ite_true] at ok <;> cases ok
  refine ⟨rfl,⟨fun _ e => by contradiction,fun _ e => by contradiction,fun _ =>
    initial_control c.caps t.reset,?_⟩,rfl,rfl,rfl,rfl⟩
  intro b
  simpa using! initial_control c.caps false

theorem linear_controls {c : RfChan r} {x y : Tone Γ} {width : Expr Γ .duration} {z}
    (ok : compileLinear c x y width = .ok z) : z.caps = c.caps ∧
      c.checkOrders z.frequency.isSome.toNat z.amplitude.isSome.toNat = .ok () ∧ z.Controls := by
  unfold compileLinear at ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨base,hb,ok⟩ := Block.bind_ok ok
  repeat' obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  rename_i freq hf _ amp ha _ _ orders
  cases ok
  obtain ⟨hw,ctl,_,_,f0,a0⟩ := static_controls hb
  have fits := (c.orders_iff _ _).mp orders
  rw [← hw] at fits
  have enabled {α} (slot : Option α) (ok : slot.isSome.toNat ≤ base.caps.maxRampOrder.val)
      {a} (eq : slot = some a) : 0 < base.caps.maxRampOrder.val := by
    rw [eq] at ok
    exact ok
  refine ⟨hw,orders,⟨?_,?_,?_,?_⟩⟩
  · intro a e b
    change freq = some a at e
    rw [e] at hf
    exact slope_control hf b (enabled freq fits.2.1 e)
  · intro a e b
    change amp = some a at e
    rw [e] at ha
    exact slope_control ha b (enabled amp fits.2.2 e)
  · intro b
    cases h : freq with
    | none => simpa only [f0] using! ctl.fte b
    | some f =>
      rw [h] at hf
      exact Capture.Controls.reload (caps := base.caps) (old := .fixed {})
        (fun _ => (by decide : ∀ n : Fin 4, validControl n.val 0 = true) base.caps.maxRampOrder)
        (opt := some f) (by intro v e t; cases e; exact slope_control hf t (enabled freq fits.2.1 h))
        base.freqBase false b
  · intro b
    cases h : amp with
    | none => simpa only [a0] using! ctl.ape b
    | some a =>
      rw [h] at ha
      exact Capture.Controls.reload (caps := base.caps) (old := .fixed {})
        (fun _ => (by decide : ∀ n : Fin 4, validControl n.val 0 = true) base.caps.maxRampOrder)
        (opt := some a) (by intro v e t; cases e; exact slope_control ha t (enabled amp fits.2.2 h))
        base.ampBase false b


/-- Pointwise encoding contracts, stated in terms of the source fields and
the target's signed slope and unit-conversion operations. -/
def BaseAt (c : RfChan r) (t : Tone Γ) (b : Binding Γ.schema)
    (f : Word) (a p : BitVec 20) :=
  ∀ env, (Expr.encode (.ftw c.passFactor) t.freq).eval b env = .ok f ∧
    (Expr.encode .ap0 t.amp).eval b env = .ok a ∧
    (Expr.encode .pof t.phase).eval b env = .ok p

theorem static_base {c : RfChan r} {t : Tone Γ} {z}
    (ok : compileTone c t = .ok z) (b : Binding Γ.schema) :
    z.lane = c.sbg ∧ z.reset = t.reset ∧
    BaseAt c t b (z.ftw.eval b) (z.ap0.eval b) (z.pof.eval b) := by
  unfold compileTone at ok
  obtain ⟨f,hf,ok⟩ := Block.bind_ok ok
  obtain ⟨a,ha,ok⟩ := Block.bind_ok ok
  obtain ⟨p,hp,ok⟩ := Block.bind_ok ok
  simp only at ok
  split at ok <;> try contradiction
  cases ok
  refine ⟨rfl,rfl,fun env => ⟨f.property b env,?_,?_⟩⟩
  · unfold amplitude at ha; split at ha <;> rename_i eq <;> cases ha <;> rw [eq] <;> rfl
  · unfold phase at hp; split at hp <;> rename_i eq <;> cases hp <;> rw [eq] <;> rfl

private theorem ampScalar (v : Template.Value) (h : fieldType v.kind = .amplitude) :
    ((cast (congrArg Ty.Value h) (fieldValue v) : Amp).toAp0.toNat : Int) = v.scalar := by
  cases v <;> first | rfl | cases h

private theorem code_eval {x : Expr Γ .amplitude} {a}
    (h : ampCode x = .ok a) (b : Binding Γ.schema) (env : Expr.Locals Γ) :
    ∃ v : Amp, x.eval b env = .ok v ∧
      (v.toAp0.toNat : Int) = a.eval (fun i => b.values[i].scalar) := by
  unfold ampCode at h
  split at h <;> cases h
  · exact ⟨_,rfl,by simp⟩
  · rename_i i
    refine ⟨_,rfl,?_⟩
    rw [Affine.eval_input]
    exact ampScalar _ ((congrArg fieldType (b.typed i.index)).trans i.typed)

def Coefficient (bits mul den : Nat) (d : Int) (ticks : Nat)
    (data : Option (Word × Word)) : Prop :=
  match data with
  | none => d = 0
  | some (ctrl,w) => ∃ v : BitVec bits,
    Linear.select bits mul den d ticks = some (ctrl,v) ∧ v.zeroExtend 32 = w

private theorem slope_eval {bits mul den : Nat} {delta : Affine s.fields.length}
    {dt : Time s} {o} (ok : slope bits mul den delta dt = .ok o) (b : Binding s) :
    Coefficient bits mul den (delta.eval fun i => b.values[i].scalar)
      (dt.eval b).cycles.toNat (o.map (·.eval b)) := by
  unfold slope at ok
  dsimp only at ok
  split at ok
  · rename_i h
    cases ok
    change delta.eval _ = 0
    have bound := delta.eval_bounds s.box b.valid
    simp only [beq_iff_eq] at h
    omega
  split at ok <;> cases ok
  have aux (d : Int) (t : Nat) (h : (Linear.select bits mul den d t).isSome) :
      let pair := (Linear.select bits mul den d t).get h
      Coefficient bits mul den d t (some (pair.1,pair.2.zeroExtend 32)) :=
    ⟨_,(Option.some_get h).symm,rfl⟩
  exact aux _ _ _

def LinearAt (c : RfChan r) (x y : Tone Γ) (width : Expr Γ .duration)
    (b : Binding Γ.schema) (freq amp : Option (Word × Word)) :=
  ∀ env, ∃ (f g : Freq) (a z : Amp) (dt : Duration),
    x.freq.eval b env = .ok f ∧ y.freq.eval b env = .ok g ∧
    x.amp.eval b env = .ok a ∧ y.amp.eval b env = .ok z ∧ width.eval b env = .ok dt ∧ 0 < dt.cycles ∧
    Coefficient RwgControl.freqBits (RwgControl.freqMultiplier c.passFactor)
      RwgControl.clockUHz (g.uHz - f.uHz) dt.cycles.toNat freq ∧
    Coefficient RwgControl.ampBits 1 1 ((z.toAp0.toNat : Int) - a.toAp0.toNat) dt.cycles.toNat amp

theorem linear_base {c : RfChan r} {x y : Tone Γ} {width : Expr Γ .duration} {z}
    (ok : compileLinear c x y width = .ok z) (b : Binding Γ.schema) :
    z.lane = c.sbg ∧ z.reset = false ∧
    BaseAt c x b (z.ftw.eval b) (z.ap0.eval b) (z.pof.eval b) ∧
    LinearAt c x y width b (z.frequency.map (·.eval b)) (z.amplitude.map (·.eval b)) := by
  unfold compileLinear at ok
  obtain ⟨dt,hd,ok⟩ := Block.bind_ok ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨base,hb,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨g,_,ok⟩ := Block.bind_ok ok
  obtain ⟨f,_,ok⟩ := Block.bind_ok ok
  obtain ⟨zc,hz,ok⟩ := Block.bind_ok ok
  obtain ⟨ac,ha,ok⟩ := Block.bind_ok ok
  obtain ⟨_,hf,ok⟩ := Block.bind_ok ok
  obtain ⟨_,hu,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  cases ok
  obtain ⟨lane,reset,spec⟩ := static_base hb b
  refine ⟨lane,reset,spec,?_⟩
  intro env
  obtain ⟨a,ea,codeA⟩ := code_eval ha b env
  obtain ⟨z,ez,codeZ⟩ := code_eval hz b env
  refine ⟨_,_,a,z,_,f.property b env,g.property b env,ea,ez,dt.property b env,?_,?_,?_⟩
  · have bound : dt.val.lower.cycles ≤ (dt.val.eval b).cycles := (dt.val.eval_bounds b).1
    omega
  · have step := slope_eval hf b
    rw [Affine.eval_sub] at step
    exact step
  · have step := slope_eval hu b
    rw [Affine.eval_sub] at step
    rw [codeA,codeZ]
    exact step

/-- If the board or the channel lacks a derivative, every admitted
binding must have equal physical endpoints on that axis. In particular,
an F1 can admit a flat segment without sampling any bindings. -/
theorem linear_limits {c : RfChan r} {x y : Tone Γ} {width : Expr Γ .duration} {z}
    (ok : compileLinear c x y width = .ok z) (b : Binding Γ.schema) (env : Expr.Locals Γ) :
    (c.caps.maxRampOrder.val = 0 → x.freq.eval b env = y.freq.eval b env) ∧
    (c.caps.maxRampOrder.val = 0 ∨ c.ampRampCapable = false →
      x.amp.eval b env = y.amp.eval b env) := by
  have ⟨channel,freq,amp⟩ := (c.orders_iff _ _).mp (linear_controls ok).2.1
  obtain ⟨f,g,a,d,_,ef,eg,ea,ed,_,_,df,da⟩ := (linear_base ok b).2.2.2 env
  rw [ef,eg,ea,ed]
  constructor
  · intro off
    have noSlot : z.frequency = none := by
      cases h : z.frequency <;> simp [h,off] at freq ⊢
    rw [noSlot] at df
    change g.uHz - f.uHz = 0 at df
    have same : f = g := by cases f; cases g; simp_all only [Freq.mk.injEq]; omega
    rw [same]
  · intro off
    have noSlot : z.amplitude = none := by
      cases h : z.amplitude
      · rfl
      rcases off with off | off
      · simp [h,off] at amp
      simp [h,off] at channel
    rw [noSlot] at da
    change (d.toAp0.toNat : Int) - a.toAp0.toNat = 0 at da
    have same : a.toAp0 = d.toAp0 := BitVec.eq_of_toNat_eq (by omega)
    have h : a = d := by cases a; cases d; cases same; rfl
    rw [h]

namespace RF

/-- One bound request, before grouping or physical scheduling. -/
abbrev Slope := Option (Word × Word)

abbrev Axes := SbgAxis × SbgAxis

def axisWord (caps : RwgCaps) (old : Option SbgAxis) (target : Word × BitVec 20) (slope : Slope) (reset : Bool) : Word :=
  (old.getD {}).resolve caps target (slope.elim (RwgControl.control 0) Prod.fst) reset

def payload (caps : RwgCaps) (prior : Option Axes) (reset : Bool) (f : Word)
    (a p : BitVec 20) (df da : Slope) : ToneSpec :=
  { pof := p, ft0 := f, ap0 := a
    fte := axisWord caps (prior.map Prod.fst) (f,p) df reset
    ape := axisWord caps (prior.map Prod.snd) (0,a) da false
    ft1 := df.elim 0 Prod.snd, ap1 := da.elim 0 (fun v => v.2.truncate 20) }

end RF
end CatSeq.Source
