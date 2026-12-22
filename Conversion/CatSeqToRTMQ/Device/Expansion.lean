import Conversion.CatSeqToRTMQ.Device.Shadow
import Conversion.CatSeqToRTMQ.Device.Linear

namespace CatSeq.Expansion
open RTMQ.Spec RTMQ.IR

def segment (t : StaticTone) (f : Freq) (a : Amp) (d : Duration) (smooth : Bool) : PolySegment :=
  let axis {α} [AxisUnits α] : α → α → CubicAxis α :=
    if smooth then CubicAxis.smooth else CubicAxis.linear
  ⟨d, axis t.freq f, axis t.amp a, t.phase⟩

private def coefficients (bits : Nat) [AxisUnits α] (x : CubicAxis α) (n mul den : Nat) :
    Except String (Word × BitVec bits × BitVec bits × BitVec bits × AxisMode α) := do
  unless AxisUnits.units x.c0 + x.c1 + x.c2 + x.c3 == AxisUnits.units x.endVal do
    throw "polynomial endpoint mismatch"
  let order : Fin 4 := match x.c3, x.c2, x.c1 with
    | 0, 0, 0 => 0
    | 0, 0, _ => 1
    | 0, _, _ => 2
    | _, _, _ => 3
  let mode := if order == 0 then .const x.c0 else AxisMode.evolving x.c0 (some x.endVal)
  if order.val ≤ 1 then
    let some (ctrl,word) := Linear.select bits mul den x.c1 n
      | throw "ramp coefficient out of range"
    return (ctrl,word,0,0,mode)
  let some result := (List.finRange 8).reverse.findSome? fun s => do
    let coeff (c : Int) (i : Nat) :=
      signedRounded? bits (c * (mul * rampScale s ^ i : Nat)) (den * n ^ i)
    return (RwgControl.control order s, ← coeff x.c1 1, ← coeff (2 * x.c2) 2, ← coeff (6 * x.c3) 3, mode)
    | throw "ramp coefficient out of range"
  return result

/-- Decisions that depend on a physical cubic, before any register diff. -/
structure Polynomial where
  bound : Nat
  words : ToneSpec
  mode : OutputMode

def polynomial (pass floor : Nat) (s : PolySegment) (lastSample : Bool) :
    Except String Polynomial := do
  unless 0 < s.duration.cycles do throw "pulse or ramp duration must be positive"
  let base : Int := 3 * s.amp.c0.toAp0.toNat
  let bound := RfUses.hull base (base + s.amp.c1) (base + 2 * s.amp.c1 + s.amp.c2)
    (3 * (s.amp.endVal.toAp0.toNat : Int))
  unless floor ≤ bound do throw "protected amplitude polynomial exceeds safe bounds"
  let (fte, ft1, ft2, ft3, fm) ← coefficients RwgControl.freqBits s.freq s.duration.cycles.toNat
    (RwgControl.freqMultiplier pass) RwgControl.clockUHz
  let (ape, ap1, ap2, ap3, am) ← coefficients RwgControl.ampBits s.amp s.duration.cycles.toNat 1 1
  let some ft0 := s.freq.c0.toFtw? pass | throw "RF frequency outside the tuning range"
  unless (s.freq.endVal.toFtw? pass).isSome do throw "RF frequency outside the tuning range"
  let words : ToneSpec :=
    {fte, ape, ft1, ft2, ft3, ap1, ap2, ap3, ft0, ap0 := s.amp.c0.toAp0, pof := s.phase.toPof}
  return ⟨bound, words, OutputMode.polynomial ⟨fm,am,s.phase⟩ lastSample⟩

/-- Minimum number of intervals at a positive step bound. -/
def count (ticks step : Nat) := (ticks - 1) / step + 1

def knot (ticks n i : Nat) := i * ticks / n

theorem count_minimal {t s : Nat} (ht : 0 < t) (hs : 0 < s) :
    (count t s - 1) * s < t ∧ t ≤ count t s * s := by
  have h := Nat.div_add_mod (t - 1) s
  have m := Nat.mod_lt (t - 1) hs
  unfold count
  rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul, Nat.mul_comm _ s]
  omega

theorem knot_end (t s : Nat) : knot t (count t s) (count t s) = t := by
  rw [knot, Nat.mul_comm, Nat.mul_div_cancel t (show 0 < count t s from Nat.succ_pos _)]

/-- Rounding each absolute boundary distributes leftover cycles without drift. -/
theorem knot_width {t s : Nat} (ht : 0 < t) (hs : 0 < s) (i : Nat) :
    let n := count t s
    knot t n i < knot t n (i+1) ∧ knot t n (i+1) ≤ knot t n i + s := by
  have hn : 0 < count t s := Nat.succ_pos _
  have small : count t s ≤ t := by
    unfold count
    have := Nat.div_le_self (t-1) s
    omega
  have large := (count_minimal ht hs).2
  simp only [knot, Nat.add_mul, Nat.one_mul]
  constructor
  · have h := Nat.div_le_div_right (c := count t s)
      (Nat.add_le_add_left small (i*t))
    have h1 := Nat.add_mul_div_left (i*t) 1 hn
    rw [Nat.mul_one] at h1
    rw [h1] at h
    exact h
  · have h := Nat.div_le_div_right (c := count t s)
      (Nat.add_le_add_left large (i*t))
    rw [Nat.add_mul_div_left _ _ hn] at h
    exact h

/-- Nearest integer interpolation, including signed frequencies. -/
def blend (a b : Int) (atTick ticks : Nat) : Int :=
  a + ((b - a) * atTick + (ticks / 2 : Nat)) / (ticks : Int)

theorem blend_endpoints (a b : Int) {t : Nat} (ht : 0 < t) :
    blend a b 0 t = a ∧ blend a b t t = b := by
  have half : ((t / 2 : Nat) : Int) / t = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  unfold blend
  rw [Int.natCast_zero, Int.mul_zero, Int.zero_add, half, Int.add_zero,
    Int.add_comm ((b-a) * t), Int.add_mul_ediv_right _ _ (by omega), half]
  omega

theorem blend_monotone {a b : Int} {i j t : Nat} (ht : 0 < t) (h : i ≤ j) :
    (a ≤ b → blend a b i t ≤ blend a b j t) ∧
    (b ≤ a → blend a b j t ≤ blend a b i t) := by
  constructor <;> intro hab <;> unfold blend <;> apply Int.add_le_add_left <;>
    apply Int.ediv_le_ediv (by omega) <;> apply Int.add_le_add_right
  · exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  · exact Int.mul_le_mul_of_nonpos_left (by omega) (by omega)

private def scale : Nat := 10^12
private def halfPi : Nat := 1570796326795

/-- Fixed-point sin(πt/2) on [0,1]. Eight Taylor corrections through x^17.
    Endpoints are exact, independent of the fixed-point approximation. -/
private def quarterSin (t total : Nat) : Nat := Id.run do
  if t == total then return scale
  let x := halfPi * t / total
  let mut term := x
  let mut sum : Int := x
  for j in [1:9] do
    term := term * x * x / (scale^2 * (2*j) * (2*j+1))
    sum := if j % 2 == 1 then sum - term else sum + term
  return sum.toNat

/-- With z = sin(πt/2), sqrt(Blackman) = z sqrt(9 + 16z²) / 5.
    Return the AP0 code and the tangent magnitude per unit of normalized time. -/
private def blackman (lo span t total : Nat) : Nat × Nat :=
  let z := quarterSin t total
  let root := Nat.sqrt (9 * scale^2 + 16 * z^2)
  let value := lo + (span * z * root + 5 * scale^2 / 2) / (5 * scale^2)
  let cos := quarterSin (total - t) total
  let slope := span * halfPi * cos * (9 * scale^2 + 32 * z^2) /
    (5 * scale^3 * root)
  (value, slope)

private def sample (start : StaticTone) (target : RampTarget Source.Ty.Value)
    (t total : Nat) : Except String (StaticTone × Nat) := do
  let base := { start with phaseReset := false }
  match target with
  | .frequency f =>
    return ({base with freq := .ofUHz (blend start.freq.uHz f.uHz t total)}, 0)
  | .amplitude a curve =>
    let x := start.amp.toAp0.toNat
    let y := a.toAp0.toNat
    let (value, slope) := match curve with
      | .linear => ((blend x y t total).toNat, 0)
      | .sqrtBlackman => if x ≤ y then blackman x (y-x) t total
                         else blackman y (x-y) (total-t) total
    if h : value ≤ 0x7ffff then
      return ({base with amp := .ratio value 0x7ffff ⟨h, by decide⟩}, slope)
    throw "sampled amplitude outside full scale"

/-- Hermite coefficients with ordered Bernstein controls. Limit the sum of
    tangent magnitudes to three times the rounded endpoint separation. -/
private def hermite (a b : Amp) (left right width total : Nat) : CubicAxis Amp :=
  let delta := AxisUnits.units b - AxisUnits.units a
  let tangent (v : Nat) := (v * width + total/2) / total
  let budget := 3 * delta.natAbs
  let l := min budget (tangent left)
  let r := min (budget-l) (tangent right)
  let u := delta.sign * l
  let v := delta.sign * r
  ⟨a, u, 3*delta - 2*u - v, u + v - 2*delta, b⟩

/-- Each interval owns one wait. A step writes at the right edge.
A polynomial arms at the left edge. -/
inductive Slice where
  | step (dt : Duration) (t : StaticTone)
  | curve (poly : PolySegment) (lastSample : Bool)

inductive Sweep where
  | piecewise (xs : List PolySegment)
  | sampled (target : RampTarget Source.Ty.Value) (dt maxStep : Duration)

/-- Every rounded interval consumes its actual width. -/
def width (ticks n i : Nat) := knot ticks n (i+1) - knot ticks n i

theorem width_sum {t s : Nat} (ht : 0 < t) (hs : 0 < s) :
    let n := count t s
    ((List.range n).map (width t n)).sum = t := by
  have aux (j : Nat) :
      ((List.range j).map (width t (count t s))).sum = knot t (count t s) j := by
    induction j with
    | zero => simp [knot]
    | succ i ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simpa [width] using Nat.add_sub_of_le (Nat.le_of_lt (knot_width ht hs i).1)
  exact (aux _).trans (knot_end t s)

/-- Right endpoints also determine the next segment's start. The entire
plan is derived from one committed entry, before issuing the first row. -/
def sweep (c : RfChan r) (s : SbgShadow r) (request : Sweep) : Except String (List Slice) := do
  if s.staged.isSome then throw "uncommitted ramp entry"
  match request with
  | .piecewise xs =>
    if xs.isEmpty then throw "empty ramp"
    return xs.map fun p => .curve p false
  | .sampled target dt maxStep =>
    unless dt.cycles > 0 do throw "pulse or ramp duration must be positive"
    unless maxStep.cycles > 0 do throw "maxStep must be positive"
    let some mode := s.read c | throw "RF tone shadow is unknown"
    let some start := mode.held? | throw "expected steady tone"
    let ticks := dt.cycles.toNat
    let n := count ticks maxStep.cycles.toNat
    unless n == 1 || ticks / n ≥ parUpdCycles do throw "sampled ramp violates PAR_UPD spacing"
    let mut (prev, left) ← sample start target 0 ticks
    let mut rows := []
    for i in [:n] do
      let stop := knot ticks n (i+1)
      let w := width ticks n i
      let duration : Duration := ⟨w⟩
      let (next, right) ← sample start target stop ticks
      if c.caps.maxRampOrder == 0 then
        rows := Slice.step duration next :: rows
      else
        let mut poly := segment prev next.freq next.amp duration false
        if c.caps.maxRampOrder == 3 && target matches .amplitude _ .sqrtBlackman then
          poly := {poly with amp := hermite prev.amp next.amp left right w ticks}
        rows := .curve poly (stop == ticks) :: rows
      prev := next
      left := right
    return rows.reverse

/-- Protected resets in lifecycle code can request a ramp. A timed
source reset must first pass Compound.duration, which excludes this case. -/
def reset (c : RfChan r) (s : SbgShadow r) : Except String (Option Duration) := do
  if s.staged.isSome then throw "cannot reset an uncommitted tone"
  if let .keepNominal _ dt := c.safety then
    if c.idleTone.phaseReset || c.idleTone.amp.toAp0 == 0 then throw "invalid protected idle tone"
    -- Select a required return from the physical frequency. The ramp
    -- itself must still acquire its input through the owning carrier.
    if let some (_,.held t) := s.active.tone then
      if t.freq != c.idleTone.freq then return dt
  return none

/-- Every used lane gets a target, even at zero amplitude. The usual
capture rule can suppress a held, disarmed zero. Preserve its phase.
An absent target here records an obligation to check the cold entry. -/
def grid (c : RfChan r) (s : SbgShadow r) (target : Option StaticTone) : Except String (Option StaticTone) :=
  if s.staged.isSome then .error "uncommitted RF tone"
  else if target.isSome then .ok target
  else if s.unused then .ok none
  else match s.read c with
    | none => .error "unknown mute frequency"
    | some m => match m.freq.endpoint with
      | none => .error "unknown mute frequency"
      | some f =>
        let phase := if m.amp == .const .zero then m.phase else .zero
        .ok (some {freq := f, amp := .zero, phase})

theorem grid_unused {c : RfChan r} {s : SbgShadow r} (ok : grid c s none = .ok none) : s.unused := by
  simp [grid] at ok
  grind

theorem grid_mute {c : RfChan r} {s : SbgShadow r} {t} (ok : grid c s none = .ok (some t)) :
    t.amp = .zero ∧ t.phaseReset = false := by
  cases h : s.read c with
  | none => simp [grid,h] at ok; grind
  | some m =>
    cases hf : m.freq.endpoint <;> simp [grid,h,hf] at ok <;> grind

/-- Every knot stages its lanes simultaneously. One final capture stops
each lane exactly once in last-use order. -/
def stops (knots : List (MultiPolyKnot n)) : Except String (List (Fin n)) := do
  if knots.isEmpty then throw "empty bank ramp"
  let mut lanes := []
  for knot in knots do
    if knot.lanes.isEmpty then throw "empty bank knot"
    unless knot.lanes.all (fun (_,s) => s.duration.cycles == knot.duration.cycles) do
      throw "inconsistent knot duration"
    lanes := (knot.lanes.map Prod.fst ++ lanes).eraseDups
  return lanes

end CatSeq.Expansion
