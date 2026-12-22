import RTMQ.Profile.Units
import Lean.Elab.StructInst
import RTMQ.Dialect.Board.RwgControl

namespace CatSeq
open RTMQ.Spec RTMQ.IR
export RTMQ.IR (Freq)

structure Duration where
  cycles : Int
  deriving DecidableEq, Ord, Repr

instance : Zero Duration := ⟨⟨0⟩⟩

instance : Add Duration := ⟨fun x y => ⟨x.cycles + y.cycles⟩⟩

instance : Sub Duration := ⟨fun x y => ⟨x.cycles - y.cycles⟩⟩

instance : Neg Duration := ⟨fun x => ⟨-x.cycles⟩⟩

instance : HMul Int Duration Duration := ⟨fun n x => ⟨n * x.cycles⟩⟩

instance : HMul Nat Duration Duration := ⟨fun n x => ⟨(n : Int) * x.cycles⟩⟩

instance : LE Duration := ⟨fun x y => x.cycles ≤ y.cycles⟩

instance : LT Duration := ⟨fun x y => x.cycles < y.cycles⟩

instance (x y : Duration) : Decidable (x ≤ y) := inferInstanceAs (Decidable (x.cycles ≤ y.cycles))

instance (x y : Duration) : Decidable (x < y) := inferInstanceAs (Decidable (x.cycles < y.cycles))

def Duration.ofPs? (ps : Int) : Option Duration :=
  if ps % (cyclePs : Int) = 0 then some ⟨ps / (cyclePs : Int)⟩ else none

def Duration.ns (n : Int) (_ : n % (Grid.cycleNs : Int) = 0 := by decide) : Duration := ⟨n / (Grid.cycleNs : Int)⟩

def Duration.checkedNs (n : Int) : Except String Duration :=
  if h : n % (Grid.cycleNs : Int) = 0 then .ok (ns n h) else .error s!"nanoseconds off the {Grid.cycleNs} ns grid"

def Duration.divExact (duration : Duration) (parts : Nat) : Except String Duration :=
  if parts > 0 && duration.cycles % parts == 0 then .ok ⟨duration.cycles / parts⟩
  else .error s!"duration {duration.cycles} ticks cannot be divided into {parts} equal intervals"

def Duration.us (n : Int) : Duration := ⟨Grid.perUs * n⟩

def Duration.ms (n : Int) : Duration := ⟨Grid.perMs * n⟩

def Duration.s (n : Int) : Duration := ⟨Grid.perSecond * n⟩

theorem Duration.exact_ps (n : Int) :
    ofPs? (n * 1_000_000) = some (us n) ∧
    ofPs? (n * 1_000_000_000) = some (ms n) ∧
    ofPs? (n * 1_000_000_000_000) = some (s n) := by
  have scaled (k : Int) : ofPs? (n * (k * cyclePs)) = some ⟨k * n⟩ := by
    rw [← Int.mul_assoc, Int.mul_comm n k]
    simp [ofPs?, Int.mul_ediv_cancel _ (show (cyclePs : Int) ≠ 0 by decide)]
  exact ⟨scaled Grid.perUs, scaled Grid.perMs, scaled Grid.perSecond⟩

instance : Zero Freq := ⟨⟨0⟩⟩

instance : Add Freq := ⟨fun x y => ⟨x.uHz + y.uHz⟩⟩

instance : Sub Freq := ⟨fun x y => ⟨x.uHz - y.uHz⟩⟩

instance : Neg Freq := ⟨fun x => ⟨-x.uHz⟩⟩

private def rounded (num den : Nat) : Nat := (num + den / 2) / den

end CatSeq

namespace RTMQ.IR.Freq
open RTMQ.Spec CatSeq

def ofUHz (n : Int) : Freq := ⟨n⟩

def mHz (n : Int) : Freq := ⟨n * 1000⟩

def hz (n : Int) : Freq := ⟨n * 1000000⟩

def khz (n : Int) : Freq := ⟨n * 1000000000⟩

def mhz (n : Int) : Freq := ⟨n * 1000000000000⟩

private def tuningWord (u : Int) : Word :=
  let mag := Int.ofNat (rounded (u.natAbs * RwgControl.freqMultiplier 1) RwgControl.clockUHz)
  BitVec.ofInt 32 (if u < 0 then -mag else mag)

def toFtw? (f : Freq) (passFactor : Nat := 1) : Option Word := do
  let u := f.uHz * passFactor
  guard (0 < passFactor && u.natAbs < RwgControl.clockUHz / 2)
  return tuningWord u

/-- The template has already proved the range for all assignments. -/
def toFtw (f : Freq) (passFactor : Nat)
    (_ : 0 < passFactor) (_ : (f.uHz * passFactor).natAbs < RwgControl.clockUHz / 2) : Word :=
  tuningWord (f.uHz * passFactor)

theorem toFtw_agrees (f : Freq) (p : Nat) (hp : 0 < p)
    (h : (f.uHz * p).natAbs < RwgControl.clockUHz / 2) :
    f.toFtw? p = some (f.toFtw p hp h) := by
  simp [Freq.toFtw?, Freq.toFtw, hp, h, guard]

end RTMQ.IR.Freq

namespace CatSeq
open RTMQ.Spec RTMQ.IR

namespace Freq
export RTMQ.IR.Freq (ofUHz mHz hz khz mhz toFtw? toFtw toFtw_agrees)
end Freq

/-- Signed exact derivatives in microhertz per core cycle raised to the
    derivative order. Linear rates can be formed from a delta and duration. -/
structure ChirpRate where
  numerator : Int
  denominator : Nat

def ChirpRate.over (deltaUHz : Int) (duration : Duration)
    (_ : 0 < duration.cycles := by decide) : ChirpRate :=
  ⟨deltaUHz, duration.cycles.toNat⟩

def signedRounded? (bits : Nat) (num : Int) (den : Nat) : Option (BitVec bits) := do
  guard (0 < den && 0 < bits)
  let mag := rounded num.natAbs den
  let value := if num < 0 then -(Int.ofNat mag) else Int.ofNat mag
  let bound : Int := Int.ofNat (2 ^ (bits - 1))
  guard (-bound ≤ value && value < bound)
  return BitVec.ofInt bits value

/-- A symmetric whole-domain certificate. Leave one magnitude code for
rounding. Point selection still accepts the extra negative code. -/
theorem signedRounded_valid (bits : Nat) (num : Int) (den : Nat)
    (pos : 0 < bits) (live : 0 < den)
    (safe : num.natAbs ≤ (2^(bits-1)-1) * den) :
    (signedRounded? bits num den).isSome := by
  have small : rounded num.natAbs den < 2^(bits-1) := by
    apply (Nat.div_lt_iff_lt_mul live).mpr
    have := Nat.div_lt_self live (by decide : 1 < 2)
    have hp : 0 < 2^(bits-1) := Nat.two_pow_pos _
    have hd : den ≤ 2^(bits-1)*den := Nat.le_mul_of_pos_left _ hp
    rw [Nat.sub_mul,Nat.one_mul] at safe
    omega
  have fit : let v : Int := if num < 0 then -(↑ (rounded num.natAbs den)) else ↑ (rounded num.natAbs den);
             -((2^(bits-1) : Nat) : Int) ≤ v ∧ v < ((2^(bits-1) : Nat) : Int) := by
    dsimp only
    split <;> omega
  simp [signedRounded?,guard,live,pos]
  simp at fit
  rw [ite_eq_left fit]
  rfl

-- RWG § Frequency and Amplitude Ramping, with time expressed in core cycles.
def rampScale (scale : Fin 8) : Nat := RwgControl.scaleFactor scale

private def ChirpRate.coeff? (rate : ChirpRate) (order : Nat) (scale : Fin 8)
    (passFactor : Nat) : Option Word := do
  guard (0 < passFactor)
  signedRounded? RwgControl.freqBits
    (rate.numerator * Int.ofNat (RwgControl.freqMultiplier passFactor * rampScale scale ^ order))
    (rate.denominator * RwgControl.clockUHz)

def ChirpRate.linearStep? (rate : ChirpRate) (scale : Fin 8 := 0)
    (passFactor : Nat := 1) : Option Word :=
  rate.coeff? 1 scale passFactor

def ChirpRate.cubicWords? (first second third : ChirpRate) (scale : Fin 8 := 0)
    (passFactor : Nat := 1) : Option (Word × Word × Word) := do
  return (← first.coeff? 1 scale passFactor, ← second.coeff? 2 scale passFactor,
          ← third.coeff? 3 scale passFactor)

structure Phase where
  toPof : BitVec 20
  deriving DecidableEq, Repr

def Phase.turns (p : Int) (q : Nat) (_ : 0 < q := by decide) : Phase :=
  let mag := Int.ofNat (rounded (p.natAbs * 2 ^ 20) q)
  ⟨BitVec.ofInt 20 (if p < 0 then -mag else mag)⟩

def Phase.deg (d : Int) : Phase := turns d 360

instance : Neg Phase := ⟨fun p => ⟨-p.toPof⟩⟩

structure Amp where
  toAp0 : BitVec 20
  bounded : toAp0.toNat ≤ 0x7ffff
  deriving DecidableEq, Repr

def Amp.ratio (num den : Nat) (valid : num ≤ den ∧ 0 < den := by decide) : Amp :=
  let v := rounded (num * 0x7ffff) den
  have bound : v < 0x80000 := by
    apply (Nat.div_lt_iff_lt_mul valid.2).2
    have := Nat.mul_le_mul_right 0x7ffff valid.1
    omega
  ⟨BitVec.ofNat 20 v, by
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 2 ^ 20)] using
      Nat.le_of_lt_succ bound⟩

def Amp.permille (n : Nat) (bounded : n ≤ 1000 := by decide) : Amp :=
  ratio n 1000 ⟨bounded, by decide⟩

/-- Step calibration. Select the last breakpoint at or below the request. -/
def Amp.fromTable (table : List (Nat × Amp)) (input : Nat) : Option Amp := do
  guard (table.Pairwise fun a b => a.1 < b.1)
  return (← table.reverse.find? (fun row => row.1 ≤ input)).2

def Phase.zero : Phase := .deg 0

def Amp.zero : Amp := .permille 0

structure StaticTone where
  freq : Freq
  amp : Amp
  phase : Phase := .zero
  phaseReset : Bool := false
  deriving DecidableEq

structure TonePatch where
  freq? : Option Freq := none
  amp? : Option Amp := none
  phase? : Option Phase := none
  phaseReset? : Option Bool := none

open Lean Elab Term in
/-- Record updates may infer their type from the source before the surrounding
    definition has a result type. Use the same source for patch field notation. -/
def patchRecordType (expected? : Option Expr) (sources? : Option (Syntax.TSepArray `term ",")) :
    TermElabM Expr := do
  if let some expected := expected? then
    let ty ← Meta.whnf expected
    unless ty.getAppFn.isMVar do return ty
  let some sources := sources? | throwUnsupportedSyntax
  let some src := sources.getElems[0]? | throwUnsupportedSyntax
  Meta.whnf (← Meta.inferType (← elabTerm src.raw none))

open Lean Elab Term in
/-- Keep the original optional projections and constructor arguments. In record
    literals the four physical names are also accepted without a question mark. -/
@[term_elab Lean.Parser.Term.structInst]
def elabTonePatchFields : TermElab := fun stx expected? => do
  let `({ $[$srcs?,* with]? $fields,* $[..%$ell?]? $[: $ty?]? }) := stx
    | throwUnsupportedSyntax
  let type ← patchRecordType expected? srcs?
  unless type.isAppOf ``TonePatch do throwUnsupportedSyntax
  let mut changed := false
  let mut result : Array (TSyntax ``Parser.Term.structInstField) := #[]
  for field in fields.getElems do
    let `(Parser.Term.structInstField| $id:ident := $value) := field
      | result := result.push ⟨field⟩
        continue
    unless #[`freq, `amp, `phase, `phaseReset].contains id.getId do
      result := result.push ⟨field⟩
      continue
    let optional := mkIdentFrom id (id.getId.appendAfter "?")
    -- An overloaded sign needs the physical payload as its expected type.
    let value ← match value with
      | `(-$_) => `(some $value)
      | _ => pure value
    result := result.push (← `(Parser.Term.structInstField| $optional:ident := $value))
    changed := true
  unless changed do throwUnsupportedSyntax
  let record ← `({ $[$srcs?,* with]? $result,* $[..%$ell?]? $[: $ty?]? })
  StructInst.elabStructInst record (some type)

inductive AxisMode (α : Type) where
  | const (val : α)
  | evolving (start : α) (endAtStop : Option α)
  deriving DecidableEq

def AxisMode.endpoint : AxisMode α → Option α
  | .const x => some x
  | .evolving _ x => x

def AxisMode.steady : AxisMode α → Bool
  | .const _ => true
  | _ => false

/-- A segment owns its lane until its closing capture, even when the
physical coefficients are constant. Only a held value can be inherited. -/
inductive ToneState (Held Segment : Type) where
  | held (tone : Held)
  | segment (motion : Segment)
  deriving DecidableEq

def ToneState.held? : ToneState H S → Option H
  | .held t => some t
  | .segment _ => none

def ToneState.segment? : ToneState H S → Option S
  | .held _ => none
  | .segment t => some t

theorem ToneState.exclusive (s : ToneState H S) :
    s.held?.isSome = !s.segment?.isSome := by
  cases s <;> rfl

structure SegmentAxes where
  freq : AxisMode Freq
  amp : AxisMode Amp
  phase : Phase
  deriving DecidableEq

abbrev OutputMode := ToneState StaticTone SegmentAxes

def StaticTone.mode (t : StaticTone) : OutputMode := .held t

def OutputMode.freq : OutputMode → AxisMode Freq
  | .held t => .const t.freq
  | .segment m => m.freq

def OutputMode.amp : OutputMode → AxisMode Amp
  | .held t => .const t.amp
  | .segment m => m.amp

def OutputMode.phase : OutputMode → Phase
  | .held t => t.phase
  | .segment m => m.phase

def OutputMode.phaseReset : OutputMode → Bool
  | .held t => t.phaseReset
  | .segment _ => false

/-- Physical port latching depends on the axes, independently of
whether the source interval is still open. -/
def OutputMode.constantAxes (m : OutputMode) := m.freq.steady && m.amp.steady

/-- Coefficients use microhertz for frequency and signed AP0 counts for amplitude. -/
class AxisUnits (α : Type) where
  units : α → Int

instance : AxisUnits Freq := ⟨fun f => f.uHz⟩

instance : AxisUnits Amp := ⟨fun a => a.toAp0.toNat⟩

structure CubicAxis (α : Type) where
  c0 : α
  (c1 c2 c3 : Int)
  endVal : α

abbrev CubicAxis.cubic {α} := @CubicAxis.mk α

def CubicAxis.const (x : α) : CubicAxis α := ⟨x, 0, 0, 0, x⟩

def CubicAxis.linear [AxisUnits α] (x y : α) : CubicAxis α :=
  ⟨x, AxisUnits.units y - AxisUnits.units x, 0, 0, y⟩

def CubicAxis.smooth [AxisUnits α] (x y : α) : CubicAxis α :=
  let d := AxisUnits.units y - AxisUnits.units x
  ⟨x, 0, 3 * d, -2 * d, y⟩

structure PolySegment where
  duration : Duration
  freq : CubicAxis Freq
  amp : CubicAxis Amp
  phase : Phase := .zero

structure MultiPolyKnot (n : Nat) where
  duration : Duration
  lanes : List (Fin n × PolySegment)

open Lean in
private def unitLiteral (x : Term) (scale divisor : Nat) (kind : Name) : MacroM Term := do
  let literal := x.raw.isNatLit?.map (fun n => (n, false, 0)) <|> x.raw.isScientificLit?
  if let some (m, divide, e) := literal then
    let num := m * scale * (if divide then 1 else 10 ^ e)
    let den := divisor * (if divide then 10 ^ e else 1)
    let n := quote num
    let d := quote den
    if kind == `amp then
      if num > den then Macro.throwErrorAt x "amplitude outside [0, 1]"
      return ← `(Amp.ratio $n $d)
    if kind == `phase then return ← `(Phase.turns $n $d)
    if num % den != 0 then Macro.throwErrorAt x "literal is off the physical unit grid"
    let v := quote (num / den)
    if kind == `time then return ← `(Duration.mk $v)
    return ← `(Freq.mk $v)
  let k := quote scale
  let d := quote divisor
  if kind == `time then
    if divisor == Grid.cycleNs then
      return ← `(by
        first
        | exact Duration.ns $x (by simp only [Grid.cycleNs, cyclePs]; omega)
        | exact Duration.checkedNs $x)
    return ← `(Duration.mk (($x : Int) * $k))
  if kind == `freq then return ← `(Freq.mk (($x : Int) * $k))
  if kind == `phase then return ← `(Phase.turns $x $d)
  return ← `(Amp.ratio $x 1)

scoped macro:max x:term:max "·ns" : term => unitLiteral x 1 Grid.cycleNs `time

scoped macro:max x:term:max "·us" : term => unitLiteral x Grid.perUs 1 `time

scoped macro:max x:term:max "·ms" : term => unitLiteral x Grid.perMs 1 `time

scoped macro:max x:term:max "·s" : term => unitLiteral x Grid.perSecond 1 `time

scoped macro:max x:term:max "·Hz" : term => unitLiteral x 1000000 1 `freq

scoped macro:max x:term:max "·kHz" : term => unitLiteral x 1000000000 1 `freq

scoped macro:max x:term:max "·MHz" : term => unitLiteral x 1000000000000 1 `freq

scoped macro:max x:term:max "·FS" : term => unitLiteral x 1 1 `amp

scoped macro:max x:term:max "·turn" : term => unitLiteral x 1 1 `phase

scoped macro:max x:term:max "·deg" : term => unitLiteral x 1 360 `phase

scoped macro "+" x:term:75 : term => `(($x))

end CatSeq
