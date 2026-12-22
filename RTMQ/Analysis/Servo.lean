import RTMQ.Checker.BoardState
import RTMQ.Dialect.Board.Plan

namespace RTMQ.IR.Feedback
open RTMQ.Spec

def blank : Word := 0x80000
def readMua (i : Fin 2) : Word := BitVec.ofNat 32 (0x18 + i.val) <<< 20
def clock (i : Fin 2) : Word := BitVec.ofNat 32 (i.val + 1) <<< 28
def live (i : Fin 2) : Word := clock i ||| readMua i

def parallelCode (x : BitVec 20) : BitVec 16 := ((x ^^^ 0x80000) >>> 4).truncate 16

def constant (c : DdsAmplitudeCode) : BitVec 20 :=
  (c.bits ++ (0 : BitVec 4)) ^^^ 0x80000

theorem constant_code (c : DdsAmplitudeCode) : parallelCode (constant c) = c.bits := by
  unfold parallelCode constant
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [hk]
  change (c.bits ++ (0 : BitVec 4)).getLsbD (4 + k) = _
  rw [BitVec.getLsbD_append]
  simp [hk]

/-- The caller supplies a globally fresh occurrence for each dynamic freeze,
including separate branches, iterations and invocations. -/
structure Sample where
  board : Nat
  lane : Fin 2
  generation : Nat
  occurrence : Nat
  deriving Repr, DecidableEq

inductive Code where
  | literal (bits : BitVec 16)
  | sampled (id : Sample)
  deriving Repr, DecidableEq

/-- Additional facts only. Gate, route and coefficients come from the actual
ordered ServoWrite transfer. A snapshot alone supplies no sample. -/
structure Facts where
  generation : Option Nat := none
  held : Option Sample := none
  code : Option Code := none
  deriving Repr, DecidableEq, Inhabited

def Facts.join (a b : Facts) : Facts :=
  {generation := if a.generation == b.generation then a.generation else none
   held := if a.held == b.held && a.generation == b.generation then a.held else none
   code := if a.code == b.code then a.code else none}

theorem joined {a b : Facts} {h : Sample} (ok : (a.join b).held = some h) :
    a.held = some h ∧ b.held = some h ∧ a.generation = b.generation := by
  simp only [Facts.join, Bool.and_eq_true, beq_iff_eq] at ok
  split at ok <;> grind

/-- An ordered pair only for resume. Setup is attached to the final anchor. -/
structure Transaction where
  before : Option ServoAnchor := none
  anchor : ServoAnchor
  setup : List DspSetting := []
  deriving Repr, DecidableEq

def transaction (i : Fin 2) : ServoIntent → Transaction
  | .freeze => {anchor := .hold}
  | .blank => {anchor := .route blank}
  | .restoreHeld | .pulseStart => {anchor := .route (readMua i)}
  | .resumeFeedback => {before := some (.route (live i)), anchor := .start}
  | .showLive => {anchor := .route (live i)}
  | .setStatic c => {anchor := .route ((constant c).zeroExtend 32)}
  | .setSetpoint x =>
    {anchor := .route blank, setup := [⟨.mixB, clock i ||| (BitVec.ofInt 20 x.value).zeroExtend 32⟩]}

def edgePlan (i : Fin 2) : FeedbackEdge → ServoAnchor × List DspSetting
  | .reconnect => (.route (live i), [])
  | .commit op => let t := transaction i op; (t.anchor,t.setup)

theorem reconnect_plan (i : Fin 2) :
    (transaction i .resumeFeedback).before = some (edgePlan i .reconnect).1 := rfl

theorem enable_spacing (i : Fin 2) :
    RspOp.enableCycles = (RspOp.servoPlan i .start).cycles := rfl

/-- Check the supported chain separately from the current gate and mux.
Trust in the kernel and the external DDS mode belongs to task admission. -/
def sameBank (i : Fin 2) (l : RspLane) : Bool :=
  let cfg : RunningServo := ⟨l.regs, l.kernel, l.preload⟩
  cfg.matches i {l with gate := 1, route := live i}

def canRead (b : Nat) (i : Fin 2) (l : RspLane) (s : Facts) (pulse : Bool) : Bool :=
  l.gate == 0 && (l.route == blank || (!pulse && (l.route == live i || l.route == readMua i))) &&
    sameBank i l && s.held.any fun h =>
      h.board == b && h.lane == i && s.generation == some h.generation

/-- Conditional transfer. Each new identity incurs a last-valid and stable
bus obligation. Raw writes, ownership changes and cuts invalidate these
facts. Admission must discharge every use before execution. -/
def transfer (b : Nat) (i : Fin 2) (occ : Nat) (l : RspLane) (s : Facts) :
    ServoIntent → Option Facts
  | .freeze => do
    let k ← s.generation
    guard (l.gate == 1 && l.route == live i && sameBank i l)
    return {s with held := some ⟨b,i,k,occ⟩}
  | .blank =>
    some {s with held := if l.gate == 0 then s.held else none, code := some (.literal 0)}
  | op@(.restoreHeld) | op@(.pulseStart) => do
    guard (canRead b i l s (op == .pulseStart))
    let h ← s.held
    return {s with code := some (.sampled h)}
  | .resumeFeedback => do
    guard (l.gate == 0 && s.generation.isSome && sameBank i l &&
      (l.route == live i || l.route == blank || l.route == readMua i))
    return {s with held := none}
  | .showLive => do
    guard (l.gate == 1 && l.route == blank && s.generation.isSome && sameBank i l)
    return {s with held := none, code := none}
  | .setStatic c => do
    guard (l.gate == 0)
    return {s with held := none, code := some (.literal c.bits)}
  | .setSetpoint _ => do
    guard (l.gate == 0 && l.route == blank && sameBank i l)
    return {generation := some occ, code := some (.literal 0)}

theorem restore_identity {b i occ l s out}
    (ok : transfer b i occ l s .restoreHeld = some out) :
    ∃ id, s.held = some id ∧ out.held = some id ∧ out.code = some (.sampled id) ∧
      id.board = b ∧ id.lane = i ∧ s.generation = some id.generation := by
  have tag : (ServoIntent.restoreHeld == ServoIntent.pulseStart) = false := rfl
  cases he : s.held with
  | none => simp [transfer, canRead, he, guard] at ok
  | some h =>
    by_cases good : canRead b i l s false
    · simp [tag, transfer, good, he, guard] at ok
      simp [canRead, he] at good
      exact ⟨h,rfl,by rw [← ok],by rw [← ok],good.2.1.1,good.2.1.2,good.2.2⟩
    · simp [tag, transfer, good, guard] at ok
      contradiction

/-- A returning body that ends with a blank can be reused with the same
sample. No induction over a parameter domain or numerical sample. -/
theorem pulse_preserves {b i occ l s h}
    (ok : canRead b i l s true) (held : s.held = some h) (stopped : l.gate = 0) :
    let pulse := fun state => (transfer b i occ l state .pulseStart).bind fun restored =>
      transfer b i (occ+1) {l with route := readMua i} restored .blank
    pulse {s with code := some (.literal 0)} = some {s with code := some (.literal 0)} := by
  have again : canRead b i l {s with code := some (.literal 0)} true := ok
  simp [held] at again
  simp [transfer, guard, again, held, stopped]

theorem resume_consumes {b i occ l s out}
    (ok : transfer b i occ l s .resumeFeedback = some out) : out.held = none := by
  simp [transfer, guard] at ok
  split at ok
  · simp at ok; rw [← ok]
  · contradiction

end RTMQ.IR.Feedback
