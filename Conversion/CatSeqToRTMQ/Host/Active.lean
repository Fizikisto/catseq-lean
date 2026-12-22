import Conversion.CatSeqToRTMQ.Device.RampStop
import Conversion.CatSeqToRTMQ.Host.Requests
import RTMQ.Analysis.Active

open RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Lowering.ImageReplay
namespace CatSeq.Source
open RTMQ.RampMath Template RampStop BoardSelection
variable {s : Schema} {r : Rig} {caps : RwgCaps}

private theorem reset_stop {w : Word} {j : Fin 4} (h : Reload w j) (reset : Bool) :
    Reload (w ||| if reset then 16 else 0) j := by
  have lim : 28 + j.val < 32 := by omega
  cases reset <;> simp [Reload,derivativeOrder,lim] at h ⊢
  · exact h
  · exact ⟨h.1,h.2.1,.inl h.2.2⟩

theorem preserve_clear {a : RampAxis} {j : Fin 4} {rows : Active.Rows}
    (h : Cleared a j rows) (prior : Active.Rows) (supported : j.val ≤ caps.maxRampOrder.val) :
    Cleared a j (captureTarget caps prior rows) := by
  have writable : ToneSpec.rowWritable caps (coefficient a j) := by
    cases a <;> simp [ToneSpec.rowWritable,coefficient] <;> omega
  have control : ToneSpec.rowWritable caps (RampStop.control a) := by cases a <;> rfl
  simpa [Cleared,captureTarget,control,writable] using h

def activeAxis (a : RampAxis) (x : Active.Lane) :=
  match a with | .frequency => x.freq | .amplitude => x.amp

theorem clear_active {a : RampAxis} {j : Fin 4} {rows : Active.Rows}
    (h : Cleared a j rows) (x : Active.Lane) (t : Nat) :
    let live := x.apply t rows
    let axis := activeAxis a live
    axis.order = 0 ∧ axis.loaded j = some (t,0) := by
  rcases h with ⟨⟨zero,install,reload⟩,cleared⟩
  have step (y : Active.Axis) (ctrl : Word) (data : Fin 4 → Word)
      (z : derivativeOrder ctrl = 0) (i : ctrl.getLsbD 24) (r : ctrl.getLsbD (28+j.val))
      (v : data j = 0) :
      (y.apply t ctrl data).order = 0 ∧ (y.apply t ctrl data).loaded j = some (t,0) := by
    simp only [Active.Axis.apply,i,r,z,v,↓reduceIte];exact ⟨True.intro,True.intro⟩
  cases a with
  | frequency => exact step x.freq rows[1] (fun k => rows[2+k.val]'(by omega)) zero install reload cleared
  | amplitude => exact step x.amp rows[6] (fun k => rows[7+k.val]'(by omega)) zero install reload cleared

namespace RF

abbrev Old := Option SbgAxis

def beforeOrder (old : Old) := (old.getD {}).order

private theorem stopped {old : Old} (x : Word × BitVec 20) (reset : Bool)
    {j : Fin 4} (need : Required caps (beforeOrder old) j) :
    Reload (axisWord caps old x none reset) j := by
  have h := stop_reload (ctrl := RwgControl.control 0) (by decide) need.positive
    (Nat.le_min.mpr ⟨need.supported,need.live⟩)
  have nz : (beforeOrder old == 0) = false := by
    have := need.positive
    have := need.live
    simp;omega
  have static : (derivativeOrder (RwgControl.control 0) == 0) = true := by decide
  have mark := fun {w : Word} (a : Reload w j) => reset_stop a reset
  unfold beforeOrder at h nz
  simp only [axisWord,SbgAxis.resolve,SbgAxis.step,SbgAxis.record,Option.any_some,captureControl,
    axisReload,rampClearOrder,static,nz,Bool.and_false,Option.elim_none,Bool.false_eq_true,↓reduceIte]
  exact mark h

theorem omission (old : Old) (x : Word × BitVec 20) (reset : Bool)
    (none : (axisWord caps old x .none reset).getLsbD 28 = false) :
    ∃ v, old = some v ∧ v.base = some x ∧ v.order = 0 ∧ reset = false := by
  obtain ⟨eq,zero,ok,_⟩ := SbgAxis.omission (old.getD {}) caps x (RwgControl.control 0) reset (by decide) none
  cases old with
  | none => contradiction
  | some t => exact ⟨t,rfl,eq,zero,ok⟩

def priorAxis (a : RampAxis) (prior : Option Axes) : Old :=
  match a with
  | .frequency => prior.map Prod.fst
  | .amplitude => prior.map Prod.snd

theorem steady_cleared (a : RampAxis) (prior : Option Axes) (reset : Bool)
    (f : Word) (v p : BitVec 20) {j : Fin 4} (need : Required caps (beforeOrder (priorAxis a prior)) j) :
    Cleared a j (payload caps prior reset f v p none none).rows := by
  constructor
  · cases a with
    | frequency => exact stopped (f,p) reset need
    | amplitude => exact stopped (0,v) false need
  · have pos := need.positive
    have higher : j = 1 ∨ j = 2 ∨ j = 3 := by simp [Fin.ext_iff];omega
    cases a <;> rcases higher with rfl|rfl|rfl <;> rfl

private theorem line_word (old : Old) (x : Word × BitVec 20) (sc : Fin 8) (w : Word) :
    axisWord caps old x (some (RwgControl.control 1 sc,w)) false = RwgControl.control 1 sc := by
  have moving := (by decide : ∀ k : Fin 8, (derivativeOrder (RwgControl.control 1 k) == 0) = false) sc
  simp [axisWord,SbgAxis.resolve,SbgAxis.step,SbgAxis.record,captureControl,axisReload,
    rampClearOrder,moving,stopDerivatives]

theorem installed (old : Old) (x : Word × BitVec 20) (reset : Bool)
    (reload : (axisWord caps old x none reset).getLsbD 28) :
    (axisWord caps old x none reset).getLsbD 24 ∧ derivativeOrder (axisWord caps old x none reset) = 0 := by
  by_cases h : (old.getD {}).order = 0
  · simp only [axisWord,Option.elim_none,SbgAxis.resolve,SbgAxis.step,SbgAxis.record,Option.any_some,Option.elim_some,captureControl,axisReload,rampClearOrder,h,
      show derivativeOrder (RwgControl.control 0) = 0 from rfl,beq_self_eq_true,
      Bool.and_true,↓reduceIte,Nat.min_zero,stopDerivatives] at reload ⊢
    split at reload <;> rename_i same
    · cases reset <;> contradiction
    · rw [ite_eq_right same]
      cases reset <;> simp [derivativeOrder] <;> decide
  have pos : 0 < (old.getD {}).order := by omega
  by_cases live : 0 < caps.maxRampOrder.val
  · have q := stopped (caps := caps) (old := old) x reset (j := 1) ⟨by decide,live,pos⟩
    exact ⟨q.2.1,q.1⟩
  simp only [axisWord,Option.elim_none,SbgAxis.resolve,SbgAxis.step,SbgAxis.record,Option.any_some,captureControl,axisReload,rampClearOrder,
    show derivativeOrder (RwgControl.control 0) = 0 from rfl,
    show caps.maxRampOrder.val = 0 by omega,
    show ((old.getD {}).order == 0) = false from beq_eq_false_iff_ne.mpr h,
    Bool.and_false,Bool.false_eq_true,↓reduceIte,Nat.zero_min]
  cases reset <;> decide

theorem steady_base (old : Old) (x : Word × BitVec 20) (reset : Bool)
    (y : Active.Axis) (t : Nat) (data : Fin 4 → Word) :
    let code := axisWord caps old x none reset
    let next := y.apply t code data
    (next.order = 0 ∧ next.loaded 0 = some (t,data 0)) ∨
    ((∃ v, old = some v ∧ v.base = some x ∧ v.order = 0 ∧ reset = false) ∧ next.loaded 0 = y.loaded 0) := by
  intro code next
  cases h : code.getLsbD 28 with
  | true =>
    obtain ⟨a,b⟩ := installed (caps := caps) old x reset h
    left
    change (y.apply t code data).order = 0 ∧ _
    change code.getLsbD 24 = true at a
    change derivativeOrder code = 0 at b
    simp [next,Active.Axis.apply,a,b,h]
  | false =>
    refine .inr ⟨omission (caps := caps) old x reset h,?_⟩
    change (if code.getLsbD 28 then some (t,data 0) else y.loaded 0) = _
    rw [h]
    rfl

theorem moving {bits mul den d ticks ctrl w}
    (selected : Coefficient bits mul den d ticks (some (ctrl,w))) (change : d ≠ 0)
    (old : Old) (x : Word × BitVec 20) (y : Active.Axis) (t : Nat) (data : Fin 4 → Word)
    (slope : data 1 = w) :
    let code := axisWord caps old x (some (ctrl,w)) false
    let next := y.apply t code data
    next.order = 1 ∧ next.scale = ctrl.extractLsb' 20 3 ∧
      next.loaded 0 = some (t,data 0) ∧ next.loaded 1 = some (t,w) := by
  obtain ⟨v,h,_⟩ := selected
  have ord := (linear_control_form h).resolve_left (fun z => change z.1)
  obtain ⟨k,rfl⟩ := ord
  rw [line_word]
  have bits := (by decide : ∀ k : Fin 8,
      (RwgControl.control 1 k).getLsbD 24 ∧ (RwgControl.control 1 k).getLsbD 28 ∧
      (RwgControl.control 1 k).getLsbD 29 ∧ derivativeOrder (RwgControl.control 1 k) = 1) k
  simp [Active.Axis.apply,bits.1,bits.2.1,bits.2.2.1,bits.2.2.2,slope]

theorem Target.stopped {c : RfChan r} {b : Binding s} {before after prior op spec}
    (h : Target c b before after prior op spec) (static : staticAction op)
    (a : RampAxis) {j : Fin 4} (need : Required c.caps (beforeOrder (priorAxis a prior)) j)
    (base : Active.Rows) (live : Active.Lane) (t : Nat) :
    let actual := captureTarget c.caps base spec.rows
    let axis := activeAxis a (live.apply t actual)
    Cleared a j actual ∧ axis.order = 0 ∧ axis.loaded j = some (t,0) := by
  cases h with
  | @steady _ x f v p _ _ _ =>
    have h := preserve_clear (steady_cleared a prior x.reset f v p need) base need.supported
    exact ⟨h,clear_active h live t⟩
  | ramp => contradiction

end RF
end CatSeq.Source
