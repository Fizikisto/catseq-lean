import Conversion.CatSeqToRTMQ.Device.Call
import Scheduling.Dialect.Call
import Scheduling.Timeline
import RTMQ.Analysis.Projection
import RTMQ.Dialect.Func.RTFunc

namespace CatSeq.Source.MasterPulse
open RTMQ.Spec RTMQ.IR
variable {r : Rig} (p : MasterPulse r)

/-- A canonical qualified spelling survives the public IC1 record. -/
def validExport (symbol : Lean.Name) : Bool :=
  let name := symbol.toString
  !symbol.getPrefix.isAnonymous && name.toName == symbol &&
    (name.splitOn ".").all fun part => match part.toList with
      | [] => false
      | c :: cs => Lean.isIdFirst c && cs.all Lean.isIdRest

def timing : Scheduling.CallTiming := (CallPlan.pulse p).timing

def transferCost := (IsoContract.mk 0 {}).roundtrip true

def signature : RTCallContract :=
  ⟨0,0,true,some ⟨p.completion - transferCost,{}⟩⟩

theorem signature_cost (h : transferCost ≤ p.completion) :
    p.signature.roundtripCycles? = some p.completion := by
  change some (transferCost + (p.completion - transferCost)) = _
  rw [Nat.add_sub_of_le h]

def mask : Word := 1 <<< p.pin.val

def occupied : Scheduling.ResourceWindow :=
  p.timing.occupied

/-- Source writes occur at 0 and duration. Convert both to machine issue
cycles relative to CALL. Only the selected bit changes. -/
def first : Nat := (p.timing.origin - (r.boards[p.board].issueDelay p.pin.val : Int)).toNat

def calibrated : Bool :=
  p.width > 0 && CallABI.entry true ≤ p.first &&
    p.first + p.width + 1 + CallABI.leave true ≤ p.completion

theorem calibrated_cost (h : p.calibrated) :
    p.signature.roundtripCycles? = some p.completion := by
  apply p.signature_cost
  simp only [calibrated,Bool.and_eq_true,decide_eq_true_eq] at h
  change CallABI.entry true + CallABI.leave true + 0 ≤ p.completion
  omega

/-- One pulse contract for fixed imports and symbolic widths. Coordinates
are on the caller clock. Only finish advances its logical cursor. -/
structure Window (τ : Type) where
  issue : τ
  rising : τ
  falling : τ
  finish : τ
  completion : τ
  release : τ

def window [Add τ] [Sub τ] (ticks : Int → τ) (start width : τ) (reentry : Nat) : Window τ :=
  let issue := start - ticks p.origin
  let delay := ticks (r.boards[p.board].issueDelay p.pin.val)
  let finish := start + width
  let completion := issue + width + ticks p.overhead
  ⟨issue,start - delay,finish - delay,finish,completion,completion + ticks reentry⟩

/-- At the installed width both edge offsets and the full reservation
agree with the imported contract, independently of the caller origin. -/
theorem fixed_window (valid : p.calibrated) (start : Int) (reentry : Nat) :
    let w := p.window id start p.width reentry
    w.rising = w.issue + p.first ∧ w.falling = w.rising + p.width ∧
      w.finish = start + p.width ∧ w.release = w.issue + p.timing.rearm reentry := by
  simp [calibrated,first,timing,CallPlan.pulse,CallABI.entry,ptrJumpCycles] at valid
  simp [window,overhead,first,timing,CallPlan.pulse,Scheduling.CallTiming.rearm]
  omega

end CatSeq.Source.MasterPulse

namespace CatSeq.Syscall
open Source Template RTMQ.IR RTMQ.Spec
variable {r : Rig} {s : Schema}

structure WidthCall (r : Rig) (s : Schema) where
  private mk ::
  profile : MasterPulse r
  domain : Field
  start : Time s
  width : Time s
  reentry : Nat

namespace WidthCall

def ofTime (p : MasterPulse r) (domain : Field) (width start : Time s) (reentry : Nat) :
    Except String (WidthCall r s) := do
  let .width p domain width reentry ← Transport.selectWidth .template p domain width reentry
  unless domain.lower.kind == .duration && domain.upper.kind == .duration &&
      domain.lower.scalar > 0 && domain.lower.scalar ≤ p.width && p.width ≤ domain.upper.scalar &&
      domain.lower.scalar ≤ width.lower.cycles && width.upper.cycles ≤ domain.upper.scalar do
    throw "width outside syscall contract"
  unless MasterPulse.validExport p.symbol && p.calibrated do
    throw "invalid pulse identity or calibration"
  return ⟨p,domain,start,width,reentry⟩

variable (c : WidthCall r s)

def window := c.profile.window (fun i => Time.fixed ⟨i⟩) c.start c.width c.reentry
def issue := c.window.issue
def finish := c.window.finish
def risingIssue := c.window.rising
def fallingIssue := c.window.falling
def completion := c.window.completion
def release := c.window.release
def padding := c.profile.overhead - CallABI.entry true - (CallABI.leave true + 1)

/-- The installed leaf transfers directly to its rising word. After the
falling word only a bounded interlock may precede the link return. -/
def linked : Except String (PLift (
    c.risingIssue = c.issue + Time.fixed ⟨CallABI.entry true⟩ ∧
    CallABI.entry true + (CallABI.leave true + 1) ≤ c.profile.overhead ∧
    c.padding ≤ timMinLoad)) :=
  if h : c.risingIssue = c.issue + Time.fixed ⟨CallABI.entry true⟩ ∧
      CallABI.entry true + (CallABI.leave true + 1) ≤ c.profile.overhead ∧
      c.padding ≤ timMinLoad then .ok ⟨h⟩
  else .error "unsupported transfer calibration"

def abi (b : Binding s) := CallPlan.width c.profile c.domain c.width c.reentry b
def timing (b : Binding s) : Scheduling.CallTiming := (c.abi b).timing

theorem cost (b : Binding s) :
    (c.timing b).completion = (c.width.eval b).cycles.toNat + c.profile.overhead := rfl

/-- Specializing the symbolic ABI to the installed width restores every
edge offset, device effect and transfer cost. The caller may require
additional reentry time. -/
theorem installed (b : Binding s) (valid : c.profile.calibrated)
    (same : (c.width.eval b).cycles = c.profile.width) :
    let p := CallPlan.pulse c.profile
    (c.abi b).timing = p.timing ∧ (c.abi b).use = p.use ∧
      (c.abi b).clobbers = p.clobbers ∧ (c.abi b).ready = p.timing.rearm c.reentry := by
  have fits : c.profile.width ≤ c.profile.completion := by
    simp only [MasterPulse.calibrated,Bool.and_eq_true,decide_eq_true_eq] at valid
    omega
  simp [abi,CallPlan.width,CallPlan.pulse,CallPlan.ready,same,MasterPulse.overhead,
    Nat.add_sub_of_le fits]

def occupied (b : Binding s) : Scheduling.ResourceWindow :=
  (c.timing b).occupied c.reentry
def join (other : Time s) := c.finish.join other
def requireReady (next : Time s) : Except String (PLift (∀ b, c.release.eval b ≤ next.eval b)) :=
  if h : c.release.before next then .ok ⟨Time.before_sound h⟩
  else .error "CALL release or rearm crosses next deadline"

theorem shift (b : Binding s) :
    c.finish.eval b = c.start.eval b + c.width.eval b ∧
    c.release.eval b = c.issue.eval b + c.width.eval b +
      (⟨c.profile.overhead⟩ : Duration) + ⟨c.reentry⟩ := by
  simp [finish,release,issue,window,MasterPulse.window]

theorem release_agrees (b : Binding s) (pos : 0 ≤ (c.width.eval b).cycles) :
    (c.release.eval b).cycles = (c.issue.eval b).cycles + ((c.timing b).rearm c.reentry : Nat) := by
  rw [(shift c b).2]
  change (c.issue.eval b).cycles + (c.width.eval b).cycles + (c.profile.overhead : Int) + c.reentry = _
  simp [timing,abi,CallPlan.width,Scheduling.CallTiming.rearm,MasterPulse.overhead]
  omega

end WidthCall

end CatSeq.Syscall
