import RTMQ.Dialect.Board.Plan
import RTMQ.Dialect.Board.Merge
import CatSeq.Dialect.Time
import RTMQ.Analysis.Projection

namespace CatSeq
open RTMQ.IR Template

/-- A movable stage must finish by the coordinate. A transfer owns its
entry and exit interval. Only a commit fixes a physical output edge. -/
inductive IssueKind where
  | commit
  | prepare (lane : Fin 128)
  | call (callee : Nat)
  deriving DecidableEq

/-- Calibrated operation within one structured region. The typed payload
retains the original access, state obligations and diagnostic context.
The indexed representation carries the slope alongside the intercept. -/
structure TimedOp (τ α : Type) where
  private mk ::
  channel : Nat
  desired : τ
  delay : Nat
  kind : IssueKind
  payload : α

namespace TimedOp

def project (board : BoardDescriptor) (channel : Nat) (desired : τ)
    (kind : IssueKind) (payload : α) (read := false) (path := 0) : TimedOp τ α :=
  ⟨channel,desired,board.issueDelay channel read path,kind,payload⟩

def issue (x : TimedOp Int α) := x.desired - x.delay

/-- Coincident port strobes share the issue slot. The last compensated
output owns the release bound, independent of traversal order. -/
def releaseOwner (x y : TimedOp τ α) := if x.delay < y.delay then y else x

theorem releaseOwner_latest (x y : TimedOp Int α) (same : x.issue = y.issue) :
    (x.releaseOwner y).desired = max x.desired y.desired := by
  unfold issue at same
  unfold releaseOwner
  split <;> omega

def withPayload (x : TimedOp τ α) (payload : β) : TimedOp τ β :=
  ⟨x.channel,x.desired,x.delay,x.kind,payload⟩


def symbolic (x : TimedOp (Time s) α) :=
  x.desired - Time.fixed ⟨x.delay⟩

def bind (x : TimedOp (Time s) α) (b : Binding s) : TimedOp Int α :=
  ⟨x.channel,(x.desired.eval b).cycles,x.delay,x.kind,x.payload⟩

theorem bind_issue (x : TimedOp (Time s) α) (b : Binding s) :
    (x.bind b).issue = (x.symbolic.eval b).cycles := by
  simp [bind, issue, symbolic, Time.eval_sub, Time.eval_fixed]
  rfl

theorem calibrated (b : BoardDescriptor) (ch : Nat) (tick : Int) (k : IssueKind)
    (x : α) (read : Bool) (path : Nat) :
    (project b ch tick k x read path).issue + path + b.trigSkew +
      (if read then 0 else (b.outputDelay ch : Int)) = tick :=
  b.calibrated tick ch path read

/-- Work before the coordinate, issue occupancy at it and the final
release relative to the effect. CALL transfer and exit are checked by
the callee contract and grid. Only its argument preloads enter this sum. -/
structure Budget where
  prepare : Nat
  issueSlots : Nat
  release : Nat
  deriving DecidableEq

def Budget.peripheral (kind : IssueKind) (p : PeripheralPlan) (extra := 0) : Budget :=
  let movable := kind matches .prepare _
  ⟨extra + p.prepare.length + (if movable then 1 else 0),
    if movable then 0 else 1, if p.strobePorts != 0 then RTMQ.Spec.parUpdCycles else 1⟩

theorem Budget.accounted (kind : IssueKind) (p : PeripheralPlan) (extra : Nat) :
    let b := peripheral kind p extra
    b.prepare + b.issueSlots = extra + p.cycles := by
  cases kind <;> simp [peripheral,PeripheralPlan.cycles,Nat.add_assoc]

/-- The first projection is the work needed through preparation,
the second includes occupancy of the commit slot. -/
def Budget.reserve (b : Budget) (work : Nat) :=
  (work + b.prepare, work + b.prepare + b.issueSlots)

/-- Lead and drain constraints for one deadline after coalescing. The
consumer takes the maximum over its domain, preserving signed pre-roll. -/
def Budget.envelope [Add τ] [Sub τ] (b : Budget) (work : Nat)
    (ticks : Nat → τ) (issue desired : τ) : τ × τ × Nat :=
  let (need,used) := b.reserve work
  (ticks need - issue, desired + ticks b.release, used)

theorem Budget.reserve_peripheral (k : IssueKind) (p : PeripheralPlan) (extra work : Nat) :
    ((peripheral k p extra).reserve work).2 = work + (extra + p.cycles) := by
  simp only [reserve, Nat.add_assoc, accounted]

/-- One charged row, in source coordinates. The signed issue includes
calibration. Release is measured relative to the requested observation. -/
structure Demand where
  cost : Budget
  issue : Int
  desired : Int

structure Span where
  work : Nat := 0
  lead : Nat := 0
  tail : Nat := 0

def Span.add (duration : Nat) (s : Span) (d : Demand) : Span :=
  let (l,r,w) := d.cost.envelope s.work (fun n => (n : Int)) d.issue d.desired
  ⟨w,max s.lead l.toNat,max s.tail (r.toNat-duration)⟩

/-- Use the common lead constraint relative to the last occupied slot. -/
def Budget.follow (cost : Budget) (release issue : Int) :=
  (Span.add 0 {} ⟨cost,issue-release,0⟩).lead

theorem Budget.follow_iff (cost : Budget) (release issue : Int) (gap : Nat) :
    cost.follow release issue ≤ gap ↔ release + cost.prepare ≤ issue + gap := by
  simp only [follow,Span.add,envelope,reserve]
  omega

/-- A single origin covers every prefix, including later rows whose
preparation must move to the left of the first physical commitment. -/
def Covers (lead stop : Nat) : Nat → List Demand → Prop
  | _, [] => True
  | w, d::ds =>
    (w : Int) + d.cost.prepare ≤ lead + d.issue ∧
    d.desired + d.cost.release ≤ (stop : Int) ∧
    Covers lead stop (w + d.cost.prepare + d.cost.issueSlots) ds

theorem cover_iff (duration : Nat) (ds : List Demand) (s : Span) (lead stop : Nat) :
    let out := ds.foldl (Span.add duration) s
    out.lead ≤ lead ∧ out.tail ≤ stop ↔
      s.lead ≤ lead ∧ s.tail ≤ stop ∧ Covers lead (duration+stop) s.work ds := by
  induction ds generalizing s with
  | nil => simp [Covers]
  | cons d ds ih =>
    simp only [List.foldl_cons,ih,Covers,Span.add,Budget.envelope,Budget.reserve]
    by_cases h : Covers lead (duration+stop) (s.work + d.cost.prepare + d.cost.issueSlots) ds <;> simp [h] <;> omega

theorem envelope_bind (p : Budget) (work : Nat) (issue desired : Time s) (b : Binding s) :
    let (x,y,n) := p.envelope work (fun t => Time.fixed ⟨t⟩) issue desired
    ((x.eval b).cycles,(y.eval b).cycles,n) =
      p.envelope work Int.ofNat (issue.eval b).cycles (desired.eval b).cycles := by
  simp [Budget.envelope,Time.eval_sub,Time.eval_add,Time.eval_fixed]
  exact ⟨rfl,rfl⟩

/-- Clients prove coincidence in their own time domain. A stage owns
its lane exclusively. PDM edits require explicit touched masks. -/
def merge (i : BoardId r) (kind : IssueKind) (masks : Option (RTMQ.Spec.Word × RTMQ.Spec.Word)) :
    (k : BoardKind) → BoardOp k → BoardOp k → Except String (BoardOp k)
  | .rwg _, .pdmWrite x, .pdmWrite y => do
    unless kind == .commit do throw "incompatible simultaneous sites"
    let some (prior,mask) := masks | throw "PDM merge requires masks"
    return .pdmWrite (← mergePdm x prior mask y)
  | k, a, b => do
    unless kind == .commit do throw "incompatible simultaneous sites"
    mergeOps i k a b

end TimedOp

end CatSeq
