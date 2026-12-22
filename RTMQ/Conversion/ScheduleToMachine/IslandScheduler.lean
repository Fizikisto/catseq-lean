import Scheduling.Calendar
import Scheduling.Boundary
import Std.Data.TreeMap
import RTMQ.Analysis.Projection
import RTMQ.Dialect.Schedule.RigidIsland
import RTMQ.Conversion.FuncToMachine.RTFuncCompiler

namespace RTMQ.Lowering
open RTMQ.Spec RTMQ.IR

inductive WaitMode | loopFixed3Word | probeCompact deriving DecidableEq

namespace IslandScheduler

/-- Schedule coordinates use t - first. Translation to the interval origin
    permits compensation even when the original intercept is smaller than the skew. -/
def anchor (d : ParamDomain) (e : CycleExpr) : CycleExpr := ⟨e.a,e.eval d.first⟩
export Scheduling.Placement (later earlier before before_sound)

def physicalIssue (source : CycleExpr) (lead delay : Nat) : Option CycleExpr :=
  earlier (later source lead) delay

def localIssue (m : RigidIsland r d) (i : BoardId r) (s : Site r.boards[i].kind) :=
  physicalIssue (anchor d s.desired) m.lead (r.boards[i].issueDelay s.channel)

theorem compensation (m : RigidIsland r d) (i : BoardId r) (s : Site r.boards[i].kind)
    (h : localIssue m i s = some x) (j : d.Index) :
    x.eval j + r.boards[i].trigSkew + r.boards[i].outputDelay s.channel =
      m.lead+s.desired.eval (d.param j) := by
  simp [localIssue,BoardDescriptor.issueDelay,physicalIssue,earlier,Option.bind_eq_some_iff,guard] at h
  obtain ⟨h,rfl⟩ := h
  simp [anchor,later,Scheduling.CycleExpr.eval,ParamDomain.param,Nat.mul_add] at *
  omega

/-- Converting a shared logical anchor to the physical clock also requires
    the two entry clocks and both calibrated delays to share a reference. -/
theorem familyCall_issue_eq (m : RigidIsland r d) (i k : BoardId r)
    (a : Site r.boards[i].kind) (b : Site r.boards[k].kind) (j : d.Index)
    (ha : localIssue m i a = some x) (hb : localIssue m k b = some y)
    (anchorEq : a.desired.eval (d.param j) = b.desired.eval (d.param j))
    (epoch : entryA + r.boards[k].trigSkew + r.boards[k].outputDelay b.channel =
      entryB + r.boards[i].trigSkew + r.boards[i].outputDelay a.channel) :
    entryA + x.eval j = entryB + y.eval j := by
  have left := compensation m i a ha j
  have right := compensation m k b hb j
  omega

/-- Argument setup ends at the physical CALL issue for any scan point. -/
theorem literalSetup_issue (h : earlier due (literalArgWords args).length = some start) (j : Nat) :
    start.eval j + CallABI.literalCycles args.length = due.eval j := by
  simp [earlier,literalArgWords_length,guard,Option.bind_eq_some_iff] at h
  obtain ⟨le,rfl⟩ := h
  simp only [Scheduling.CycleExpr.eval]
  omega

def timerBounds (span : Nat) (x y : CycleExpr) :=
  before span (later x Gap.Load.immediate.minDelay) y && before span y (later x Gap.Load.immediate.maxDelay)

/-- A variable gap always occupies three words in loop mode. -/
inductive Piece (mode : WaitMode) (span : Nat)
  | words (xs : List Instr)
  | linear (cycles : Nat)
  | timer (start stop : CycleExpr) (bounds : timerBounds span start stop)
  | compact (start stop : CycleExpr) (probe : mode = .probeCompact)

def Piece.emit (p : Piece mode span) (j : Nat) : List Instr :=
  match p with
  | .words xs => xs
  | .linear n => linearWait n
  | .timer x y _ => timWait (y.eval j-x.eval j)
  | .compact x y _ => Gap.emit .minWords (y.eval j-x.eval j)

theorem variableWait_sound [BoardIO B] (s : NodeState (CohExt B)) (x y : CycleExpr)
    (bounds : timerBounds span x y) (j : Fin (span+1)) (q : Quiet s)
    (room : s.pc+2 < ichCapacity) (clear : s.pendingResume = false) :
    ∃ u, runBody s ((Piece.timer (mode := .loopFixed3Word) x y bounds).emit j) = some u ∧
      u.wallClock + x.eval j = s.wallClock + y.eval j := by
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp bounds
  have hj : j.val ≤ span := by have := j.isLt; omega
  have a := before_sound lo hj
  have b := before_sound hi hj
  simp only [later,Scheduling.CycleExpr.eval,← Nat.add_assoc,Gap.Load.minDelay,Gap.Load.maxDelay,Gap.Load.offset,timMinLoad] at a b
  obtain ⟨_,u,run,_,clock,_⟩ := wait_tim_sound s (y.eval j-x.eval j)
    (by unfold Scheduling.CycleExpr.eval; omega) (by unfold Scheduling.CycleExpr.eval; omega) q room clear
  exact ⟨u,run,by unfold Scheduling.CycleExpr.eval at *; omega⟩

def gap (mode : WaitMode) (span : Nat) (x y : CycleExpr) : Option (Piece mode span) := do
  let constant := span == 0 || x.a == y.a
  if probe : mode = .probeCompact then
    guard (if constant then before span x y && before span y (later x (2^32))
           else timerBounds span x y)
    return .compact x y probe
  if constant && !Gap.useTimer .fixed (y.b-x.b) then
    guard (x.b ≤ y.b)
    return .linear (y.b-x.b)
  if h : timerBounds span x y then return .timer x y h
  none

structure CallSite where
  fn : Nat
  entry : BlockId
  due : CycleExpr
  desired : CycleExpr
  effect : Nat → IslandObservation → IslandObservation

structure Segment (mode : WaitMode) (span : Nat) where
  pieces : List (Piece mode span)
  target : Option CallSite

def Segment.block (s : Segment mode span) (id j : Nat) : LinkBlock :=
  let term := match s.target with
    | none => RelocTerm.fallthrough (id+1)
    | some call => RelocTerm.call call.entry (id+1)
  ⟨s.pieces.flatMap (·.emit j),term⟩

inductive Work
  /-- Retain the lane and row through allocation. A template can fill its
  checked payload without inferring selectors from emitted instructions. -/
  | tone (rows : List ToneRow)
  | words (xs : List Instr)
  | transfer (index cost : Nat)
  | call (fn cost : Nat) (desired : CycleExpr) (effect : Nat → IslandObservation → IslandObservation)

structure Slot where
  start : CycleExpr
  work : Work

def Slot.stop (s : Slot) := later s.start <| match s.work with
  | .tone rows => (rows.flatMap ToneRow.words).length
  | .words xs => xs.length
  | .call _ cost .. | .transfer _ cost => cost

/-- Earliest requirement at each end of the scan. Minima suffice even when
    different accesses determine the two endpoints. -/
abbrev FirstNeeds := Vector (Option (Nat × Nat)) 4

private def recordFirst (v : FirstNeeds) (p : Fin 4) (span : Nat) (at_ : CycleExpr) :=
  let t := (at_.b,at_.eval span)
  v.set p (some ((v[p].map (fun old => (min old.1 t.1,min old.2 t.2))).getD t))

structure IslandBoundary where
  (firstStrobe firstTone : FirstNeeds := .replicate 4 none)
  (strobeReady toneReady : Vector CycleExpr 4 := .replicate 4 (.fixed 0))

def fitsNext (span : Nat) (period release : CycleExpr) (first_ : Option (Nat × Nat)) :=
  first_.all fun (lo,hi) =>
    Scheduling.Boundary.recurrence release.b period.b 1 lo &&
    Scheduling.Boundary.recurrence (release.eval span) (period.eval span) 1 hi

def IslandBoundary.fitsAfter (next prev : IslandBoundary) (span : Nat) (period : CycleExpr) :=
  (List.finRange 4).all fun p =>
    fitsNext span period prev.strobeReady[p] next.firstStrobe[p] &&
    fitsNext span period prev.toneReady[p] next.firstTone[p]

/-- For any demand represented by the two minima, one boundary check covers
    every scan point and all adjacent iterations, including a nonzero epoch. -/
theorem repeatBoundary_sound (ok : fitsNext span period release (some (lo,hi)))
    (first_ : CycleExpr) (left : lo ≤ first_.b) (right : hi ≤ first_.eval span)
    (j : Nat) (hj : j ≤ span) (epoch iteration : Nat) :
    epoch + iteration*period.eval j + release.eval j ≤
      epoch + (iteration+1)*period.eval j + first_.eval j := by
  have ends : release.b ≤ period.b+lo ∧ release.eval span ≤ period.eval span+hi := by
    simpa [fitsNext, Scheduling.Boundary.recurrence, Scheduling.Boundary.handoff] using ok
  have both : before span release (period.plus first_) := by
    apply Bool.and_eq_true_iff.mpr
    constructor
    · exact decide_eq_true (Nat.le_trans ends.1 (Nat.add_le_add_left left _))
    · apply decide_eq_true
      rw [Scheduling.CycleExpr.eval_plus]
      exact Nat.le_trans ends.2 (Nat.add_le_add_left right _)
  have h := before_sound both hj
  rw [Scheduling.CycleExpr.eval_plus] at h
  rw [Nat.add_mul,Nat.one_mul]
  omega

structure Booking extends IslandBoundary where
  servo : Vector RspLane 2 := .replicate 2 {}
  servoFence : CycleExpr := .fixed 0
  ready : List (PeripheralResource × CycleExpr) := []
  pdmKnown : Bool := false
  staging : StagingBank := {}
  callFence : CycleExpr := .fixed 0
  laneRelease : Std.TreeMap Nat CycleExpr := {}

/-- Calls own their internal staging writes. Only the explicit exit
contract can be carried across the call. -/
def Booking.afterCall (b : Booking) (servo : Vector RspLane 2) (stop : CycleExpr) : Booking :=
  {b with servo, callFence := stop, staging := {}, pdmKnown := false}

private def Booking.deadlines (b : Booking) : PeripheralResource → List CycleExpr
  | .strobePort p => [b.strobeReady[p]]
  | .tonePort p => [b.toneReady[p]]
  | key => b.ready.filterMap fun (k,t) => if k == key then some t else none

private def Booking.need (b : Booking) (span : Nat) (key : PeripheralResource) (t : CycleExpr) :=
  match key with
  | .strobePort p => {b with firstStrobe := recordFirst b.firstStrobe p span t}
  | .tonePort p => {b with firstTone := recordFirst b.firstTone p span t}
  | _ => b

private def Booking.release (b : Booking) (key : PeripheralResource) (t : CycleExpr) :=
  match key with
  | .strobePort p => {b with strobeReady := b.strobeReady.set p t}
  | .tonePort p => {b with toneReady := b.toneReady.set p t}
  | _ => {b with ready := (key,t) :: b.ready}

/-- The first demand is checked at both affine endpoints. The last release
    replaces the incoming deadline only for a resource released by the call. -/
def applyWindow (span : Nat) (due incoming : CycleExpr) (w : Scheduling.ResourceWindow) : Option CycleExpr :=
  let fits n :=
    Scheduling.Boundary.handoff incoming.b due.b n &&
    Scheduling.Boundary.handoff (incoming.eval span) (due.eval span) n
  if w.firstNeed.all fits && w.lastRelease.all fits then
    some (w.lastRelease.elim incoming (later due)) else none

theorem applyWindow_sound (ok : applyWindow span due incoming w = some out)
    (j : Nat) (hj : j ≤ span) :
    (∀ n ∈ w.firstNeed, incoming.eval j ≤ due.eval j+n) ∧
    out.eval j = w.exitReady (due.eval j) (incoming.eval j) := by
  have same (n : Nat) :
      (Scheduling.Boundary.handoff incoming.b due.b n &&
       Scheduling.Boundary.handoff (incoming.eval span) (due.eval span) n) =
        before span incoming (later due n) := by
    simp only [Scheduling.Boundary.handoff, before, later, Scheduling.CycleExpr.eval, Nat.add_assoc]
    rfl
  simp only [applyWindow, same] at ok
  split at ok
  · cases ok
    obtain ⟨needs,releases⟩ := Bool.and_eq_true_iff.mp ‹(_ && _) = true›
    constructor
    · intro n hn
      change w.firstNeed = some n at hn
      have h : before span incoming (later due n) := by simpa [hn] using needs
      simpa [later,Scheduling.CycleExpr.eval,Nat.add_assoc] using before_sound h hj
    · cases h : w.lastRelease with
      | none => simp [Scheduling.ResourceWindow.exitReady,h]
      | some r =>
        have fit : before span incoming (later due r) := by simpa [h] using releases
        have ready : incoming.eval j ≤ due.eval j+r := by
          simpa [later,Scheduling.CycleExpr.eval,Nat.add_assoc] using before_sound fit hj
        simp only [Scheduling.ResourceWindow.exitReady,h,Option.elim_some,Nat.max_eq_right ready]
        simp [later,Scheduling.CycleExpr.eval,Nat.add_assoc]
  · contradiction

private def bookCall (b : Booking) (span : Nat) (due : CycleExpr) (c : CallBoundary) :
    Option Booking := do
  let mut out := b
  for p in List.finRange 4 do
    let strobe ← applyWindow span due b.strobeReady[p] c.strobe[p]
    let tone ← applyWindow span due b.toneReady[p] c.tone[p]
    if let some n := c.strobe[p].firstNeed then out := out.need span (.strobePort p) (later due n)
    if let some n := c.tone[p].firstNeed then out := out.need span (.tonePort p) (later due n)
    out := {out with strobeReady := out.strobeReady.set p strobe, toneReady := out.toneReady.set p tone}
  return out

structure Deadline where
  stageLabel : String
  board : Nat
  endpoint : String
  sourceTick : CycleExpr
  calibratedIssueCycle : CycleExpr

/-- Ordered reservation table for a single board. Each entry is an actual
    machine interval. Times are affine throughout a scan domain. -/
structure CalendarEntry (α : Type) where
  start : CycleExpr
  length : Nat
  payload : α
  context : Deadline
  preservesSelector : Bool := false

namespace CalendarEntry

def stop (e : CalendarEntry α) := later e.start e.length

end CalendarEntry

abbrev Calendar (α : Type) := Std.TreeMap Nat (CalendarEntry α)

structure ScheduleError extends Deadline where
  blocker : String
  availableCycles : Nat
  requiredCycles : Nat
  signedIssue : Option Int := none

def ScheduleError.render (e : ScheduleError) :=
  s!"stageLabel={e.stageLabel} board={e.board} {e.endpoint} sourceTick={e.sourceTick.b} calibratedIssueCycle={e.signedIssue.getD e.calibratedIssueCycle.b} blocker={e.blocker} availableCycles={e.availableCycles} requiredCycles={e.requiredCycles}"

namespace Calendar

def timeline (c : Calendar α) (span : Nat) : Scheduling.Placement.Timeline (CalendarEntry α) :=
  ⟨c, CalendarEntry.start, CalendarEntry.stop, span⟩

def lock (c : Calendar α) (ctx : Deadline) (span : Nat) (start : CycleExpr) (width : Nat) (v : α) :
    Except ScheduleError (Calendar α) := do
  if width == 0 then return c
  let some placed := (timeline c span).reserve ⟨start,width,v,ctx,false⟩
    | throw {ctx with blocker := "rigid issue collision", availableCycles := 0, requiredCycles := width}
  return placed.val

/-- Successful insertion preserves all old reservations at every scan point. -/
theorem lock_valid {c out : Calendar α} (v : (timeline c span).Valid)
    (ok : lock c ctx span start width payload = .ok out) :
    (timeline out span).Valid ∧ ∀ (k : Nat) (y : CalendarEntry α),
      c[k]? = some y → out[k]? = some y := by
  unfold lock at ok
  split at ok
  · cases ok
    exact ⟨v,fun _ _ h => h⟩
  next nonzero =>
    cases h : (timeline c span).reserve ⟨start,width,payload,ctx,false⟩ with
    | none => simp [h,throw,MonadExcept.throw] at ok
    | some result =>
      simp [h] at ok
      cases ok
      apply v.reserve (x := ⟨start,width,payload,ctx,false⟩) _ result
      have nz : width ≠ 0 := by simpa using nonzero
      intro j _
      simp [timeline,CalendarEntry.stop,later,Scheduling.CycleExpr.eval]
      omega

end Calendar

private def stagePayload : (k : BoardKind) → IslandOp k → Option (Fin 128 × ToneSpec)
  | .rwg _, .peripheral (.rwgStage idx spec) => some (idx,spec)
  | _, _ => none

/-- Scheduling consumes a symbolic entry and ABI, without inspecting function blocks. -/
abbrev CallLookup := Nat → Option (BlockId × RTCallContract)

private def fixedSlot (lookup : CallLookup) (s : Site k) (due : CycleExpr) : Option Slot := do
  match s.op with
  | .callIso fn _ effect =>
    let (_,sig) ← lookup fn
    return ⟨due,.call fn (← sig.roundtripCycles?) s.desired effect⟩
  | .peripheral op =>
    let p ← lowerBoardOp k op 19
    return ⟨due,.words [p.issue]⟩

private def annotate (ctx : Deadline) (message : String) (available required : Nat) : ScheduleError :=
  {ctx with blocker := message,availableCycles := available,requiredCycles := required}

open Scheduling.Placement (frontier coincides byDeadline)

open Scheduling.Placement.Timeline (Prepared Positioned)

def prepareRow (r : ToneRow) := Prepared.mk r r.words.length r.narrowLiteral

def placedRow {ops : List (Prepared ToneRow)} (step : Positioned ops) : ToneRow :=
  {step.data with select := step.inlineSetup || step.data.narrowLiteral}

/-- The selected row is a requested dirty row. Its emitted words occupy
exactly the reserved width, including a selector for narrow literals. -/
theorem placedRow_exact {tone : ToneSpec} (step : Positioned ((tone.dirtyRows idx caps known).map prepareRow)) :
    step.data ∈ tone.dirtyRows idx caps known ∧
    (placedRow step).lane = idx ∧ (placedRow step).words.length = step.width := by
  obtain ⟨op,mem,eq,w,embedded⟩ := step.source
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  refine ⟨eq ▸ hr, ?_⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  simp only [prepareRow] at eq w embedded
  rw [w]
  unfold placedRow
  rw [eq]
  simp only [ToneRow.words,ToneRow.narrowLiteral,writeWord] at *
  cases h : step.inlineSetup
  · simp; split <;> simp_all
  · simp only [embedded h]; exact ⟨trivial,rfl⟩

def selectorNeutral : Instr → Bool
  | .amk .. | .clo .. => true
  | _ => false

private def resources (span : Nat) (ctx : Deadline) (k : BoardKind) (b : Booking)
    (start : CycleExpr) (p : PeripheralPlan) : Except ScheduleError Booking := do
  let timing := p.timing k
  let mut out := b
  for n in timing.needs do
    for r in b.deadlines n.resource do
      let t := later start n.cycle
      unless before span r t do
        let dead := match n.resource with | .strobePort _ | .tonePort _ => true | _ => false
        throw (annotate ctx (if dead then "14-cycle PAR_UPD dead zone" else "peripheral dependency")
          (if dead then t.b + parUpdCycles - r.b else t.b) (if dead then parUpdCycles else r.b))
    out := out.need span n.resource (later start n.cycle)
  return timing.releases.foldl (fun acc e => acc.release e.resource (later start e.cycle)) out

/-- The only two target representations of a deferred peripheral instruction. -/
inductive Encoding : Type → Type
  | machine : Encoding Work
  | projected {k : BoardKind} (op : BoardOp k) (v : Value) : Encoding (RTStmt k)

def Encoding.setup (e : Encoding α) (reg : Reg) (offset width : Nat) (words : List Instr) : α :=
  match e with
  | .machine => .words words
  | .projected op v => .peripheralPart op v reg (.setup offset width)

/-- Machine issue words come from the plan, never from an arbitrary replacement.
Projected calls retain the reserved operation and result destination. -/
def Encoding.issue (e : Encoding α) (p : PeripheralPlan) (reg : Reg) : α → Option α :=
  match e with
  | .machine => fun
    | .words [w] => if w = p.issue then some (.words [(p.withScratch reg).issue]) else none
    | _ => none
  | .projected .. => fun
    | .peripheral op v => some (.peripheralPart op v reg .issue)
    | _ => none

theorem Encoding.machine_issue {old out : Work}
    (ok : machine.issue p reg old = some out) :
    old = .words [p.issue] ∧ out = .words [(p.withScratch reg).issue] := by
  simp only [issue] at ok
  split at ok
  · split at ok
    · cases ok
      simp_all
    contradiction
  contradiction

theorem Encoding.projected_issue {old out : RTStmt k} {op : BoardOp k}
    (ok : (projected op v).issue p reg old = some out) :
    ∃ a b, old = .peripheral a b ∧ out = .peripheralPart a b reg .issue := by
  simp only [issue] at ok
  split at ok
  · cases ok
    exact ⟨_,_,rfl,rfl⟩
  contradiction

namespace Calendar

def refine (c : Calendar α) (ctx : Deadline) (e : Encoding α) (plan : PeripheralPlan)
    (reg : Reg) (neutral : Bool) : Except ScheduleError (Calendar α) := do
  let due := ctx.calibratedIssueCycle
  let err := annotate ctx "invalid peripheral reservation" 0 1
  let some row := c[due.b]? | throw err
  unless row.start == due && row.length == 1 && row.context.calibratedIssueCycle == due do throw err
  let some word := e.issue plan reg row.payload | throw err
  return c.insert due.b {row with payload := word, preservesSelector := neutral}

theorem refine_spec {c out : Calendar α} {ctx : Deadline}
    (ok : refine c ctx e plan reg neutral = .ok out) :
    let due := ctx.calibratedIssueCycle
    (∃ row word, c[due.b]? = some row ∧ row.start = due ∧ row.length = 1 ∧
      row.context.calibratedIssueCycle = due ∧ e.issue plan reg row.payload = some word ∧
      out[due.b]? = some {row with payload := word, preservesSelector := neutral}) ∧
      ∀ k : Nat, k ≠ due.b → out[k]? = c[k]? := by
  unfold refine at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp_all
  subst out
  refine ⟨Std.TreeMap.getElem?_insert_self, fun k ne => ?_⟩
  simp [Std.TreeMap.getElem?_insert,Ne.symm ne]

/-- Payload refinement changes neither the key set nor any interval. -/
theorem refine_shape {c out : Calendar α}
    (ok : refine c ctx e plan reg neutral = .ok out) (k : Nat) :
    out[k]?.map (fun r => (r.start,r.length,r.context)) =
      c[k]?.map (fun r => (r.start,r.length,r.context)) := by
  obtain ⟨⟨row,w,old,_,_,_,_,new⟩,rest⟩ := refine_spec ok
  by_cases eq : k = ctx.calibratedIssueCycle.b
  · subst k; rw [old,new]; rfl
  rw [rest _ eq]

private theorem prior {c out : Calendar α} {k : Nat} {x : CalendarEntry α}
    (ok : refine c ctx e plan reg neutral = .ok out) (hx : out[k]? = some x) :
    ∃ y, c[k]? = some y ∧ x.start = y.start ∧ x.stop = y.stop := by
  have h := refine_shape ok k
  rw [hx] at h
  cases hy : c[k]? with
  | none => simp [hy] at h
  | some y =>
    simp [hy] at h
    exact ⟨y,rfl,h.1,by simp [CalendarEntry.stop,h.1,h.2.1]⟩

theorem refine_valid {c out : Calendar α} (v : (timeline c span).Valid)
    (ok : refine c ctx e plan reg neutral = .ok out) :
    (timeline out span).Valid := by
  constructor
  · intro k x hx
    obtain ⟨_,h,a,_⟩ := prior ok hx
    exact (congrArg Scheduling.CycleExpr.b a).trans (v.key h)
  · intro k x hx j hj
    obtain ⟨_,h,a,b⟩ := prior ok hx
    change x.start.eval j < x.stop.eval j
    rw [a,b]
    exact v.positive h j hj
  · intro k l x y hx hy lt j hj
    obtain ⟨_,h,_,b⟩ := prior ok hx
    obtain ⟨_,g,a,_⟩ := prior ok hy
    change x.stop.eval j ≤ y.start.eval j
    rw [a,b]
    exact v.ordered h g lt j hj

end Calendar

/-- One slot per materialized operand. Each GLO/GHI atom stays contiguous.
    Zero tail width represents a single lease and creates no calendar row. -/
structure MaskSlots (span : Nat) (fence previous due : CycleExpr) (w z : Nat) where
  first : CycleExpr
  last : CycleExpr
  ready : ∀ j ≤ span, max (fence.eval j) (previous.eval j) ≤ first.eval j ∧
    first.eval j + w ≤ last.eval j ∧ last.eval j + z + 1 ≤ due.eval j

def maskSlots (c : Calendar α) (span : Nat) (fence previous due hi : CycleExpr)
    (edge : earlier due 1 = some hi) (w z : Nat) :
    Option (MaskSlots span fence previous due w z) := do
  let lo := frontier span fence previous
  let last ← (if hz : z = 0 then some (⟨hi,by intro j _; simp [hz]⟩ :
      {x : CycleExpr // ∀ j ≤ span, x.eval j + z ≤ hi.eval j})
    else (c.timeline span).latest lo hi z |>.map fun v => ⟨v.val,fun j h => (v.property j h).2⟩)
  let first ← (c.timeline span).latest lo last.val w
  return ⟨first.val,last.val,by
    intro j hj
    have front := Scheduling.Placement.frontier_sound fence previous hj
    have endAt : hi.eval j + 1 = due.eval j := by
      simp [earlier,guard,Option.bind_eq_some_iff] at edge
      obtain ⟨_,rfl⟩ := edge
      simp [Scheduling.CycleExpr.eval]
      omega
    have finish := last.property j hj
    exact ⟨Nat.le_trans front (first.property j hj).1,(first.property j hj).2,by omega⟩⟩

theorem mask_encoding (split : p.splitMask = some (m,v,a))
    (ok : Encoding.machine.issue p reg old = some out) :
    out = .words [v.issue a reg] ∧
    (p.withScratch reg).prepare = loadImm reg m ++ v.tailWords reg ++ [.nop .next] := by
  rw [(Encoding.machine_issue ok).2]
  simp [PeripheralPlan.withScratch,split,PeripheralPlan.stageMask]

theorem pdm_literal (p : PeripheralPlan) (clear : Bool) :
    (knownLiteral p clear).issue = p.issue := by
  unfold knownLiteral
  split
  · split <;> rfl
  rfl

theorem literal_encoding (plain : p.splitMask = none)
    (ok : Encoding.machine.issue p reg old = some out) :
    out = old := by
  obtain ⟨rfl,rfl⟩ := Encoding.machine_issue ok
  simp [PeripheralPlan.withScratch,plain]

theorem servo_encoding (bank : Fin 2) (anchor : ServoAnchor) (setup : List DspSetting)
    (ok : Encoding.machine.issue (RspOp.servoPlan bank anchor setup) reg old = some out) :
    out = .words [.clo anchor.addr (anchor.value.truncate 20) .next] := by
  rw [(Encoding.machine_issue ok).2]
  rfl

abbrev MaskLeases := Std.TreeMap Nat CycleExpr

/-- Finalize an already locked peripheral deadline. Both island code and
    projected function bodies consume this same allocation. Each half-word
    pair is indivisible, and its source register stays live until the issue. -/
structure RigidIssue (α : Type) where
  context : Deadline
  start : CycleExpr
  width : Nat
  payload : α
  ports : BitVec 4 := 0
  call : Bool := false
  preservesSelector : Bool := false

def RigidIssue.matchesRow (i : RigidIssue α) (row : CalendarEntry α) : Prop :=
  row.start = i.start ∧ row.length = i.width ∧ row.context = i.context

/-- What remains of a fixed reservation after selector-neutrality metadata
changes. Equality at every key also rules out extra rows. -/
def Calendar.records (c : Calendar α) (fixed : List (RigidIssue α)) : Prop :=
  ∀ key : Nat, c[key]?.map (fun row => (row.start,row.length,row.context,row.payload)) =
    (fixed.find? (fun i => i.start.b == key)).map (fun i => (i.start,i.width,i.context,i.payload))

/-- Only distinct fixed issues, at their original affine coordinates, may
extend past their deadline. All other entries are bounded preparations. -/
structure Plan (span : Nat) (fixed : List (RigidIssue α)) (fits : α → Nat → Bool) where
  rows : Calendar α
  valid : (Calendar.timeline rows span).Valid
  unique : (fixed.map (·.start.b)).Nodup
  cover : ∀ i ∈ fixed, ∃ row, rows[i.start.b]? = some row ∧ i.matchesRow row
  legal : ∀ {k : Nat} {row}, rows[k]? = some row → fits row.payload row.length ∧
    ((∃ i ∈ fixed, i.matchesRow row) ∨ before span row.stop (later row.context.calibratedIssueCycle 1))

namespace Plan
variable {fits : α → Nat → Bool} {fixed : List (RigidIssue α)}

def empty : Plan span [] fits :=
  ⟨{},Scheduling.Placement.Timeline.valid_empty _ _ _,by simp,by simp,by simp⟩

private def add (c : Plan span fixed fits) (row : CalendarEntry α) (more : List (RigidIssue α))
    (one : (more = [] ∧ before span row.stop (later row.context.calibratedIssueCycle 1)) ∨
      ∃ i, more = [i] ∧ i.matchesRow row) : Except ScheduleError (Plan span (more ++ fixed) fits) := do
  if h : row.length ≠ 0 ∧ fits row.payload row.length then
    let some out := (Calendar.timeline c.rows span).reserve row |
      throw (annotate row.context "rigid issue collision" 0 row.length)
    have v := c.valid
    have fresh : c.rows[row.start.b]? = none := v.fresh out.property.2
    have pos : ∀ j ≤ span, row.start.eval j < row.stop.eval j := by
      intro j _
      simp [CalendarEntry.stop,later,Scheduling.CycleExpr.eval]
      exact Nat.pos_of_ne_zero h.1
    have placed := v.reserve pos out
    have new : out.val[row.start.b]? = some row := by
      rw [out.property.1]; exact Std.TreeMap.getElem?_insert_self
    return ⟨out.val,placed.1,by
      rcases one with ⟨rfl,_⟩|⟨i,rfl,same⟩
      · exact c.unique
      refine List.nodup_cons.mpr ⟨?_,c.unique⟩
      intro mem
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
      obtain ⟨_,found,_⟩ := c.cover b hb
      change b.start.b = i.start.b at eq
      rw [eq,← same.1,fresh] at found
      contradiction, by
      intro i mem
      rcases List.mem_append.mp mem with left|right
      · rcases one with ⟨rfl,_⟩|⟨j,rfl,same⟩
        · contradiction
        have := List.mem_singleton.mp left
        subst i
        exact ⟨row,same.1 ▸ new,same⟩
      obtain ⟨b,hb,eq⟩ := c.cover i right
      exact ⟨b,placed.2 _ _ hb,eq⟩, by
      intro k a ha
      rw [out.property.1,Std.TreeMap.getElem?_insert] at ha
      split at ha
      · cases ha
        refine ⟨h.2,?_⟩
        rcases one with ⟨_,time⟩|⟨i,rfl,same⟩
        · exact .inr time
        exact .inl ⟨i,by simp,same⟩
      obtain ⟨width,prior⟩ := c.legal ha
      refine ⟨width, prior.imp_left ?_⟩
      rintro ⟨i,mem,same⟩
      exact ⟨i,List.mem_append_right _ mem,same⟩⟩
  throw (annotate row.context "invalid encoded width" 0 row.length)

def prepare (c : Plan span fixed fits) (ctx : Deadline) (start : CycleExpr)
    (width : Nat) (v : α) : Except ScheduleError (Plan span fixed fits) := do
  if width == 0 then return c
  if h : before span (later start width) (later ctx.calibratedIssueCycle 1) then
    c.add ⟨start,width,v,ctx,false⟩ [] (.inl ⟨rfl,h⟩)
  else throw (annotate ctx "preload after deadline" 0 width)

def rigid (c : Plan span fixed fits) (i : RigidIssue α) :
    Except ScheduleError (Plan span (i :: fixed) fits) :=
  c.add ⟨i.start,i.width,i.payload,i.context,!i.call && i.width == 1 && i.preservesSelector⟩
    [i] (.inr ⟨i,rfl,rfl,rfl,rfl⟩)

theorem rigid_records {c : Plan span fixed fits} {i : RigidIssue α} {out}
    (prior : c.rows.records fixed) (ok : c.rigid i = .ok out) :
    out.rows.records (i::fixed) := by
  unfold rigid add at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i res _
  cases ok
  intro key
  simp [res.property.1,Calendar.timeline,Std.TreeMap.getElem?_insert,List.find?_cons]
  by_cases same : i.start.b = key
  · simp [same]
  · simp [same,beq_eq_false_iff_ne.mpr same]; exact prior key

def refine (c : Plan span fixed fits) (ctx : Deadline) (e : Encoding α) (p : PeripheralPlan)
    (reg : Reg) (neutral : Bool) : Except ScheduleError (Plan span fixed fits) := do
  match ok : Calendar.refine c.rows ctx e p reg neutral with
  | .error err => throw err
  | .ok rows =>
    let key := ctx.calibratedIssueCycle.b
    if width : rows[key]?.any (fun x => fits x.payload x.length) then
      return ⟨rows,Calendar.refine_valid c.valid ok,c.unique,by
        intro i hi
        obtain ⟨x,hx,same⟩ := c.cover i hi
        have eq := Calendar.refine_shape ok i.start.b
        rw [hx] at eq
        cases found : rows[i.start.b]? with
        | none => simp [found] at eq
        | some y =>
          simp [found] at eq
          exact ⟨y,rfl,by unfold RigidIssue.matchesRow; rw [eq.1,eq.2.1,eq.2.2]; exact same⟩,by
        intro k y hy
        by_cases same : k = key
        · subst k
          rw [hy] at width
          have eq := Calendar.refine_shape ok key
          rw [hy] at eq
          cases old : c.rows[key]? with
          | none => simp [old] at eq
          | some x =>
            simp [old] at eq
            refine ⟨width,?_⟩
            simp only [CalendarEntry.stop,RigidIssue.matchesRow,eq.1,eq.2.1,eq.2.2]
            exact (c.legal old).2
        rw [(Calendar.refine_spec ok).2 k same] at hy
        exact c.legal hy⟩
    throw (annotate ctx "invalid refined width" 0 1)

/-- A successful nonempty preparation fills one previously free key. -/
theorem prepare_insert {c out : Plan span fixed fits} {ctx at_ width v}
    (pos : width ≠ 0) (ok : c.prepare ctx at_ width v = .ok out) :
    c.rows[at_.b]? = none ∧
      out.rows = c.rows.insert at_.b ⟨at_,width,v,ctx,false⟩ := by
  unfold prepare at ok
  simp only [beq_iff_eq,pos,↓reduceIte] at ok
  split at ok <;> try contradiction
  unfold add at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i x hx
  cases ok
  exact ⟨c.valid.fresh x.property.2,x.property.1⟩

theorem refine_effect {c out : Plan span fixed fits} {ctx e plan reg neutral}
    (ok : c.refine ctx e plan reg neutral = .ok out) :
    Calendar.refine c.rows ctx e plan reg neutral = .ok out.rows := by
  unfold refine at ok
  split at ok <;> try contradiction
  simp only at ok
  split at ok <;> try contradiction
  cases ok
  assumption

end Plan

theorem Calendar.literal_records {c out : Calendar Work} {fixed : List (RigidIssue Work)}
    {ctx : Deadline} {p : PeripheralPlan} {reg neutral}
    (plain : p.splitMask = none) (prior : c.records fixed)
    (ok : c.refine ctx .machine p reg neutral = .ok out) : out.records fixed := by
  intro k
  rw [← prior k]
  obtain ⟨⟨x,w,hx,_,_,_,issued,hw⟩,others⟩ := refine_spec ok
  by_cases key : k = ctx.calibratedIssueCycle.b
  · subst k
    rw [hx,hw,literal_encoding plain issued]
    rfl
  rw [others k key]

theorem Plan.literal_records {fixed : List (RigidIssue Work)} {c out : Plan span fixed fits}
    {ctx : Deadline} {p : PeripheralPlan} {reg neutral}
    (plain : p.splitMask = none) (prior : c.rows.records fixed)
    (ok : c.refine ctx .machine p reg neutral = .ok out) : out.rows.records fixed := by
  exact Calendar.literal_records plain prior (refine_effect ok)

/-- Per-port releases bound all earlier captures. The list is newest first. -/
def Spaced (span : Nat) (a b : RigidIssue α) : Prop :=
  ∀ p : Fin 4, a.ports.getLsbD p.val → b.ports.getLsbD p.val →
    ∀ j ≤ span, b.context.calibratedIssueCycle.eval j + parUpdCycles ≤
      a.context.calibratedIssueCycle.eval j

structure Reserved (span : Nat) (fixed : List (RigidIssue α)) (fits : α → Nat → Bool) where
  plan : Plan span fixed fits
  records : plan.rows.records fixed
  clock : Vector CycleExpr 4
  bound : ∀ i ∈ fixed, ∀ p : Fin 4, i.ports.getLsbD p.val → ∀ j ≤ span,
    i.context.calibratedIssueCycle.eval j + parUpdCycles ≤ clock[p].eval j
  separated : fixed.Pairwise (Spaced span)
  callStop : Option (CycleExpr × CycleExpr)

private def Reserved.push {fixed : List (RigidIssue α)} (c : Reserved span fixed fits) (i : RigidIssue α) :
    Except ScheduleError (Reserved span (i :: fixed) fits) := do
  let ctx := i.context
  if let some (start,stop) := c.callStop then
    unless before span stop i.start do
      throw (annotate ctx s!"exclusive CALL interval [{start.b},{stop.b})" 0 i.width)
  let now := ctx.calibratedIssueCycle
  let ready (p : Fin 4) := !i.ports.getLsbD p.val || before span c.clock[p] now
  if h : (List.finRange 4).all ready then
    let plan ← match h : c.plan.rigid i with
      | .ok plan => pure (⟨plan,Plan.rigid_records c.records h⟩ :
          {p : Plan span (i :: fixed) fits // p.rows.records (i :: fixed)})
      | .error e => throw (if i.call then
          annotate ctx s!"exclusive CALL interval [{i.start.b},{i.start.b+i.width})" 0 i.width else e)
    let clock := Vector.ofFn fun p : Fin 4 =>
      if i.ports.getLsbD p.val then later now parUpdCycles else c.clock[p]
    have past (b) (hb : b ∈ fixed) (p : Fin 4) (hi : i.ports.getLsbD p.val)
        (hp : b.ports.getLsbD p.val) (j) (hj : j ≤ span) :
        b.context.calibratedIssueCycle.eval j + parUpdCycles ≤ now.eval j := by
      have ok := List.all_eq_true.mp h p (by simp)
      simp at hi
      have e : before span c.clock[p] now := by simpa [ready,hi] using ok
      exact Nat.le_trans (c.bound b hb p hp j hj) (before_sound e hj)
    return ⟨plan.val,plan.property,clock,by
      intro b hb p hp j hj
      rcases List.mem_cons.mp hb with rfl|old
      · simp [clock, hp, now, ctx,later,Scheduling.CycleExpr.eval,Nat.add_assoc]
      by_cases hi : i.ports.getLsbD p.val
      · have eq := past b old p hi hp j hj
        simp at hi
        simp [clock,hi,later,Scheduling.CycleExpr.eval] at eq ⊢
        omega
      · simp at hi
        simpa [clock,hi] using c.bound b old p hp j hj,
      List.pairwise_cons.mpr ⟨past,c.separated⟩,
      if i.call then some (i.start,later i.start i.width) else c.callStop⟩
  let p := ((List.finRange 4).find? fun p => !ready p).getD 0
  let release := c.clock[p]
  let space := min (now.b-(release.b-parUpdCycles)) (now.eval span-(release.eval span-parUpdCycles))
  throw (annotate {ctx with endpoint := s!"port={p.val}"} "PAR_UPD spacing (14-cycle dead zone)" space parUpdCycles)

def reserveIssues (span : Nat) (issues : List (RigidIssue α))
    (fits : α → Nat → Bool := fun _ _ => true) :
    Except ScheduleError (Reserved span issues.reverse fits) :=
  go issues [] ⟨.empty,by intro k; simp [Plan.empty],.replicate 4 (.fixed 0),by simp,by simp,none⟩ |>.map
    (fun out => List.append_nil issues.reverse ▸ out)
where
  go : (todo done : List (RigidIssue α)) → Reserved span done fits →
      Except ScheduleError (Reserved span (todo.reverse ++ done) fits)
    | [], _, c => .ok c
    | i :: rest, done, c => do
      let next ← c.push i
      have eq : (i :: rest).reverse ++ done = rest.reverse ++ (i :: done) := by simp
      return eq.symm ▸ (← go rest (i :: done) next)

private theorem bind_ok {x : Except ScheduleError α} {f : α → Except ScheduleError β}
    (ok : (x >>= f) = Except.ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

/-- An unconstrained first upload can end against its deadline. The
optimization may only move the lower bound to the right. -/
private def uploadStart (c : Calendar α) (span : Nat) (release due : CycleExpr) (required : Nat) :
    {x : CycleExpr // ∀ j ≤ span, release.eval j ≤ x.eval j} :=
  let base := (⟨release,fun _ _ => Nat.le_refl _⟩ :
    {x : CycleExpr // ∀ j ≤ span, release.eval j ≤ x.eval j})
  if release == .fixed 0 && required > 0 then
    match (c.timeline span).latest release due required with
    | some slot => if later slot.val required == due then
        ⟨slot.val,fun j h => (slot.property j h).1⟩ else base
    | none => base
  else base

/-- A selector consumes a slot but does not touch the tone. The first
    physical write is CHI for a wide row, CLO for a low-only field. -/
def firstToneAccess {ops : List (Prepared ToneRow)} (step : Positioned ops) :=
  let a := pofAddr + BitVec.ofNat 8 step.data.row.val
  later step.start (step.width - if stagesToneHigh a then 2 else 1)

def upload {fixed : List (RigidIssue α)} {ops : List (Prepared ToneRow)}
    (ctx : Deadline) (render : List ToneRow → α) (select : α) (port : Fin 4)
    (acc : CycleExpr × Plan span fixed fits × Booking) (step : Positioned ops) :
    Except ScheduleError (CycleExpr × Plan span fixed fits × Booking) := do
  let slots ← (match step.separateSetup with
    | some setup => acc.2.1.prepare ctx setup 1 select
    | none => pure acc.2.1)
  let slots ← slots.prepare ctx step.start step.width (render [placedRow step])
  let b := acc.2.2.need span (.tonePort port) (firstToneAccess step)
  return (later step.start step.width,slots,b)

theorem upload_effect {fixed : List (RigidIssue α)} {ops : List (Prepared ToneRow)}
    {ctx render select port} {acc out : CycleExpr × Plan span fixed fits × Booking}
    {step : Positioned ops} (ok : upload ctx render select port acc step = .ok out) :
    ∃ mid : Plan span fixed fits,
      (match step.separateSetup with
        | some at_ => acc.2.1.prepare ctx at_ 1 select = .ok mid
        | none => mid = acc.2.1) ∧
      mid.prepare ctx step.start step.width (render [placedRow step]) = .ok out.2.1 ∧
      out.1 = later step.start step.width ∧
      out.2.2 = {acc.2.2 with firstTone := recordFirst acc.2.2.firstTone port span (firstToneAccess step)} := by
  unfold upload at ok
  obtain ⟨mid,hm,ok⟩ := bind_ok ok
  obtain ⟨last,hl,done⟩ := bind_ok ok
  cases done
  refine ⟨mid,?_,hl,rfl,rfl⟩
  cases h : step.separateSetup <;> rw [h] at hm
  · cases hm; rfl
  · exact hm

def scheduleTone {fixed : List (RigidIssue α)} (render : List ToneRow → α) (selectLane : Fin 128 → α) (span : Nat) (ctx : Deadline) (book : Booking)
    (caps : RwgCaps) (idx : Fin 128) (tone : ToneSpec)
    (calendar : Plan span fixed fits) (varying : List CsrAddr := []) : Except ScheduleError (Booking × Plan span fixed fits) := do
  let invalidate (rows : StagingBank) := if varying.isEmpty then rows else rows.forget idx varying
  let known := (invalidate book.staging).known idx
  unless idx.val % 32 < caps.tonesPerPort && tone.fitsCaps caps do
    throw (annotate ctx "unsupported tone or generator" 0 1)
  let port : Fin 4 := ⟨idx.val/32, by omega⟩
  let release := frontier span book.callFence (frontier span book.toneReady[port]
    (book.laneRelease[idx.val]?.getD (.fixed 0)))
  let hi := later ctx.calibratedIssueCycle 1
  let rows := tone.dirtyRows idx caps known
  let required := match rows with
    | [] => 0
    | first :: rest => {first with select := true}.words.length + (rest.map (·.words.length)).sum
  let shortWindow (_ : Unit) := annotate ctx "preload bandwidth" ((Calendar.timeline calendar.rows span).capacity release hi) required
  let ops := rows.map prepareRow
  -- Keep an unfenced upload contiguous with its strobe if
  -- possible. A port or CALL release anchors subsequent preparation
  -- on the left, preserving the full gap for a symbolic residual.
  -- Fragmented windows keep the same ordered selector allocator.
  let timeline := Calendar.timeline calendar.rows span
  let lower := uploadStart calendar.rows span release ctx.calibratedIssueCycle required
  let some placed := timeline.ordered (·.preservesSelector) lower.val hi ops
    | throw (shortWindow ())
  let (t,slots,b) ← placed.foldlM (upload ctx render (selectLane idx) port) (release,calendar,book)
  return ({b with
    staging := invalidate (b.staging.record idx caps tone)
    laneRelease := b.laneRelease.insert idx.val t},slots)

private structure LeaseChoice (span : Nat) (fence due : CycleExpr) (leases : MaskLeases) (w z : Nat) where
  reg : Reg
  pool : reg ∈ CallABI.maskPairs
  slots : MaskSlots span fence (leases[reg.toNat]?.getD (.fixed 0)) due w z

private def leaseMask (calendar : Calendar α) (span : Nat) (fence due hi : CycleExpr)
    (edge : earlier due 1 = some hi) (leases : MaskLeases)
    (w z : Nat) : Option (LeaseChoice span fence due leases w z) := Id.run do
  for h : reg in CallABI.maskPairs do
    if let some slots := maskSlots calendar span fence (leases[reg.toNat]?.getD (.fixed 0)) due hi edge w z then
      return some ⟨reg,h,slots⟩
  return none

def pdmIssue (p : PeripheralPlan) : Bool :=
  match p.issue with | .clo a .. => a == pdmAddr | _ => false

def schedulePeripheral {fixed : List (RigidIssue α)} (span : Nat) (ctx : Deadline) (k : BoardKind)
    (b : Booking) (plan : PeripheralPlan) (dst : Encoding α)
    (calendar : Plan span fixed fits) (leases : MaskLeases) :
    Except ScheduleError (Booking × Plan span fixed fits × MaskLeases) := do
  let due := ctx.calibratedIssueCycle
  if !plan.servoWrites.isEmpty then
    let fail (msg : String) := annotate ctx msg 0 plan.prepare.length
    let _ ← (checkServoOrder plan.servoWrites).mapError fail
    let lanes ← (applyServoWrites b.servo plan.servoWrites).mapError fail
    let mut cursor := due
    let mut offset := plan.prepare.length
    let mut c := calendar
    let mut booked := b
    let lo := frontier span b.callFence b.servoFence
    let tailWords := plan.prepare.drop plan.servoAtoms.flatten.length
    let some tailStart := earlier due tailWords.length | throw (fail "servo selector before entry")
    unless before span lo tailStart do throw (fail "servo anchor setup")
    c ← c.prepare ctx tailStart tailWords.length
      (dst.setup 6 (offset-tailWords.length) tailWords.length tailWords)
    cursor := tailStart
    offset := offset-tailWords.length
    for atom in plan.servoAtoms.reverse do
      let some at_ := (Calendar.timeline c.rows span).latest lo cursor atom.length |
        throw (annotate ctx "servo coefficient bandwidth" ((Calendar.timeline c.rows span).capacity lo cursor) atom.length)
      offset := offset-atom.length
      c ← c.prepare ctx at_ atom.length (dst.setup 6 offset atom.length atom)
      let some fragment := (PeripheralPart.setup offset atom.length).plan plan |
        throw (fail "invalid servo configuration slice")
      booked ← resources span ctx k booked at_ fragment
      cursor := at_
    booked ← resources span ctx k booked tailStart {plan with prepare := tailWords}
    return ({booked with servo := lanes, servoFence := later due 1},
      ← c.refine ctx dst plan 6 false,leases)
  let isPdm := pdmIssue plan
  let p := if isPdm then knownLiteral plan b.pdmKnown else plan
  let some nominal := earlier due p.prepare.length | throw (annotate ctx "preload before board entry" due.b p.prepare.length)
  let b ← resources span ctx k b nominal p
  let out := {b with pdmKnown := b.pdmKnown || isPdm}
  if let some (m,v,_) := p.splitMask then
    let some hi := (earlier due 1).attach | throw (annotate ctx "mask writeback" 0 1)
    let some ⟨reg,_,slots⟩ := leaseMask calendar.rows span b.callFence due hi.val hi.property leases (immWidth m) v.width |
      throw (annotate ctx "mask preload bandwidth" ((Calendar.timeline calendar.rows span).capacity b.callFence hi) (immWidth m + v.width))
    let c ← calendar.prepare ctx slots.first (immWidth m) (dst.setup reg 0 (immWidth m) (loadImm reg m))
    let c ← c.prepare ctx slots.last v.width (dst.setup reg (immWidth m) v.width (v.tailWords reg))
    return (out,← c.refine ctx dst plan reg true,leases.insert reg.toNat (later due 1))
  let mut c := calendar
  unless p.prepare.isEmpty do
    c ← c.prepare ctx nominal p.prepare.length (dst.setup 6 0 p.prepare.length p.prepare)
  return (out,← c.refine ctx dst plan 6 (selectorNeutral p.issue),leases)

theorem schedulePeripheral_records {fixed : List (RigidIssue Work)} {c : Plan span fixed fits}
    {ctx : Deadline} {book : Booking} {p : PeripheralPlan} {leases out}
    (plain : p.prepare = []) (servo : p.servoWrites = []) (issue : ∃ a v, p.issue = .amk ttlAddr a v .next)
    (prior : c.rows.records fixed)
    (ok : schedulePeripheral span ctx .master book p .machine c leases = .ok out) :
    out.2.1.rows.records fixed := by
  obtain ⟨a,v,eq⟩ := issue
  have literal : p.splitMask = none := by cases h : p.scratch <;> simp [PeripheralPlan.splitMask,plain,h]
  unfold schedulePeripheral at ok
  simp only [pdmIssue,servo,eq,plain,literal,List.isEmpty_nil,Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  obtain ⟨_,h,done⟩ := bind_ok rest
  cases done
  exact Plan.literal_records literal prior h

/-- Check the assembled calendar against independent source obligations.
A target can replace payloads after reservation. Walk the final map once,
comparing affine expressions over the full span without materializing
a second problem, duplicating its edges or checking each scan point. -/
def verifyCalendar (issues : List (RigidIssue α)) (cal : Calendar α) (span := 0)
    (encoded : CalendarEntry α → Bool := fun _ => true) : Bool := Id.run do
  let mut required : Std.TreeMap Nat (RigidIssue α) := {}
  for issue in issues do
    if required.contains issue.start.b then return false
    required := required.insert issue.start.b issue
  let mut releases : Vector CycleExpr 4 := .replicate 4 (.fixed 0)
  let mut previous := Scheduling.CycleExpr.fixed 0
  for (key,row) in cal do
    if key != row.start.b || row.length == 0 || !encoded row then return false
    unless before span previous row.start do return false
    previous := row.stop
    let due := row.context.calibratedIssueCycle
    if let some issue := required.get? key then
      unless issue.width == row.length && coincides span issue.start row.start &&
          coincides span issue.context.calibratedIssueCycle due do return false
      for port in List.finRange 4 do
        if issue.ports.getLsbD port then
          unless before span releases[port] due do return false
          releases := releases.set port (later due parUpdCycles)
      required := required.erase key
    else
      unless before span row.stop (later due 1) do return false
  return required.isEmpty

def portMask : (k : BoardKind) → BoardOp k → BitVec 4
  | .rwg _, .rwgCommit ports rst .. => ports ||| rst
  | _, _ => 0

def endpointName (channel : Nat) : (k : BoardKind) → BoardOp k → String
  | .rwg _, .rwgStage idx _ => s!"port={idx.val/32} sbg={idx.val}"
  | .rwg _, .rwgCommit ports rst .. => s!"port={((List.range 4).filter (fun n => (ports ||| rst).getLsbD n))}"
  | .rwg _, .pdmWrite _ => s!"port={channel}"
  | .rwg _, .ttlWrite m _ => s!"pinMask={m.toNat}"
  | .master, .ttlWrite m _ => s!"pinMask={m.toNat}"
  | .rsp, .extDio m _ => s!"pinMask={m.toNat}"
  | .rsp, .servo ch a _ => s!"servo={ch.val} csr={a.addr.toNat}"
  | .rsp, .dacInp ch _ => s!"dac={ch.val}"
  | _, _ => s!"channel={channel}"

private def siteEndpoint (s : Site k) := match s.op with
  | .peripheral op => endpointName s.channel k op
  | .callIso id .. => s!"call={id}"

inductive Delivery where
  | machine
  | projected (k : BoardKind)

abbrev Delivery.Payload : Delivery → Type
  | .machine => Work
  | .projected k => RTStmt k

/-- Typed preparations following fixed issue reservation. Only the
machine ABI loads literal arguments. Only projected statements need
register allocation and readback readiness. Both share the same calendar,
staging frontier, selector leases and peripheral release rules. -/
inductive Preparation : Delivery → Type
  | tone {d : Delivery} (caps : RwgCaps) (lane : Fin 128) (target : ToneSpec)
      (varying : List CsrAddr) (render : List ToneRow → d.Payload) (selectLane : Fin 128 → d.Payload) : Preparation d
  | peripheral {d : Delivery} (kind : BoardKind) (plan : PeripheralPlan) (dst : Encoding d.Payload) : Preparation d
  | fence (width : Nat) : Preparation .machine
  | call (sig : RTCallContract) (args : List Word) : Preparation .machine
  | register {k : BoardKind} (slots : Nat) (stmt : RTStmt k) (sample : Bool) : Preparation (.projected k)

structure Packing (span : Nat) (fixed : List (RigidIssue α)) (fits : α → Nat → Bool) where
  calendar : Plan span fixed fits
  book : Booking
  leases : MaskLeases := {}
  registers : AllocState := {}

private def packOne {d : Delivery} (ctx : Deadline) (op : Preparation d)
    {fixed : List (RigidIssue d.Payload)} {fits : d.Payload → Nat → Bool} (s : Packing span fixed fits) :
    Except ScheduleError (Packing span fixed fits) :=
  match d, op, fixed, fits, s with
  | _, .tone caps idx spec varying render selectLane, _, _, s => do
    let label := {ctx with endpoint := s!"port={idx.val/32} sbg={idx.val}"}
    let (book,calendar) ← scheduleTone render selectLane span label s.book caps idx spec s.calendar varying
    return {s with calendar,book}
  | _, .peripheral k plan dst, _, _, s => do
    let b := s.book
    let (book,calendar,leases) ← schedulePeripheral span ctx k b plan dst s.calendar s.leases
    return {s with book,calendar,leases}
  | _, .fence width, _, _, s =>
    return {s with book := s.book.afterCall s.book.servo (later ctx.calibratedIssueCycle width)}
  | _, .call sig args, _, _, s => do
    let b := s.book
    let due := ctx.calibratedIssueCycle
    let mut calendar := s.calendar
    let some iso := sig.iso | throw (annotate ctx "variable call duration" 0 1)
    unless args.length == sig.inputs.val do throw (annotate ctx "call arity" args.length sig.inputs.val)
    let some bound := bookCall b span due iso.boundary | throw (annotate ctx "callee port boundary" 0 parUpdCycles)
    let mut cursor := b.callFence
    for (arg,n) in args.zipIdx do
      let some t := (Calendar.timeline calendar.rows span).earliest cursor due CallABI.literalWidth | throw (annotate ctx "argument preload bandwidth" ((Calendar.timeline calendar.rows span).capacity b.callFence due) (CallABI.literalCycles args.length))
      calendar ← calendar.prepare ctx t CallABI.literalWidth (.words (loadWord (argReg ⟨n%8,by omega⟩) arg))
      cursor := later t CallABI.literalWidth
    let servo ← (applyServoWrites bound.servo iso.boundary.servoWrites).mapError
      (fun msg => annotate ctx msg 0 1)
    return {s with calendar,book := bound.afterCall servo (later due (iso.roundtrip sig.leaf))}
  | _, @Preparation.register k slots stmt sample, _, _, s => do
    let b := s.book
    let due := ctx.calibratedIssueCycle
    let regs := s.registers
    let allocate (cycle : Nat) : Except ScheduleError AllocState := do
      let fn : RTFunc k := ⟨slots,0,#[]⟩
      let some out := allocStmt fn (regs.wait (cycle-regs.cycles)) stmt
        | throw (annotate ctx "unallocatable realtime region" 0 1)
      return out
    if sample then return {s with registers := ← allocate due.b}
    let mut release := regs.cycles
    if let .writeRwgToneData spec := stmt then
      release := max release (b.toneReady.getD (spec.sbg.val/32) (.fixed 0)).b
      release := max release ((b.laneRelease[spec.sbg.val]?).getD (.fixed 0)).b
    let width := (← allocate release).cycles-release
    let lo : CycleExpr := .fixed release
    let timeline := Calendar.timeline s.calendar.rows span
    let some start := timeline.earliest lo due width |
      throw (annotate ctx "insufficient preload window for operand" (timeline.capacity lo due) width)
    let calendar ← s.calendar.prepare ctx start width stmt
    let registers ← allocate start.b
    let book := match stmt with
      | .writeRwgToneData spec =>
        {b with staging := b.staging.forget spec.sbg (spec.rows.map Prod.fst),
                laneRelease := b.laneRelease.insert spec.sbg.val (.fixed registers.cycles)}
      | _ => b
    return {s with calendar,registers,book}

/-- The checked Plan retains the original rigid deadlines throughout
placement. Adapters choose encodings and costs before this fold. -/
def pack {d : Delivery} (span : Nat) (fixed : List (RigidIssue d.Payload)) (jobs : List (Deadline × Preparation d))
    (book : Booking) (registers : AllocState := {}) (fits : d.Payload → Nat → Bool := fun _ _ => true) :
    Except ScheduleError (Packing span fixed.reverse fits) := do
  let calendar := (← reserveIssues span fixed fits).plan
  jobs.foldlM (fun s (ctx,op) => packOne ctx op s) {calendar,book,registers}

def ImmediateJob (job : Deadline × Preparation .machine) : Prop :=
  ∃ p : PeripheralPlan, job.2 = .peripheral .master p .machine ∧
    p.prepare = [] ∧ p.servoWrites = [] ∧ ∃ a v, p.issue = .amk ttlAddr a v .next

private theorem fold_records {fixed : List (RigidIssue Work)} {jobs : List (Deadline × Preparation .machine)}
    {init out : Packing span fixed fits} (plain : ∀ j ∈ jobs, ImmediateJob j)
    (prior : init.calendar.rows.records fixed)
    (ok : jobs.foldlM (fun s (ctx,op) => packOne ctx op s) init = .ok out) :
    out.calendar.rows.records fixed := by
  induction jobs generalizing init with
  | nil => cases ok; exact prior
  | cons job jobs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,step,rest⟩ := bind_ok ok
    apply ih (fun j h => plain j (List.mem_cons_of_mem _ h)) _ rest
    obtain ⟨ctx,op⟩ := job
    obtain ⟨plan,eq,hp,hs,hi⟩ := plain (ctx,op) (by simp)
    change op = _ at eq
    subst op
    simp only [packOne] at step
    obtain ⟨⟨book,cal,leases⟩,packed,done⟩ := bind_ok step
    cases done
    exact schedulePeripheral_records hp hs hi prior packed

theorem pack_records {fixed : List (RigidIssue Work)} {jobs : List (Deadline × Preparation .machine)}
    {out : Packing span fixed.reverse fits}
    (plain : ∀ j ∈ jobs, ImmediateJob j)
    (ok : pack (d := .machine) span fixed jobs book registers fits = .ok out) :
    out.calendar.rows.records fixed.reverse := by
  unfold pack at ok
  obtain ⟨reserved,_,ok⟩ := bind_ok ok
  exact fold_records plain reserved.records ok

/-- A pre-costed register transfer reserves the caller moves, the body
and the return as one exclusive interval. The ordinal indexes the emitter's
relocatable group, independently of the RT library. -/
structure Transfer where
  start : Nat
  width : Nat

private def siteContext (board : Nat) (s : Site k) (due : CycleExpr) : Deadline := {
  stageLabel := "island", board,
  endpoint := siteEndpoint s, sourceTick := s.desired, calibratedIssueCycle := due }

private def fixedIssues (lookup : CallLookup) (board : Nat) (sites : List (CycleExpr × Site k))
    (initial : List (RigidIssue Work)) : Except ScheduleError (List (RigidIssue Work)) := do
  let mut fixed : List (RigidIssue Work) := initial
  for (due,s) in sites do
    if (stagePayload k s.op).isSome then continue
    let ctx := siteContext board s due
    let some slot := fixedSlot lookup s due | throw (annotate ctx "unsupported issue" 0 1)
    let mask := match s.op with
      | .peripheral op => portMask k op
      | _ => 0
    let neutral := match slot.work with
      | .words [i] => selectorNeutral i
      | _ => false
    fixed := ⟨ctx,due,slot.stop.b-due.b,slot.work,mask,(slot.work matches .call ..),neutral⟩ :: fixed
  return fixed

private def prepareJobs (lookup : CallLookup) (board : Nat) (sites : List (CycleExpr × Site k))
    (varying : CycleExpr → Fin 128 → List CsrAddr) (initial : List (Deadline × Preparation .machine)) :
    Except ScheduleError (List (Deadline × Preparation .machine)) := do
  let mut jobs : List (Deadline × Preparation .machine) := initial
  for (due,s) in sites do
    let ctx := siteContext board s due
    match s.op with
    | .callIso id args _ =>
      let some (_,sig) := lookup id | throw (annotate ctx "unknown call target" 0 1)
      jobs := (ctx,Preparation.call sig args) :: jobs
    | .peripheral op =>
      match k, op with
      | .rwg caps, .rwgStage idx spec =>
        let selectLane := fun lane : Fin 128 => Work.words [.sfs fteAddr (.direct (BitVec.ofNat 8 lane.val))]
        jobs := (ctx,.tone caps idx spec (varying due idx) Work.tone selectLane) :: jobs
      | kind, op =>
        let some p := lowerBoardOp kind op 19 | throw (annotate ctx "unsupported peripheral" 0 1)
        jobs := (ctx,.peripheral kind p .machine) :: jobs
  return jobs

/-- Pack ordered calibrated sites. A cut carries Servo state, but a new
island starts with no reusable staging words or in-flight leases. -/
def packBoard (lookup : CallLookup) (span board : Nat)
    (sites : List (CycleExpr × Site k)) (servo : Vector RspLane 2 := .replicate 2 {})
    (varying : CycleExpr → Fin 128 → List CsrAddr := fun _ _ => [])
    (transfers : Array Transfer := #[]) :
    Except ScheduleError (Calendar Work × IslandBoundary) := do
  let mut fixed ← fixedIssues lookup board sites []
  let mut jobs ← prepareJobs lookup board sites varying []
  for (t,index) in transfers.toList.zipIdx do
    let due : CycleExpr := .fixed t.start
    let ctx : Deadline := ⟨"control",board,"register CALL",due,due⟩
    fixed := ⟨ctx,due,t.width,.transfer index t.width,0,true,false⟩ :: fixed
    jobs := (ctx,.fence t.width) :: jobs
  fixed := if transfers.isEmpty then fixed.reverse else
    byDeadline (fun row => row.start.b) fixed.reverse
  jobs := if transfers.isEmpty then jobs.reverse else
    byDeadline (fun row => row.1.calibratedIssueCycle.b) jobs.reverse
  let result ← pack (d := .machine) span fixed jobs {servo} (fits := fun work n => match work with
    | .tone rows => (rows.flatMap ToneRow.words).length == n
    | .words xs => xs.length == n
    | .call _ cost .. | .transfer _ cost => cost == n)
  return (result.calendar.rows,result.book.toIslandBoundary)

/-- A concrete calendar for this board, with no symbolic transfers or CALL
reservations supplied by another domain. The successful placement is evidence
for the execution proof, independent of the particular lookup table. -/
def Point.Packed (board : Nat) (sites : List (CycleExpr × Site k)) (cal : Calendar Work) :=
  ∃ lookup boundary, packBoard lookup 0 board sites = .ok (cal,boundary)

inductive MasterSites : List (CycleExpr × Site .master) → List (CycleExpr × Instr) → Prop
  | nil : MasterSites [] []
  | cons {due desired lane m v sites xs a src}
      (plain : (MasterOp.lower (.ttlWrite m v) 19).prepare = [])
      (issue : (MasterOp.lower (.ttlWrite m v) 19).issue = .amk ttlAddr a src .next)
      (servo : (MasterOp.lower (.ttlWrite m v) 19).servoWrites = [])
      (rest : MasterSites sites xs) :
      MasterSites ((due,⟨desired,lane,.peripheral (.ttlWrite m v)⟩)::sites)
        ((due,.amk ttlAddr a src .next)::xs)

private theorem fixedIssues_records {sites xs} (ttl : MasterSites sites xs)
    {initial final : List (RigidIssue Work)}
    (ok : fixedIssues lookup board sites initial = .ok final) :
    let project := fun i : RigidIssue Work => (i.start,i.context.calibratedIssueCycle,i.width,i.payload)
    final.map project = (xs.reverse.map fun (due,instr) => (due,due,1,Work.words [instr])) ++
      initial.map project := by
  induction ttl generalizing initial with
  | nil => cases ok; rfl
  | @cons due desired lane m v sites xs a src plain issue servo rest ih =>
    let w := (MasterOp.lower (.ttlWrite m v) 19).issue
    let site : Site .master := ⟨desired,lane,.peripheral (.ttlWrite m v)⟩
    let row : RigidIssue Work := ⟨siteContext board site due,due,
      (Slot.mk due (.words [w])).stop.b-due.b,.words [w],0,false,selectorNeutral w⟩
    simp only [fixedIssues,List.forIn_cons] at ok
    with_unfolding_all change fixedIssues lookup board sites (row::initial) = .ok final at ok
    have h := ih ok
    simpa [row,w,issue,Slot.stop,later,siteContext] using h

private theorem prepareJobs_records {sites xs} (ttl : MasterSites sites xs)
    {initial final : List (Deadline × Preparation .machine)}
    (prev : ∀ j ∈ initial, ImmediateJob j)
    (ok : prepareJobs lookup board sites varying initial = .ok final) :
    ∀ j ∈ final, ImmediateJob j := by
  induction ttl generalizing initial with
  | nil => cases ok; exact prev
  | @cons due desired lane m v sites xs a src plain issue servo rest ih =>
    let site : Site .master := ⟨desired,lane,.peripheral (.ttlWrite m v)⟩
    let job : Deadline × Preparation .machine :=
      (siteContext board site due,.peripheral .master ((MasterOp.ttlWrite m v).lower 19) .machine)
    simp only [prepareJobs,List.forIn_cons] at ok
    with_unfolding_all change prepareJobs lookup board sites varying (job::initial) = .ok final at ok
    apply ih _ ok
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact ⟨_,rfl,plain,servo,a,src,issue⟩
    exact prev j h

/-- A straight-line stream of immediate Master writes survives the actual
board packer, including every refinement of the initial reservations. -/
theorem packBoard_records {sites xs} (ttl : MasterSites sites xs)
    (ok : packBoard lookup span board sites servo varying #[] = .ok (rows,boundary)) :
    ∃ fixed : List (RigidIssue Work), rows.records fixed ∧
      fixed.map (fun i => (i.start,i.context.calibratedIssueCycle,i.width,i.payload)) =
        xs.reverse.map fun (due,instr) => (due,due,1,Work.words [instr]) := by
  unfold packBoard at ok
  obtain ⟨fixed,hf,ok⟩ := bind_ok ok
  obtain ⟨jobs,hj,ok⟩ := bind_ok ok
  have all := prepareJobs_records ttl (by simp) hj
  have locked := fixedIssues_records ttl hf
  simp only [List.zipIdx_nil,List.forIn_nil,Array.isEmpty_empty,
    ↓reduceIte,pure_bind] at ok
  obtain ⟨p,hp,done⟩ := bind_ok ok
  cases done
  refine ⟨_,pack_records (by simpa using all) hp,?_⟩
  simpa using locked

private theorem orderedMap {xs ys : List α} (key : α → Nat)
    (x : xs.Pairwise fun a b => key a < key b)
    (y : ys.Pairwise fun a b => key a < key b)
    (h : ∀ k : Nat, xs.find? (fun a => key a == k) = ys.reverse.find? (fun a => key a == k)) :
    xs = ys := by
  have nodup {us : List α} (p : us.Pairwise fun a b => key a < key b) : us.Nodup :=
    p.imp fun {a b} lt eq => by subst b;exact (Nat.lt_irrefl _ lt)
  have self {us : List α} (p : (us.map key).Nodup) (a) (ha : a ∈ us) :
      us.find? (fun b => key b == key a) = some a := by
    induction us with
    | nil => contradiction
    | cons u us ih =>
      rw [List.map_cons,List.nodup_cons] at p
      rw [List.find?_cons]
      rcases List.mem_cons.mp ha with rfl|mem
      · simp
      have ne : key u ≠ key a := fun eq => p.1 (List.mem_map.mpr ⟨a,mem,eq.symm⟩)
      rw [beq_eq_false_iff_ne.mpr ne]
      exact ih p.2 mem
  have keys {us : List α} (p : us.Pairwise fun a b => key a < key b) : (us.map key).Nodup :=
    List.pairwise_map.mpr (p.imp fun h => Nat.ne_of_lt h)
  refine List.Perm.eq_of_pairwise ?_ x y ?_
  · intro a b _ _ ab ba
    exact False.elim (Nat.lt_asymm ab ba)
  apply (List.perm_ext_iff_of_nodup (nodup x) (nodup y)).mpr
  intro a
  have eq := h (key a)
  constructor
  · intro ha
    rw [self (keys x) a ha] at eq
    exact List.mem_reverse.mp (List.mem_of_find?_eq_some eq.symm)
  · intro ha
    have ky : (ys.reverse.map key).Nodup := by
      rw [List.map_reverse]
      exact List.pairwise_reverse.mpr ((keys y).imp fun h => Ne.symm h)
    rw [self ky a (List.mem_reverse.mpr ha)] at eq
    exact List.mem_of_find?_eq_some eq

private theorem find_key (c : Std.TreeMap Nat α) (k : Nat) :
    c.toList.find? (fun p => p.1 == k) = c[k]?.map (fun v => (k,v)) := by
  have eq : (fun p : Nat × α => p.1 == k) = (fun p => compare p.1 k == .eq) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp
  rw [eq]
  cases h : c[k]? with
  | none =>
    simp
    rintro a v ha rfl
    rw [h] at ha; contradiction
  | some v =>
    have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h
    exact Std.TreeMap.find?_toList_eq_some_iff_getKey?_eq_some_and_getElem?_eq_some.mpr
      (Std.TreeMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some.mp mem)

theorem Calendar.records.ordered {fixed : List (RigidIssue Work)} {xs : List (CycleExpr × Instr)}
    {c : Calendar Work} (r : c.records fixed)
    (sorted : xs.Pairwise fun a b => a.1.b < b.1.b)
    (h : fixed.map (fun i => (i.start,i.context.calibratedIssueCycle,i.width,i.payload)) =
       xs.reverse.map fun (due,instr) => (due,due,1,Work.words [instr])) :
    c.toList.map (fun (k,row) => (k,row.start,row.context.calibratedIssueCycle,row.length,row.payload)) =
      xs.map fun (due,instr) => (due.b,due,due,1,Work.words [instr]) := by
  refine orderedMap Prod.fst ?_ ?_ ?_
  · exact List.pairwise_map.mpr (Std.TreeMap.ordered_keys_toList.imp fun h => Nat.compare_eq_lt.mp h)
  · exact List.pairwise_map.mpr sorted
  intro k
  have fixedFacts := congrArg (List.find? (fun a => a.1.b == k)) h
  simp only [List.find?_map,Function.comp_def] at fixedFacts
  rw [List.find?_map,←List.map_reverse,List.find?_map]
  simp only [Function.comp_def]
  rw [find_key]
  have keyFacts := congrArg (Option.map fun p => (p.1,p.2.2.1.calibratedIssueCycle,p.2.1,p.2.2.2)) (r k)
  simp only [Option.map_map,Function.comp_def] at keyFacts
  have pair := congrArg (Option.map (Prod.mk k)) (keyFacts.trans fixedFacts)
  simp only [Option.map_map,Function.comp_def] at pair ⊢
  rw [pair]
  cases eq : xs.reverse.find? (fun x => x.1.b == k) with
  | none => rfl
  | some x =>
    have found := List.find?_some eq
    have same : x.1.b = k := eq_of_beq found
    simp [same]


theorem packBoard_ordered {sites xs} (ttl : MasterSites sites xs)
    (sorted : xs.Pairwise fun a b => a.1.b < b.1.b)
    (ok : packBoard lookup span board sites servo varying #[] = .ok (rows,boundary)) :
    rows.toList.map (fun (k,row) => (k,row.start,row.context.calibratedIssueCycle,row.length,row.payload)) =
      xs.map fun (due,instr) => (due.b,due,due,1,Work.words [instr]) := by
  obtain ⟨_,records,h⟩ := packBoard_records ttl ok
  exact records.ordered sorted h

structure Scheduled (k : BoardKind) (stk : Nat) (mode : WaitMode) (span : Nat) where
  library : RTLibrary k stk
  segments : List (Segment mode span)
  boundary : IslandBoundary

def orderedDetailed (m : RigidIsland r d) (i : BoardId r) :
    Except ScheduleError (List (CycleExpr × Site r.boards[i].kind)) := do
  -- Coherent replay has no Flex.Ext or asynchronous SPI observation.
  if let .flex _ := r.boards[i].kind then
    throw (annotate ⟨"island",i.val,"board",.fixed 0,.fixed 0⟩ "Flex requires resident emission" 0 1)
  let sites ← (m.sites i).mapM fun s => do
    let some due := localIssue m i s | do
      let available := s.desired.eval d.first + m.lead
      let needed := r.boards[i].issueDelay s.channel
      throw {stageLabel := "island", board := i.val, endpoint := siteEndpoint s, sourceTick := s.desired,
             calibratedIssueCycle := .fixed 0, signedIssue := some ((available : Int)-needed),
             blocker := "negative calibrated issue", availableCycles := available, requiredCycles := needed}
    return (due,s)
  return byDeadline (fun (p : CycleExpr × Site r.boards[i].kind) => p.1.b) sites

def ordered (m : RigidIsland r d) (i : BoardId r) := (orderedDetailed m i).toOption

/-- The last release is independent of the enclosing deadline. Control
may spend slack on a footer. A closed island pads the same prefix. -/
structure Prefix (mode : WaitMode) (span : Nat) where
  occupied : CycleExpr
  transfers : List (List (Piece mode span) × (CallSite ⊕ Nat))
  pending : List (Piece mode span)

def Prefix.finish (p : Prefix mode span) (trailer : List (Piece mode span)) :
    List (List (Piece mode span) × Option (CallSite ⊕ Nat)) :=
  p.transfers.reverse.map (fun (pieces,dst) => (pieces,some dst)) ++ [(p.pending ++ trailer,none)]

/-- Standalone islands supply a library based after their client blocks.
    Whole programs resolve symbolic calls later, against one board library. -/
def schedulePrefix (mode : WaitMode) (m : RigidIsland r d) (i : BoardId r)
    (library : Nat → Option (α × CallLookup)) (transfers : Array Transfer) :
    Except ScheduleError (α × Prefix mode d.span × IslandBoundary) := do
  let root : Deadline := ⟨"island",i.val,"board",.fixed 0,.fixed 0⟩
  let sites ← if !transfers.isEmpty && (m.sites i).isEmpty then pure [] else orderedDetailed m i
  let calls := sites.countP fun (_,site) => match site.op with | .callIso .. => true | _ => false
  let some (lib,lookup) := library (calls+2) | throw (annotate root "invalid subroutine library" 0 1)
  let (plan,boundary) ← packBoard lookup d.span i.val sites (transfers := transfers)
  let mut cursor := Scheduling.CycleExpr.fixed 0
  let mut pieces := []
  let mut segments : List (List (Piece mode d.span) × (CallSite ⊕ Nat)) := []
  for (_,row) in plan.toList do
    let s : Slot := ⟨row.start,row.payload⟩
    let some wait := gap mode d.span cursor s.start | throw (annotate row.context "unrepresentable affine gap" (s.start.b-cursor.b) 1)
    pieces := wait :: pieces
    match s.work with
    | .tone rows => pieces := .words (rows.flatMap ToneRow.words) :: pieces
    | .words xs => pieces := .words xs :: pieces
    | .transfer index _ =>
      segments := (pieces.reverse,.inr index) :: segments
      pieces := []
    | .call fn _ desired effect =>
      let some (target,_) := lookup fn | throw (annotate root "unknown call" 0 1)
      segments := (pieces.reverse,.inl ⟨fn,target,s.start,desired,effect⟩) :: segments
      pieces := []
    cursor := s.stop
  return ⟨lib,⟨cursor,segments,pieces.reverse⟩,boundary⟩

def scheduleAgainst (mode : WaitMode) (m : RigidIsland r d) (i : BoardId r)
    (library : Nat → Option (α × CallLookup)) :
    Except ScheduleError (α × List (Segment mode d.span) × IslandBoundary) := do
  let (lib,p,boundary) ← schedulePrefix mode m i library #[]
  let some wait := gap mode d.span p.occupied (anchor d m.duration)
    | throw (annotate ⟨"island",i.val,"board",.fixed 0,.fixed 0⟩ "island duration exceeded" 0 1)
  let segments ← (p.finish [wait]).mapM fun (pieces,dst) => do
    match dst with
    | none => return Segment.mk pieces none
    | some (.inl target) => return Segment.mk pieces (some target)
    | some (.inr _) => throw (annotate ⟨"island",i.val,"board",.fixed 0,.fixed 0⟩ "unbound transfer" 0 1)
  return ⟨lib,segments,boundary⟩

def scheduleWith (mode : WaitMode) (m : RigidIsland r d) (i : BoardId r)
    (library : Nat → Option (RTLibrary r.boards[i].kind stk)) :
    Except ScheduleError (Scheduled r.boards[i].kind stk mode d.span) := do
  let (lib,segments,boundary) ← scheduleAgainst mode m i fun first => do
    let lib ← library first
    return (lib,lib.callTarget?)
  return ⟨lib,segments,boundary⟩

def scheduleDetailed (mode : WaitMode) (m : RigidIsland r d) (i : BoardId r)
    (fs : Array (RTFunc r.boards[i].kind)) (stk callerF : Nat) :=
  scheduleWith mode m i (fun first => compileRTFunc fs first stk callerF)

def schedule (mode : WaitMode) (m : RigidIsland r d) (i : BoardId r)
    (fs : Array (RTFunc r.boards[i].kind)) (stk callerF : Nat) :=
  (scheduleDetailed mode m i fs stk callerF).toOption

def Scheduled.blocks (p : Scheduled k stk mode span) (j : Nat) : Array LinkBlock :=
  let client := p.segments.zipIdx.map fun (s,id) => s.block id j
  (client ++ [LinkBlock.mk [] .haltHold]).toArray ++ p.library.blocks

theorem Piece.uniform (p : Piece .loopFixed3Word span) (i j : Nat) :
    (p.emit i).length = (p.emit j).length := by
  cases p with
  | words | linear | timer => rfl
  | compact _ _ impossible => contradiction

theorem Scheduled.wordCounts (p : Scheduled k stk .loopFixed3Word span) (i j : Nat) :
    (p.blocks i).toList.map LinkBlock.wordCount = (p.blocks j).toList.map LinkBlock.wordCount := by
  have width (s : Segment .loopFixed3Word span) (id : Nat) :
      (s.block id i).wordCount = (s.block id j).wordCount := by
    have aux (xs : List (Piece .loopFixed3Word span)) :
        (xs.flatMap (·.emit i)).length = (xs.flatMap (·.emit j)).length := by
      induction xs with
      | nil => rfl
      | cons a xs ih => simp only [List.flatMap_cons,List.length_append,a.uniform i j,ih]
    exact congrArg (· + _) (aux s.pieces)
  simp only [blocks,Array.toList_append,List.map_append,List.map_map]
  congr 2
  apply List.map_congr_left
  intro pair _
  apply width

theorem Scheduled.symTab (p : Scheduled k stk .loopFixed3Word span) (i j : Nat) :
    buildSymTab (p.blocks i) = buildSymTab (p.blocks j) :=
  buildSymTab_congr _ _ (p.wordCounts i j)

private def contextOf (b : Booking) :=
  (b.staging,b.laneRelease,b.pdmKnown,b.callFence,b.servo,b.servoFence)

private theorem chargedNeeds (check : AccessTime → Except ScheduleError PUnit)
    {xs : List AccessTime} {b out : Booking} {span : Nat} {start : CycleExpr}
    (ok : xs.foldlM (fun acc a =>
      (fun _ => acc.need span a.resource (later start a.cycle)) <$> check a) b = .ok out) :
    contextOf out = contextOf b ∧ out.toneReady = b.toneReady := by
  induction xs generalizing b with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,h,k⟩ := bind_ok ok
    cases e : check a with
    | error _ => rw [e] at h; contradiction
    | ok _ =>
      rw [e] at h
      cases h
      obtain ⟨eq,t⟩ := ih k
      rw [eq,t]
      cases a.resource <;> exact ⟨rfl,rfl⟩

private theorem chargedReleases {b a : Booking} (start : CycleExpr) (xs : List AccessTime)
    (same : a.toneReady = b.toneReady) :
    let applyAll (x : Booking) := xs.foldl
      (fun acc e => acc.release e.resource (later start e.cycle)) x
    contextOf (applyAll a) = contextOf a ∧ (applyAll a).toneReady = (applyAll b).toneReady := by
  induction xs generalizing a b with
  | nil => exact ⟨rfl,same⟩
  | cons x xs ih =>
    let update := fun (p : Booking) => p.release x.resource (later start x.cycle)
    have ready : (update a).toneReady = (update b).toneReady := by
      unfold update
      cases x.resource <;> simp [Booking.release,same]
    have unchanged : contextOf (update a) = contextOf a := by unfold update; cases x.resource <;> rfl
    obtain ⟨ctx,eq⟩ := ih ready
    exact ⟨ctx.trans unchanged,eq⟩

structure Charged (entry out : Booking) (k : BoardKind) (start : CycleExpr) (p : PeripheralPlan) : Prop where
  staging : out.staging = entry.staging
  lane : out.laneRelease = entry.laneRelease
  known : out.pdmKnown = entry.pdmKnown
  call : out.callFence = entry.callFence
  servo : out.servo = entry.servo
  fence : out.servoFence = entry.servoFence
  tones : out.toneReady = ((p.timing k).releases.foldl
    (fun acc e => acc.release e.resource (later start e.cycle)) entry).toneReady

theorem charged {ctx k entry start p out}
    (ok : resources span ctx k entry start p = .ok out) :
    Charged entry out k start p := by
  unfold resources at ok
  simp only [List.forIn_yield_eq_foldlM,bind_pure_comp] at ok
  have mp {α β : Type} {f : α → β} {x : Except ScheduleError α} {z}
      (h : f <$> x = .ok z) : ∃ a, x = .ok a ∧ f a = z := by
    cases x <;> cases h; exact ⟨_,rfl,rfl⟩
  obtain ⟨a,h,rfl⟩ := mp ok
  obtain ⟨ctx,eq⟩ := chargedNeeds _ h
  obtain ⟨kept,tone⟩ := chargedReleases start (p.timing k).releases eq
  rw [ctx] at kept
  simp only [contextOf,Prod.mk.injEq] at kept
  exact ⟨kept.1,kept.2.1,kept.2.2.1,kept.2.2.2.1,kept.2.2.2.2.1,kept.2.2.2.2.2,tone⟩

/-- Either issue the ordinary setup in order, or materialize a mask
through one or two independently placed register loads. -/
inductive SetupIssue {fixed : List (RigidIssue Work)} {fits : Work → Nat → Bool}
    (ctx : Deadline) (entry : Plan span fixed fits) (leases : MaskLeases)
    (fence nominal : CycleExpr) (plan p : PeripheralPlan) :
    Plan span fixed fits → MaskLeases → Prop where
  | direct {beforeIssue out : Plan span fixed fits}
      (plain : p.splitMask = none)
      (setup : entry.prepare ctx nominal p.prepare.length (.words p.prepare) = .ok beforeIssue)
      (issue : beforeIssue.refine ctx .machine plan 6 (selectorNeutral p.issue) = .ok out) :
      SetupIssue ctx entry leases fence nominal plan p out leases
  | split {m v a r} {first second out : Plan span fixed fits}
      (mask : p.splitMask = some (m,v,a))
      (reg : r ∈ CallABI.maskPairs)
      (slots : MaskSlots span fence (leases[r.toNat]?.getD (.fixed 0)) ctx.calibratedIssueCycle (immWidth m) v.width)
      (low : entry.prepare ctx slots.first (immWidth m) (.words (loadImm r m)) = .ok first)
      (high : first.prepare ctx slots.last v.width (.words (v.tailWords r)) = .ok second)
      (issue : second.refine ctx .machine plan r true = .ok out) :
      SetupIssue ctx entry leases fence nominal plan p out
        (leases.insert r.toNat (later ctx.calibratedIssueCycle 1))

theorem schedulePeripheral_direct {fixed : List (RigidIssue Work)} {fits : Work → Nat → Bool}
    {c : Plan span fixed fits} {ctx k book leases out} {plan : PeripheralPlan}
    (simple : plan.servoWrites = [])
    (ok : schedulePeripheral span ctx k book plan .machine c leases = .ok out) :
    let isPdm := pdmIssue plan
    let p := if isPdm then knownLiteral plan book.pdmKnown else plan
    ∃ t b, earlier ctx.calibratedIssueCycle p.prepare.length = some t ∧
      Charged book b k t p ∧ out.1 = {b with pdmKnown := b.pdmKnown || isPdm} ∧
      SetupIssue ctx c leases b.callFence t plan p out.2.1 out.2.2 := by
  intro isPdm p
  simp only [schedulePeripheral,simple,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte] at ok
  generalize hp : (if pdmIssue plan then knownLiteral plan book.pdmKnown else plan) = v at ok
  change p = v at hp
  subst v
  cases h : earlier ctx.calibratedIssueCycle p.prepare.length <;> rw [h] at ok <;> try contradiction
  rename_i t
  obtain ⟨b,cost,ok⟩ := bind_ok ok
  refine ⟨t,b,rfl,charged cost,?_⟩
  cases e : p.splitMask with
  | some pair =>
    obtain ⟨m,v,a⟩ := pair
    simp only [e] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i reg pool slots _
    obtain ⟨first,low,ok⟩ := bind_ok ok
    obtain ⟨second,high,ok⟩ := bind_ok ok
    obtain ⟨last,issued,done⟩ := bind_ok ok
    cases done
    exact ⟨rfl,.split e pool slots low high issued⟩
  | none =>
    simp only [e] at ok
    split at ok
    · rename_i empty
      obtain ⟨last,issued,done⟩ := bind_ok ok
      cases done
      refine ⟨rfl,.direct e ?_ issued⟩
      rw [List.isEmpty_iff.mp empty]
      rfl
    obtain ⟨first,hf,ok⟩ := bind_ok ok
    obtain ⟨last,issued,done⟩ := bind_ok ok
    cases done
    exact ⟨rfl,.direct e hf issued⟩

namespace Packing

variable {fixed : List (RigidIssue Work)} {fits : Work → Nat → Bool}

/-- The production fold carries the booking and leases between consecutive
source jobs. This is proof data, with no second job interpreter. -/
inductive Steps : Packing span fixed fits → List (Deadline × Preparation .machine) →
    Packing span fixed fits → Prop where
  | nil {p} : Steps p [] p
  | cons {p q out ctx op rest}
      (step : packOne (d := .machine) ctx op p = .ok q)
      (tail : Steps q rest out) : Steps p ((ctx,op)::rest) out

theorem packed {jobs : List (Deadline × Preparation .machine)} {p q : Packing span fixed fits}
    (ok : jobs.foldlM (fun s (ctx,op) => packOne ctx op s) p = .ok q) :
    Steps p jobs q := by
  induction jobs generalizing p with
  | nil => cases ok; exact .nil
  | cons job jobs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,first,tail⟩ := bind_ok ok
    exact .cons first (ih tail)

theorem Steps.tone {p q : Packing span fixed fits}
    (steps : Steps p ((ctx,.tone caps idx t varying render selectLane) :: jobs) q) :
    ∃ lab b cal, lab.calibratedIssueCycle = ctx.calibratedIssueCycle ∧
      scheduleTone render selectLane span lab p.book caps idx t p.calendar varying = .ok (b,cal) ∧
      Steps {p with book := b,calendar := cal} jobs q := by
  cases steps with
  | cons first tail =>
    simp only [packOne] at first
    obtain ⟨⟨b,cal⟩,h,k⟩ := bind_ok first
    cases k
    refine ⟨_,b,cal,?_,h,tail⟩
    rfl

theorem Steps.issue {p q : Packing span fixed fits}
    (steps : Steps p ((ctx,.peripheral k plan .machine) :: jobs) q) :
    ∃ b cal leases, schedulePeripheral span ctx k p.book plan .machine p.calendar p.leases =
        .ok (b,cal,leases) ∧ Steps {p with book := b,calendar := cal,leases} jobs q := by
  cases steps with
  | cons first tail =>
    simp only [packOne] at first
    obtain ⟨⟨b,cal,leases⟩,h,k⟩ := bind_ok first
    cases k
    exact ⟨b,cal,leases,h,tail⟩

end Packing

theorem packBoard_steps {sites : List (CycleExpr × Site k)} {rows boundary}
    (ok : packBoard lookup span board sites servo varying #[] = .ok (rows,boundary)) :
    ∃ (fixed : List (RigidIssue Work)) (jobs : List (Deadline × Preparation .machine)) (fits : Work → Nat → Bool)
      (start : Reserved span fixed.reverse fits) (last : Packing span fixed.reverse fits),
      fixedIssues lookup board sites [] = .ok fixed.reverse ∧
      prepareJobs lookup board sites varying [] = .ok jobs.reverse ∧
      Packing.Steps {calendar := start.plan, book := {servo}} jobs last ∧
      last.calendar.rows = rows ∧ last.book.toIslandBoundary = boundary := by
  unfold packBoard at ok
  obtain ⟨fixed,hf,ok⟩ := bind_ok ok
  obtain ⟨jobs,hj,ok⟩ := bind_ok ok
  simp only [List.zipIdx_nil,List.forIn_nil,Array.isEmpty_empty,
    ↓reduceIte,pure_bind] at ok
  obtain ⟨p,hp,done⟩ := bind_ok ok
  cases done
  unfold pack at hp
  obtain ⟨reserved,_,h⟩ := bind_ok hp
  exact ⟨fixed.reverse,jobs.reverse,_,reserved,p,by simpa using hf,by simpa using hj,Packing.packed h,rfl,rfl⟩

inductive RFWrite : RwgOp → Prop where
  | pdm : RFWrite (.pdmWrite v)
  | strobe : RFWrite (.rwgCommit ports rst m v)

inductive RwgSites (caps : RwgCaps) (varying : CycleExpr → Fin 128 → List CsrAddr) :
    List (CycleExpr × Site (.rwg caps)) → List (RigidIssue Work) →
    List (Deadline × Preparation .machine) → Prop where
  | nil : RwgSites caps varying [] [] []
  | stage {due desired ch idx tone sites fixed jobs ctx}
      (stamp : ctx.calibratedIssueCycle = due)
      (tail : RwgSites caps varying sites fixed jobs) :
      RwgSites caps varying ((due,⟨desired,ch,.peripheral (.rwgStage idx tone)⟩)::sites)
        fixed ((ctx,.tone caps idx tone (varying due idx) Work.tone
          (fun lane => .words [selectBank fteAddr lane.val]))::jobs)
  | issue {due desired ch op sites fixed jobs ctx p}
      (stamp : ctx.calibratedIssueCycle = due)
      (rf : RFWrite op) (lowered : RwgOp.lower caps op 19 = some p)
      (simple : p.servoWrites = []) (neutral : selectorNeutral p.issue)
      (tail : RwgSites caps varying sites fixed jobs) :
      RwgSites caps varying ((due,⟨desired,ch,.peripheral op⟩)::sites)
        (⟨ctx,due,1,.words [p.issue],portMask (.rwg caps) op,false,true⟩::fixed)
        ((ctx,.peripheral (.rwg caps) p .machine)::jobs)

inductive RwgOnly (caps : RwgCaps) : List (CycleExpr × Site (.rwg caps)) → Prop where
  | nil : RwgOnly caps []
  | stage : RwgOnly caps sites →
      RwgOnly caps ((due,⟨desired,ch,.peripheral (.rwgStage idx tone)⟩)::sites)
  | issue : RFWrite op → RwgOnly caps sites →
      RwgOnly caps ((due,⟨desired,ch,.peripheral op⟩)::sites)

private theorem rwg_sites {caps sites fixed jobs}
    (rf : RwgOnly caps sites)
    (hf : fixedIssues lookup board sites init = .ok fixed)
    (hj : prepareJobs lookup board sites varying first = .ok jobs) :
    ∃ fs js, RwgSites caps varying sites fs js ∧
      fixed = fs.reverse ++ init ∧ jobs = js.reverse ++ first := by
  induction rf generalizing init first with
  | nil => cases hf; cases hj; exact ⟨[],[],.nil,rfl,rfl⟩
  | @stage sites due desired ch idx tone _ ih =>
    let site : Site (.rwg caps) := ⟨desired,ch,.peripheral (.rwgStage idx tone)⟩
    let job : Preparation .machine := .tone caps idx tone (varying due idx) Work.tone
      (fun lane => .words [selectBank fteAddr lane.val])
    simp only [fixedIssues,List.forIn_cons] at hf
    simp only [prepareJobs,List.forIn_cons] at hj
    with_unfolding_all change fixedIssues lookup board sites init = .ok fixed at hf
    with_unfolding_all change prepareJobs lookup board sites varying ((siteContext board site due,job) :: first) = .ok jobs at hj
    obtain ⟨fs,js,rows,eq,endEq⟩ := ih hf hj
    refine ⟨_,_,.stage (ctx := siteContext board site due) rfl rows,eq,?_⟩
    simpa [job] using endEq
  | @issue op sites due desired ch cmd _ ih =>
    have plan : ∃ p, RwgOp.lower caps op 19 = some p := by cases cmd <;> exact ⟨_,rfl⟩
    obtain ⟨p,lower⟩ := plan
    have supported : p.servoWrites = [] ∧ selectorNeutral p.issue := by
      cases cmd with
      | pdm => cases lower; exact ⟨rfl,rfl⟩
      | strobe =>
        obtain ⟨servo,_,_,_,_,w⟩ := commit_issue lower
        exact ⟨servo,by rw [w]; rfl⟩
    let ctx := siteContext board (k := .rwg caps) ⟨desired,ch,.peripheral op⟩ due
    let row : RigidIssue Work := ⟨ctx,due,1,.words [p.issue],portMask (.rwg caps) op,false,true⟩
    have fixedStep : fixedIssues lookup board sites (row :: init) = .ok fixed := by
      simp only [fixedIssues,List.forIn_cons,stagePayload,fixedSlot] at hf
      have width : (Slot.mk due (.words [p.issue])).stop.b-due.b = 1 := by
        simp [Slot.stop,later]
      unfold row
      rw [← width,← supported.2]
      cases cmd <;> cases lower <;> exact hf
    have jobsStep : prepareJobs lookup board sites varying ((ctx,.peripheral (.rwg caps) p .machine)::first) = .ok jobs := by
      simp only [prepareJobs,List.forIn_cons] at hj
      cases cmd <;> cases lower <;> exact hj
    obtain ⟨fs,js,rows,eq,endEq⟩ := ih fixedStep jobsStep
    exact ⟨_,_,.issue (ctx := ctx) rfl cmd lower supported.1 supported.2 rows,
      by simpa [row] using eq,by simpa using endEq⟩

theorem packBoard_rwg {caps sites rows boundary} (supported : RwgOnly caps sites)
    (ok : packBoard lookup span board sites servo varying #[] = .ok (rows,boundary)) :
    ∃ (fs : List (RigidIssue Work)) (js : List (Deadline × Preparation .machine))
      (fits : Work → Nat → Bool) (start : Reserved span fs.reverse fits)
      (last : Packing span fs.reverse fits),
      RwgSites caps varying sites fs js ∧
      Packing.Steps {calendar := start.plan, book := {servo}} js last ∧
      last.calendar.rows = rows ∧ last.book.toIslandBoundary = boundary := by
  obtain ⟨fs,js,fits,start,last,hf,hj,run,rows,exit⟩ := packBoard_steps ok
  obtain ⟨f,j,h,ef,ej⟩ := rwg_sites supported hf hj
  simp only [List.append_nil,List.reverse_inj] at ef ej
  subst f j
  exact ⟨_,_,_,start,last,h,run,rows,exit⟩


/-- Invert the RSP preparation and reservation folds together. -/
inductive RspSites : List (CycleExpr × Site .rsp) → List (RigidIssue Work) →
    List (Deadline × Preparation .machine) → Prop where
  | nil : RspSites [] [] []
  | issue {due desired ch op sites fixed jobs ctx}
      (stamp : ctx.calibratedIssueCycle = due)
      (tail : RspSites sites fixed jobs) :
      RspSites ((due,⟨desired,ch,.peripheral op⟩)::sites)
        (⟨ctx,due,1,.words [(RspOp.lower op 19).issue],portMask .rsp op,false,
          selectorNeutral (RspOp.lower op 19).issue⟩::fixed)
        ((ctx,.peripheral .rsp (RspOp.lower op 19) .machine)::jobs)

private theorem rsp_sites {sites : List (CycleExpr × Site .rsp)} {fixed jobs}
    (only : ∀ i ∈ sites, ∃ op, i.2.op = .peripheral op)
    (hf : fixedIssues lookup board sites init = .ok fixed)
    (hj : prepareJobs lookup board sites varying first = .ok jobs) :
    ∃ fs js, RspSites sites fs js ∧
      fixed = fs.reverse ++ init ∧ jobs = js.reverse ++ first := by
  induction sites generalizing init first with
  | nil => cases hf; cases hj; exact ⟨[],[],.nil,rfl,rfl⟩
  | cons site sites ih =>
    obtain ⟨due,desired,ch,op⟩ := site
    cases op with
    | callIso => obtain ⟨_,eq⟩ := only _ (.head _); contradiction
    | peripheral op =>
      let ctx := siteContext board (k := .rsp) ⟨desired,ch,.peripheral op⟩ due
      let p := RspOp.lower op 19
      let row : RigidIssue Work :=
        ⟨ctx,due,1,.words [p.issue],portMask .rsp op,false,selectorNeutral p.issue⟩
      have fixedStep : fixedIssues lookup board sites (row :: init) = .ok fixed := by
        simp only [fixedIssues,List.forIn_cons,stagePayload,fixedSlot] at hf
        have width : (Slot.mk due (.words [p.issue])).stop.b-due.b = 1 := by
          simp [Slot.stop,later]
        unfold row
        rw [← width]
        exact hf
      have jobsStep : prepareJobs lookup board sites varying
          ((ctx,.peripheral .rsp p .machine)::first) = .ok jobs := by
        simp only [prepareJobs,List.forIn_cons] at hj
        exact hj
      obtain ⟨fs,js,rows,eq,endEq⟩ := ih (fun i hi => only i (.tail _ hi)) fixedStep jobsStep
      exact ⟨_,_,.issue (ctx := ctx) rfl rows,by simpa [row,p] using eq,by simpa [p] using endEq⟩

theorem packBoard_rsp {sites : List (CycleExpr × Site .rsp)} {rows boundary}
    (only : ∀ i ∈ sites, ∃ op, i.2.op = .peripheral op)
    (ok : packBoard lookup span board sites servo varying #[] = .ok (rows,boundary)) :
    ∃ (fs : List (RigidIssue Work)) (js : List (Deadline × Preparation .machine))
      (fits : Work → Nat → Bool) (start : Reserved span fs.reverse fits)
      (last : Packing span fs.reverse fits),
      RspSites sites fs js ∧
      Packing.Steps {calendar := start.plan, book := {servo}} js last ∧
      last.calendar.rows = rows ∧ last.book.toIslandBoundary = boundary := by
  obtain ⟨fs,js,fits,start,last,hf,hj,run,rows,exit⟩ := packBoard_steps ok
  obtain ⟨f,j,h,ef,ej⟩ := rsp_sites only hf hj
  simp only [List.append_nil,List.reverse_inj] at ef ej
  subst f j
  exact ⟨_,_,_,start,last,h,run,rows,exit⟩

private theorem peripheral_widths {sites : List (CycleExpr × Site k)} {initial final}
    (prior : ∀ i ∈ initial, RigidIssue.width (α := Work) i = 1)
    (ok : fixedIssues (fun _ => none) board sites initial = .ok final) :
    ∀ i ∈ final, i.width = 1 := by
  induction sites generalizing initial with
  | nil => cases ok; exact prior
  | cons z sites ih =>
    obtain ⟨due,desired,channel,op⟩ := z
    simp only [fixedIssues,List.forIn_cons] at ok
    split at ok
    · exact ih prior ok
    split at ok <;> try contradiction
    rename_i slot hs
    have width : slot.stop.b - due.b = 1 := by
      cases op with
      | callIso => contradiction
      | peripheral op =>
        simp only [fixedSlot,bind,Option.bind] at hs
        cases h : lowerBoardOp k op 19 <;> rw [h] at hs
        · contradiction
        cases hs
        simp [Slot.stop,later]
    apply ih _ ok
    exact List.forall_mem_cons.mpr ⟨width,prior⟩

theorem packBoard_deadline {sites : List (CycleExpr × Site k)} {rows boundary}
    (ok : packBoard (fun _ => none) span board sites servo varying #[] = .ok (rows,boundary))
    {key : Nat} {row : CalendarEntry Work} (hit : rows[key]? = some row)
    (due : row.start.b = row.context.calibratedIssueCycle.b) : row.length = 1 := by
  obtain ⟨fs,_,_,_,last,hf,_,_,rfl,_⟩ := packBoard_steps ok
  rcases (last.calendar.legal hit).2 with ⟨i,hi,_,len,_⟩ | prep
  · exact len.trans (peripheral_widths (by simp) hf i hi)
  have pos := last.calendar.valid.positive hit 0 (Nat.zero_le _)
  have endAt := before_sound prep (Nat.zero_le span)
  simp [Calendar.timeline,CalendarEntry.stop,later,Scheduling.CycleExpr.eval,due] at pos endAt
  omega

end IslandScheduler
end RTMQ.Lowering
