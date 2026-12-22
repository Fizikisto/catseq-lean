import RTMQ.Conversion.ScheduleToMachine.IslandScheduler

namespace RTMQ.Placement
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

def allocateFor (locals : Nat) (initial : AllocState) (stmts : List (RTStmt k)) : Except String AllocState := do
  let fn : RTFunc k := ⟨locals,0,#[]⟩
  let some u := stmts.foldlM (allocStmt fn) initial | throw "unallocatable realtime region"
  return u

structure Packet (k : BoardKind) where
  tick : Nat
  delay : Nat
  label : String
  channel : Nat
  before : List (RTStmt k)
  issue : RTStmt k
  pdmMask : Word := 0

private def isSample : (k : BoardKind) → RTStmt k → Bool
  | .master, .peripheral .ttlRead _ => true
  | _, _ => false

private def toneStage : (k : BoardKind) → RTStmt k → Option (RwgCaps × Fin 128 × ToneSpec)
  | .rwg caps, .peripheral (.rwgStage idx t) _ => some (caps,idx,t)
  | _, _ => none

def placementError (ctx : IslandScheduler.Deadline) (blocker : String) (avail needed : Nat) :=
    ({ctx with blocker, availableCycles := avail, requiredCycles := needed} : IslandScheduler.ScheduleError).render

/-- The physical issue and preparation are priced together. The register
allocation here is the compact work frontier, without inter-job gaps.
The calendar owns resource releases. Emission checks the actual slots. -/
structure Charged (k : BoardKind) where
  private mk ::
  packet : Packet k
  setup : Nat
  width : Nat
  sample : Bool
  plan : Option PeripheralPlan

private def price (locals : Nat) (state : AllocState) (j : Packet k) :
    Except String ({x : Charged k // x.packet = j} × AllocState) := do
  let before ← allocateFor locals {state with words := #[]} j.before
  let prep := before.cycles - state.cycles
  let sample := isSample k j.issue
  match j.issue with
  | .peripheral op _ =>
    let some p := lowerBoardOp k op 19 | throw "unsupported realtime peripheral"
    let width := if sample then 1+tcsGap else 1
    let pdm := IslandScheduler.pdmIssue p
    let size := (if pdm then knownLiteral p before.pdmKnown.isSome else p).prepare.length
    let known := match k,op with
      | .rwg _,.pdmWrite w => some w
      | _,_ => before.pdmKnown
    return (⟨.mk j (prep + size) width sample (some p),rfl⟩,
      {before with cycles := before.cycles + size + width, pdmKnown := known})
  | .writeGpioReg .. | .writeRspDacReg .. =>
    -- Only these two register sinks end a projected command. RAW stalls
    -- belong to the preceding value plan, never to the fixed issue.
    let intrinsic ← allocateFor locals {} [j.issue]
    return (⟨.mk j prep intrinsic.cycles false none,rfl⟩,
      {before with cycles := before.cycles + intrinsic.cycles})
  | _ => throw "expected a physical issue after movable work"

def charge (locals : Nat) (jobs : List (Packet k)) (state : AllocState := {}) :
    Except String (List (Charged k)) :=
  match jobs with
  | [] => .ok []
  | j::js => do
    let (q,next) ← price locals state j
    return q.val :: (← charge locals js next)

theorem charge_exact {js : List (Packet k)} {s : AllocState}
    (ok : charge locals js s = .ok out) : out.map Charged.packet = js := by
  induction js generalizing s out with
  | nil => cases ok; rfl
  | cons j js ih =>
    rw [charge] at ok
    cases h : price locals s j with
    | error e => rw [h] at ok; contradiction
    | ok result =>
      obtain ⟨q,t⟩ := result
      rw [h] at ok
      cases e : charge locals js t <;>
        simp only [bind,Except.bind,e,pure,Except.pure] at ok
      · contradiction
      cases ok
      rw [List.map_cons,q.property,ih e]

/-- Reserve physical slots with the same calendar as outer islands.
    Source edges remain available to the independent call projection checker. -/
def schedule (locals boardId origin lead : Nat) (jobs : List (Charged k)) (initial : AllocState) :
    Except String (IslandScheduler.Calendar (RTStmt k) × List (Nat × Nat)) := do
  let mut fixed := []
  let mut edges := []
  let mut tasks : List (IslandScheduler.Deadline × IslandScheduler.Preparation (.projected k)) := []
  let context (j : Packet k) : Except String IslandScheduler.Deadline := do
    let base := Scheduling.CycleExpr.fixed (j.tick-origin)
    let endpoint := match j.issue with
      | .peripheral op _ => IslandScheduler.endpointName j.channel k op
      | _ => s!"channel={j.channel}"
    let some due := IslandScheduler.physicalIssue base lead j.delay | throw s!"stageLabel={j.label} board={boardId} {endpoint} sourceTick={j.tick} calibratedIssueCycle={((lead + base.b : Nat) : Int) - j.delay} blocker=before board entry availableCycles={lead+base.b} requiredCycles={j.delay}"
    return ⟨j.label,boardId,endpoint,.fixed j.tick,due⟩
  for item in jobs do
    let job := item.packet
    let ctx ← context job
    let rel := lead + (job.tick-origin)
    let due := ctx.calibratedIssueCycle
    let sample := item.sample
    let width := item.width
    let start := if sample then due.b else due.b+1-width
    unless start ≥ initial.cycles && (sample || start+width == due.b+1) do throw ({ctx with blocker := "issue before region",availableCycles := due.b+1-initial.cycles,requiredCycles := width} : IslandScheduler.ScheduleError).render
    let mask := match job.issue with
      | .peripheral op _ => IslandScheduler.portMask k op
      | _ => 0
    let neutral := item.plan.any fun p => IslandScheduler.selectorNeutral p.issue
    fixed := ⟨ctx,.fixed start,width,job.issue,mask,false,neutral⟩ :: fixed
    unless sample do edges := (rel,job.delay) :: edges
    for stmt in job.before do
      if let some (caps,idx,target) := toneStage _ stmt then
        tasks := (ctx,.tone caps idx target target.callWitness RTStmt.stageRows RTStmt.selectTone) :: tasks
      else
        tasks := (ctx,.register locals stmt false) :: tasks
    if sample then
      tasks := (ctx,.register locals job.issue true) :: tasks
    else if let .peripheral op v := job.issue then
      let some p := item.plan | throw (placementError ctx "missing charged peripheral" 0 1)
      tasks := (ctx,.peripheral k p (.projected op v)) :: tasks
  let book : IslandScheduler.Booking := {
    toneReady := initial.stageReady.map Scheduling.CycleExpr.fixed, strobeReady := initial.strobeReady.map Scheduling.CycleExpr.fixed
    callFence := .fixed initial.cycles, staging := initial.staging, pdmKnown := initial.pdmKnown.isSome}
  let packed ← (IslandScheduler.pack (d := .projected k) 0 fixed.reverse tasks.reverse book initial).mapError (·.render)
  return (packed.calendar.rows,edges.reverse)

end RTMQ.Placement
