import Conversion.CatSeqToRTMQ.Indexed.Time
import Conversion.CatSeqToRTMQ.Device.Ordinary
import Conversion.CatSeqToRTMQ.Device.Timed

namespace CatSeq
open RTMQ.IR

def TimedOp.Budget.board (kind : IssueKind) (op : BoardOp k) : Except String TimedOp.Budget := do
  let some p := lowerBoardOp _ op 0x13 | throw "unsupported peripheral operation"
  return TimedOp.Budget.peripheral kind p

/-- Pending sites already include path compensation. A coalescible
lifecycle write needs no additional slot. -/
def Pending.follow (i : BoardId r) (sites : List (Pending r.boards[i].kind))
    (cursor : Int) (path : Duration) (channel : Nat) (op : BoardOp r.boards[i].kind) :
    Except String Nat := do
  let board := r.boards[i]
  let cost ← TimedOp.Budget.board .commit op
  let due := cursor - path.cycles
  let issue := board.issueOffset due channel
  let mut gap := 0
  let mut shared := 0
  for y in sites do
    let release := board.issueOffset y.due.b y.channel + y.occupancy
    let need := cost.follow release issue
    if let .peripheral prev := y.op then
      if y.due.b == due && board.outputDelay y.channel == board.outputDelay channel &&
          (TimedOp.merge i .commit none _ prev op).isOk then
        shared := max shared need
        continue
    gap := max gap need
  -- Any positive shift loses the original coalescing opportunity.
  return if gap == 0 then 0 else max gap shared

end CatSeq

namespace CatSeq.CompileM
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

def wire (e : WireEndpoint rig) : CompileM rig (WireState rig) := do
  let s ← get
  liftM (checkAccess s.latest Anchor.before s.cursor e)
  return (s.shadow.lookup e).getD {}

namespace Internal

def update (e : WireEndpoint rig) (f : WireState rig → WireState rig) : CompileM rig Unit := do
  let w ← wire e
  modify fun s => {s with
    latest := s.latest.insert e s.cursor
    writes := s.writes.insert e ()
    shadow := s.shadow.insert e (f w)}

def site (i : BoardId rig) (channel : Nat) (op : IslandOp rig.boards[i].kind)
    (mode : Option OutputMode := none)
    (authorized : Fin 128 → Bool := fun _ => false) (boundary : CallBoundary := {})
    (occupancy := 1) (pdmInput : Word × Word := (0,0)) (parked : BitVec 4 := 0) : CompileM rig Unit :=
  modify fun s =>
    let sites (j : BoardId rig) : List (Pending rig.boards[j].kind) :=
      if h : i = j then
        (h ▸ Pending.mk s.cursor channel op s.label mode authorized boundary occupancy pdmInput parked) :: s.sites j
      else s.sites j
    {s with sites}

def emit (i : BoardId rig) (channel : Nat) (op : BoardOp rig.boards[i].kind) : CompileM rig Unit :=
  site i channel (.peripheral op)

def applyServo (i : BoardId r) (writes : List ServoWrite) : CompileM r Unit := do
  for write in writes do
    let w ← wire (.servo i write.bank)
    require w.servo.isSome "unknown servo state at control-flow join"
    update (.servo i write.bank) (·.storeServo write)

/-- Validate sample meaning against exactly the Servo writes published by
the provider (or emitted inline). Raw writes invalidate the addressed lane.
Fold in commit order, including every trip of a fixed counted body. -/
def recordFeedback (s : SeqState r) (i : BoardId r) (writes : List ServoWrite)
    (requests : List Servo.Request) : Except String (Option (List Servo.Observation)) := do
  let some previous := s.feedback | do
    unless requests.isEmpty do throw "feedback requires a checked RSP task"
    return none
  -- A final flush seals the journal. Never consult island-local evidence
  -- again after the epoch changes, including after a direct flush.
  unless s.epoch == 0 do throw "feedback journal is sealed"
  let mut log := previous
  if requests.isEmpty then
    for w in writes do
      if (log.find? (fun e => e.board == i.val && e.lane == w.bank)).any
          (fun e => e.edge == some .reconnect) then throw "interrupted feedback resume"
      log := ⟨i.val,w.bank,s.cursor.b,none,{}⟩ :: log
    return some log
  let some lanes := s.shadow.servoInputs i | throw "unknown feedback configuration"
  let mut current := lanes
  let mut rest := writes
  for req in requests do
    let ch := req.lane
    let tick := s.cursor.b + req.offset
    let prior := log.find? (fun e => e.board == i.val && e.lane == ch)
    let pending := prior.any (·.edge == some .reconnect)
    let f : Feedback.Facts := prior.elim {generation := some 0} (·.facts)
    let (a,ds) := Feedback.edgePlan ch req.edge
    let plan := RspOp.servoPlan ch a ds
    unless rest.take plan.servoWrites.length == plan.servoWrites do
      throw s!"RSP {ch}: uncovered or reordered feedback CALL writes"
    rest := rest.drop plan.servoWrites.length
    let l := current[ch]
    let facts ← match req.edge with
      | .commit .resumeFeedback => do
        unless pending && prior.any (·.tick + RspOp.enableCycles == tick) && l.route == Feedback.live ch do
          throw s!"RSP {ch} at {tick}: enable requires adjacent reconnect"
        pure f
      | edge => do
        if pending then throw "interrupted feedback resume"
        let op := match edge with
          | .reconnect => ServoIntent.resumeFeedback
          | .commit op => op
        let some out := Feedback.transfer i.val ch (log.length + 1) l f op
          | throw s!"RSP {ch} at {tick}: invalid {repr op}, missing sample or configuration"
        pure out
    log := ⟨i.val,ch,tick,some req.edge,facts⟩ :: log
    for w in plan.servoWrites do
      current := current.set w.bank ((Servo.Bank.mk current[w.bank] false).store w).lane
  unless rest.isEmpty do throw "uncovered feedback CALL suffix"
  return some log

def commitServo (i : BoardId r) (writes : List ServoWrite)
    (requests : List Servo.Request) : CompileM r Unit := fun s => do
  let feedback ← recordFeedback s i writes requests
  (applyServo i writes).run {s with feedback}

def invalidate (xs : List (WireEndpoint rig)) (armed : List Nat := []) : CompileM rig Unit :=
  xs.forM fun e => update e fun _ => WireState.invalidated armed e.physicalKey

end Internal
open Internal

def ordinary (op : Source.Op r Source.Ty.Value) (flexible := false)
    (feedback : List Servo.Request := []) : CompileM r Unit := do
  let effect ← liftM (op.projectOrdinary (fun v => some v))
  if flexible then
    let s ← get
    let gap ← liftM (Pending.follow op.board (s.sites op.board) s.cursor.b
      effect.access.pathDelay effect.access.channel effect.payload)
    if gap != 0 then Core.wait ⟨gap⟩
  let issue := Core.withLead effect.access.pathDelay (emit op.board effect.access.channel effect.payload)
  let s ← get
  let history : EndpointHistory r Anchor := ⟨s.rf.wiring,s.latest⟩
  let next ← liftM (history.visit .fixed s.cursor effect.access)
  let admitted := {s with rf.wiring := next.wiring, latest := next.latest}
  match effect.state with
  | .level key high =>
    let w := (s.shadow.lookup key).getD {}
    set {admitted with writes := s.writes.insert key ()
                       shadow := s.shadow.insert key {w with ttlState := some high}}
  | .touch key =>
    set {admitted with writes := s.writes.insert key ()
                       shadow := s.shadow.insert key ((s.shadow.lookup key).getD {})}
  | .servo c action setup =>
    set admitted
    let lane := s.shadow.servoLane c.board c.channel
    commitServo c.board (← liftM (Servo.writes lane c.channel action setup)) feedback
  issue

def setTtl (ch : TtlOut rig) (high : Bool) : CompileM rig Unit := ordinary (.ttl ch high)

def withTtlHigh (ch : TtlOut rig) (body : CompileM rig α) :=
  setTtl ch true *> body <* setTtl ch false

end CatSeq.CompileM
