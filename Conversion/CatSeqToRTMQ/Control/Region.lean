import Conversion.CatSeqToRTMQ.Control.Walk
import Conversion.CatSeqToRTMQ.Device.Operand
import Conversion.CatSeqToRTMQ.Control.Timed
import RTMQ.Conversion.ControlToMachine.Barrier
import Scheduling.Boundary
import Conversion.Core.Bindings
import Conversion.CatSeqToRTMQ.Memory.Layout
import CatSeq.Analysis.LocalDataflow
import Conversion.CatSeqToRTMQ.Device.Inbox
import Conversion.CatSeqToRTMQ.Control.LocalCall
import CatSeq.DSL.Entry
import CatSeq.Analysis.Control
import RTMQ.Assembly.Control
import RTMQ.Assembly.Communication
import RTMQ.Assembly.Arithmetic

/-! Shared single-board region lowering. Keep declared cursor time separate from
instruction occupancy. A local read of WCL observes the cursor deadline. -/
namespace CatSeq.Entry
open Scheduling (TimeBoundary deadline_iff drain_earliest)
open Source RTMQ RTMQ.IR RTMQ.Spec RTMQ.Assembly RTMQ.Lowering
variable {r : Rig}

abbrev Region (r : Rig) := Block r (arguments []) (UserOp r)

/-- Only a linear load/wait prefix ending in a single DA8 latch can
leave a gap for the counted backedge. Save the insertion point while
generating the actual setup and release instructions exactly once. -/
inductive LatchSlot where
  | ordinary
  | reserve
  | reserved (edge setup : Nat)

structure Frame (r : Rig) (ps : Parameters := []) where
  -- Only a standalone entry starts cold. The CALL prologue establishes TIM.
  cold : Bool := false
  args : Array Reg := #[]
  -- Exact occupancy of completed spans on fixed returning paths.
  spent : Nat := 0
  -- A positive user wait commits its endpoint even at a natural exit.
  committed : Bool := false
  timedTail : Bool := false
  locals : List (Cell r × Reg) := []
  results : Conversion.Bindings Reg := {}
  placements : List (Memory.Placement r) := []
  history : EndpointHistory r Anchor := {}
  rows : Array (Observation r) := #[]
  calls : Array (BoundCall r) := #[]
  pending : Array (DA8Out r × Expr (arguments ps) .dac) := #[]
  counters : List (Memory.Counter r × Reg) := []
  cursor : Nat := 0
  used : Nat := 0
  elapsed : Nat := 0
  counterSetup : Nat := 0
  latch : LatchSlot := .ordinary

private def Frame.start (s : Frame r ps) : Code (Frame r ps) := do
  if !s.cold then return s
  emit [runningRsm]
  return {s with cold := false, used := s.used + 1}

def Frame.resolve (s : Frame r ps) (x : Cell r) : Code Reg := do
  let some v := s.locals.lookup x | throw s!"unbound or remote word {x.name}"
  return v

private def padding (cycles : Nat) : Except String (List Instr) := do
  let some gap := IslandScheduler.gap .loopFixed3Word 0 (.fixed 0) (.fixed cycles)
    | throw "driver wait exceeds TIM range"
  return gap.emit 0

private def pad (cycles : Nat) : Code Unit := do
  emit (← liftM (padding cycles))

theorem settle_exact {used tail deadline : Nat} (h : used + tail ≤ deadline) :
    used + (deadline - (used + tail)) + tail = deadline := by omega

private def settle (used target : Nat) (tail := 0) (kind := TimeBoundary.deadline) : Code Nat := do
  let some delay := kind.plan target used tail | throw "entry deadline missed"
  pad delay
  return used + delay + tail

def Frame.closed (s : Frame r ps) (kind : TimeBoundary) (ticks : Nat) : Frame r ps :=
  {s with spent := if kind = .cut then 0 else s.spent + ticks
          history := if kind = .cut then {s.history with latest := {}} else s.history
          used := 0, elapsed := 0, cursor := 0, committed := false, timedTail := false}

def Frame.resume (s : Frame r ps) (wake : Nat) : Frame r ps := {s with used := wake}

theorem cut_restart (s : Frame r ps) (ticks wake target delay : Nat) :
    let next := (s.closed .cut ticks).resume wake
    next.spent = 0 ∧ next.elapsed = 0 ∧ next.cursor = 0 ∧ next.committed = false ∧
    (TimeBoundary.deadline.plan target next.used 0 = some delay ↔ wake + delay = target) := by
  simp [Frame.closed, Frame.resume, deadline_iff]

/-- A zero cursor is an ordered group of operations without an intervening
deadline. Actual deadlines (including a latch at zero) use settle directly. -/
def Frame.policy (s : Frame r ps) (kind : TimeBoundary) : TimeBoundary :=
  if s.committed then .deadline else if s.cursor == 0 && !s.timedTail then .drain else kind

theorem committed_exact (s : Frame r ps) (h : s.committed) (kind : TimeBoundary) (delay : Nat) :
    (s.policy kind).plan s.cursor s.used 0 = some delay ↔ s.used + delay = s.cursor := by
  simp [Frame.policy, h, deadline_iff]

theorem uncommitted_exit (s : Frame r ps) (h : s.committed = false)
    (kind : TimeBoundary) (elastic : kind ≠ .deadline) (delay : Nat) :
    (s.policy kind).plan s.cursor s.used 0 = some delay ↔
      s.used + delay = max s.cursor s.used := by
  have hkind : s.policy kind ≠ .deadline := by
    simp [Frame.policy, h]
    split <;> simp [elastic]
  simpa using drain_earliest hkind s.cursor s.used 0 delay

def closeSpan (s : Frame r ps) (kind : TimeBoundary) : Code (Frame r ps) := do
  let s ← if s.cursor > 0 then s.start else pure s
  let ticks ← settle s.used s.cursor 0 (s.policy kind)
  return s.closed kind ticks

def costSince (start : Nat) : Code Nat := do
  return codeCycles ((← get).pending.extract start).toList

def localOp (i : BoardId r) (s : Frame r ps) (op : LocalOp r) : Code (Frame r ps) := do
  let s ← if op matches .clock _ then do
    if let .flex _ := r.boards[i].kind then throw "coherent clock read on Flex"
    let out ← closeSpan s .deadline
    pure {out with elapsed := s.elapsed + max s.cursor s.used}
  else pure s
  let start := (← get).pending.size
  let mut locals := s.locals
  let mut results := s.results
  match op with
  | .declare dst value =>
    unless dst.board == i && (locals.lookup dst).isNone do throw s!"duplicate or remote local {dst.name}"
    locals := (dst, ← variableReg value.toNat) :: locals
  | .assign dst value => assign (← s.resolve dst) value.toNat
  | .binary dst op x y =>
    let rhs ← match y with
      | .imm b => pure (RegOrImm8.imm b)
      | .cell c => pure (.reg (← s.resolve c))
    alu op (← s.resolve dst) (← s.resolve x) rhs
  | .clock dst => readCSR (← s.resolve dst) wclAddr
  | .capture id src =>
    unless id.owner == i.val do throw "invalid snapshot definition"
    let reg ← slot
    copy reg (← s.resolve src)
    results ← liftM (results.bind id.key reg)
  | .restore dst id =>
    let reg ← liftM (results.resolve id.key)
    copy (← s.resolve dst) reg
  return {s with locals, results, used := s.used + (← costSince start)}

private def predicate (s : Frame r ps) (p : Condition r (arguments ps)) (flag : Reg) : Code Unit := do
  match p with
  | .nonzero cell => alu .neq flag (← s.resolve cell) (.imm 0)
  | .flag (.ref ref) =>
    let some reg := s.args[ref.index.val]? | throw "unbound condition"
    alu .neq flag reg (.imm 0)
  | .flag (.lit value) => assign flag value.toNat
  | _ => throw "single-board condition needs a local word"

def boundary (i : BoardId r) (next : Frame r ps) (cut : EventSource r) :
    Code (Frame r ps) := do
  discard (liftM (cut.checkOwner i))
  match cut with
  | .edge pin rising stamp =>
    let .flex _ := r.boards[i].kind | throw "edge source requires Flex"
    let .gpio n _ := pin.source | throw "edge requires a GPIO pin"
    unless pin.preload.isNone && !pin.readTag do throw "edge source owns the timestamp FIFO"
    let used ← waitFlexEdge n rising (← stamp.mapM next.resolve)
    return next.resume used
  | .message box => waitHostCmd (← liftM (box.localTag i))
  | .trigger pin start =>
    unless start == .asap do throw "startAfter requires a coordinated timed epoch"
    if pin.config.readTag then throw "entry trigger needs a tag consumer"
    let (arm,wake) ← liftM (Barrier.triggerWords pin.config)
    discard (awaitCut arm wake)
  return next.resume (codeCycles (← get).pending.toList)

def checkEffect (op : UserOp r) : Except String Unit :=
  if (ControlIR.userNeeds op).projection then throw "operation needs scheduled projection"
  else pure ()

private def patch (index target : Nat) : Code Unit :=
  patchEdge index (.jumpAbs target)

/-- Periodic and padded bodies must have a single auditable instruction path. -/
private def linear (ext : E → UserOp r) : Block r (arguments ps) E → Bool
  | .seq x y => linear ext x && linear ext y
  | .stage _ x | .located _ x => linear ext x
  | .emit (.memory _) | .emit (.loadDA8 ..) | .emit (.commitDA8 _) | .emit (.receive ..) | .emit (.publish ..) => true
  | .par x y => linear ext x && linear ext y
  | .wait _ | .pulse .. | .emit (.stamp _) | .emit (.device (.ttl ..)) => true
  | .emit (.external op _ _) => (checkEffect (ext op)).isOk
  | _ => false

/-- Both the back edge and the exit reserve the same certified footer. -/
theorem period_exact {elapsed used period : Nat} (form : LoopFooter)
    (fits : elapsed + used + form.cycles ≤ period) (again : Bool) (count flag : Reg) (head site : Nat) :
    let paid := elapsed + used + (period - (elapsed + used + form.cycles))
    paid + form.cost again count flag head site = period := by
  rw [LoopFooter.counted_control_time]
  exact settle_exact fits

private def closeAt (f : Frame r ps) (target tail : Nat) : Code Unit := do
  discard (settle (f.elapsed + f.used) target tail)

private def safePreparation (ext : E → UserOp r) : Block r (arguments ps) E → Bool
  | .seq a b => safePreparation ext a && safePreparation ext b
  | .wait t => t.lower == 0 && t.upper == 0
  | .emit (.external op _ _) => (ext op matches .word _)
  | .emit (.publish ..) => true
  | _ => false

private def allocateWord (s : Frame r ps) : WordMaterializer.Plan → Code Reg
  | .argument i => do
    let some reg := s.args[i]? | throw "unbound local argument"
    return reg
  | .result id => liftM (s.results.resolve id)
  | .literal w => variableReg w.toNat
  | .binary (some instr) a b => do
    let reg ← slot
    alu instr reg (← allocateWord s a) (.reg (← allocateWord s b))
    return reg
  | .binary none .. | .select .. => throw "unsupported local expression"

def operand (s : Frame r ps) {t : Ty} (x : Expr (arguments ps) t) : Code Reg := do
  allocateWord s (← liftM (WordMaterializer.project Template.Schema.empty.lowerBinding .cells .full x))

private def indexedAddress (s : Frame r ps) (c : Memory.Counter r) (base shift : Nat) : Code Reg := do
  let some remaining := s.counters.lookup c | throw "missing induction variable"
  let addr ← variableReg c.count
  alu .sub addr addr (.reg remaining)
  if shift != 0 then alu .shl addr addr (.imm (BitVec.ofNat 8 shift))
  if base != 0 then alu .add addr addr (.reg (← variableReg base))
  return addr

private def access (s : Frame r ps) (i : BoardId r) (obj : Memory.Object r) (idx : Memory.Index r)
    (op : Dch.Transfer) : Code Unit := do
  match ← liftM (Memory.address s.placements i obj idx) with
  | .dch offset none =>
    let some words := Dch.words r.boards[i].kind offset op | throw "invalid DCH transfer"
    emit words
  | .dch base (some c) =>
    let addr ← indexedAddress s c base 2
    emit (Dch.body [.amk dcaAddr (.xp 2 0) (.reg addr) .next] op)
  | .scp base counter =>
    let .load dst := op | throw "store to stable input"
    let addr ← match counter with
      | none => variableReg base
      | some c => indexedAddress s c base 0
    scratch dst addr

/-- Ordered effects retain their actual stream occupancy, including
bus drain and address materialization. Reads additionally bind one
result, so a volatile load cannot be replayed as a pure operand. -/
private def Frame.charge (s : Frame r ps) (cycles : Nat)
    (result : Option (ReadKey × Reg) := none) : Code (Frame r ps) := do
  let results ← match result with
    | none => pure s.results
    | some (key,reg) => liftM (s.results.bind key reg)
  return {s with results, used := s.used + cycles}

private def memoryOp (s : Frame r ps) (i : BoardId r) (op : Memory.Op r (arguments ps)) :
    Code (Frame r ps) := do
  let start := (← get).pending.size
  match op with
  | .load obj idx serial =>
    let key := ReadKey.mk obj.element.ty i.val serial
    let reg ← slot
    access s i obj idx (.load reg)
    s.charge (← costSince start) (some (key,reg))
  | .store obj idx x =>
    let src ← operand s x
    access s i obj idx (.store src)
    s.charge (← costSince start)

/-- Bound the next observation or CALL by the cursor. Keep work at the
same cursor in order and charge it to the next deadline. -/
def reachCursor (s : Frame r ps) : Code (Frame r ps) := do
  if s.cursor == 0 then return s
  let f ← closeSpan s .deadline
  return {f with elapsed := s.elapsed + s.cursor}

private def burst (i : BoardId r) (s : Frame r ps)
    (writes : Array (DA8Out r × Expr (arguments ps) .dac)) : Code Nat := do
  let start := (← get).pending.size
  let lanes : Array (Fin 16) := writes.map fun row => row.1.lane
  unless lanes.toList.Nodup do throw "DA8 lane reused before SPI completion"
  let xs ← writes.mapM fun (_,x) => operand s x
  let prep ← costSince start
  return prep + (← LocalCall.issueLoads r.boards[i].kind lanes xs)

private def issuePending (i : BoardId r) (s : Frame r ps) : Code (Frame r ps) := do
  unless s.rows.isEmpty && s.calls.isEmpty do
    let (used,history) ← placeSpan i (.running s.used s.cursor s.rows s.calls s.spent s.history)
    -- Only the enclosing boundary can consume trailing slack or drain
    -- unpaid occupancy. Preserve both the cursor and physical release.
    let atEdge := s.rows.any fun
      | .point tick (.device (.ttl ..)) => tick == s.cursor
      | _ => false
    let undated := s.rows.isEmpty && s.cursor == 0 && s.calls.all (·.tick == 0)
    return {s with rows := #[], calls := #[], history, used
                   timedTail := s.timedTail || (!undated && used > s.cursor)
                   committed := s.committed && !atEdge}
  if s.pending.isEmpty then return s
  let pre ← reachCursor s
  let cost ← burst i pre pre.pending
  Frame.charge {pre with pending := #[]} cost

private def transfer (i : BoardId r) : UserOp r →
    Except String (Transport.Fixed r (arguments []) (Transport.framePort i))
  | .invoke q site => Transport.selectFixed (Transport.framePort i) q site
  | _ => throw "unsupported scheduled control operation"

/-- The next serial launch at the undated origin must follow the release
of the preceding call. Both fork arms start at the same availability,
even when the left arm contains nested serial calls. The frame still
collects their physical reservations in lexical order. -/
private def issueOrder {α : Type} {xs : List (Block.ClockRow r Γ E)}
    (step : Nat → Block.ClockRow r Γ E → α → Code (α × Nat))
    (order : Block.Occurrences xs) (available : Nat) (s : α) : Code (α × Nat) :=
  match order with
  | .empty => pure (s,available)
  | .one row => step available row s
  | .stage _ x | .located _ x => issueOrder step x available s
  | .seq x y => do
    let (a,next) ← issueOrder step x available s
    issueOrder step y next a
  | .fork x y => do
    let (a,l) ← issueOrder step x available s
    let (b,h) ← issueOrder step y available a
    return (b,max l h)
  | .choice .. => throw "unsupported entry decision inside timed scope"

/-- Collect timed observations and bound service references in source order.
Physical sorting happens only after endpoint and entry checks. -/
private def issueTimed (resolve : Frame r ps → E → Transport.Registers r → Code (LocalCall.Service r × Wiring r)) (ext : E → UserOp r)
    (i : BoardId r) (s : Frame r ps) {body : Block r (arguments ps) E}
    (segment : ControlIR.Timed body) : Code (Frame r ps) := do
  let trace := segment.trace
  let finish := s.cursor + trace.cursor.lower.cycles.toNat
  -- A zero-time register transfer establishes TIM in its own prologue.
  -- Decide this before visiting either arm of a fork.
  let launches := trace.events.any fun (e,t) => match e with
    | .external op .. => (transfer i (ext op) matches .ok (.localService ..)) && (s.cursor : Int) + t.lower.cycles == 0
    | _ => false
  let initial := {s with cold := s.cold && !launches}
  let prior := s.calls.foldl (init := 0) fun n c =>
    if c.tick == 0 then max n (c.immediateOffset + c.service.abi.timing.release) else n
  let step := fun (free : Nat) (row : Block.ClockRow r (arguments ps) E)
      (acc : Frame r ps × Bool) => do
    let (event,t) := row
    let mut (frame,endsWithCall) := acc
    let mut next := free
    let tick := (s.cursor : Int) + t.lower.cycles
    unless 0 ≤ tick do throw "event precedes the region origin"
    match event with
    | .device (.ttl ch (.lit high)) =>
      frame ← frame.start
      frame := {frame with rows := frame.rows.push (.point tick (.edge ch high))}
    | .external op dt use =>
      endsWithCall := endsWithCall || tick + dt.cycles == finish
      match ← liftM (transfer i (ext op)) with
      | .projected .. =>
        frame ← frame.start
        frame := {frame with rows := frame.rows.push (.point tick (.external (ext op) dt use))}
      | .localService args =>
        let (service,claims) ← resolve frame op args
        let wiring ← liftM (frame.history.wiring.join claims)
        frame := {frame with history := {frame.history with wiring}}
        unless dt.cycles == service.abi.timing.duration do throw "wrong local CALL duration"
        unless use == service.abi.use do throw "wrong local CALL effects"
        if tick == 0 && service.abi.use.effects.any (fun e => e.resource matches .wire _) then
          throw "entry deadline missed"
        if tick > 0 then frame ← frame.start
        let call := BoundCall.mk tick.toNat (if tick == 0 then free else 0) service
        if tick == 0 then next := free + service.abi.timing.release
        let wires := service.abi.clobbers
        if !wires.isEmpty then
          frame := {frame with rows := frame.rows.push (.clobber (tick + dt.cycles) wires)}
        frame := {frame with calls := frame.calls.push call, cold := false}
    | .widthCall p range w gap =>
      nomatch ← liftM (Transport.selectWidth (Transport.framePort i) p range w gap)
    | .stamp _ => pure ()
    | _ => throw "unsupported entry effect or timing scope"
    return ((frame,endsWithCall),next)
  let ((frame,endsWithCall),_) ← issueOrder step segment.clock.order prior (initial,false)
  let mut frame := frame
  if finish > 0 then frame ← frame.start
  return {frame with cursor := finish
                     committed := !endsWithCall && (frame.committed || finish > s.cursor)}

section
variable {α : Type} {xs ys : List (Block.ClockRow r Γ E)}
    {x : Block.Occurrences xs} {y : Block.Occurrences ys}
    {step : Nat → Block.ClockRow r Γ E → α → Code (α × Nat)}
    {start stop : Driver} {s t : α} {free next : Nat}

/-- The same availability enters both siblings. The release for the
continuation is the maximum of both actual results, even in nested forks. -/
theorem issueOrder_fork
    (ok : (issueOrder step (.fork x y) free s).run start = .ok ((t,next),stop)) :
    ∃ a middle l h, (issueOrder step x free s).run start = .ok ((a,l),middle) ∧
      (issueOrder step y free a).run middle = .ok ((t,h),stop) ∧ next = max l h := by
  rw [issueOrder] at ok
  simp only [StateT.run,Bind.bind,StateT.bind] at ok
  obtain ⟨⟨⟨a,l⟩,middle⟩,left,ok⟩ := Block.bind_ok ok
  obtain ⟨⟨⟨_,h⟩,_⟩,right,ok⟩ := Block.bind_ok ok
  cases ok
  exact ⟨a,middle,l,h,left,right,rfl⟩

theorem issueOrder_seq
    (ok : (issueOrder step (.seq x y) free s).run start = .ok ((t,next),stop)) :
    ∃ a middle release, (issueOrder step x free s).run start = .ok ((a,release),middle) ∧
      (issueOrder step y release a).run middle = .ok ((t,next),stop) := by
  rw [issueOrder] at ok
  simp only [StateT.run,Bind.bind,StateT.bind] at ok
  obtain ⟨⟨⟨a,l⟩,middle⟩,left,right⟩ := Block.bind_ok ok
  exact ⟨a,middle,l,left,right⟩

end

theorem issueTimed_cursor {body : Block r (arguments ps) E} {s t : Frame r ps}
    {segment : ControlIR.Timed body} {start stop : Driver}
    (ok : (issueTimed resolve ext i s segment).run start = .ok (t,stop))
    (b : Template.Binding (arguments ps).schema) :
    t.cursor = s.cursor + (body.reference b 0 0).cursor.cycles.toNat := by
  rw [← segment.observations b]
  change t.cursor = s.cursor + (segment.trace.cursor.eval b).cycles.toNat
  rw [Time.eval_of_bounds_eq _ (Time.arguments_exact (ps := ps) _) b]
  unfold issueTimed at ok
  simp only [StateT.run,Bind.bind,StateT.bind] at ok
  obtain ⟨⟨⟨⟨a,c⟩,n⟩,d⟩,_,ok⟩ := Block.bind_ok ok
  split at ok <;> simp only [StateT.bind] at ok
  all_goals first | cases ok; rfl | obtain ⟨⟨_,_⟩,_,ok⟩ := Block.bind_ok ok; cases ok; rfl

/-- Load registers, release only selected pins, then issue the same
    drained burst as an ordinary load. Charge the bank selection before
    padding so the first falling edge is the first instruction at T. -/
private def commit (i : BoardId r) (s : Frame r ps)
    (writes : List (DA8Out r × Expr (arguments ps) .dac)) : Code (Frame r ps) := do
  let lanes := writes.map fun row => row.1.lane
  let start := (← get).pending.size
  let mut groups := #[]
  for bank in List.finRange 6 do
    let mask := DA8.ldacMask bank lanes
    if mask != 0 then
      let g : DA8.LatchGroup := ⟨bank,← variableReg mask.toNat⟩
      g.release
      groups := groups.push g
  let first :: rest := groups.toList | throw "empty DA8 commit"
  let setup ← costSince start
  let transfer ← burst i s writes.toArray
  let select := (← get).pending.size
  DA8.selectLatchBank first.bank
  let used := s.used + setup + transfer + (← costSince select)
  let latch ← match s.latch with
    | .reserve => pure (LatchSlot.reserved (← get).pending.size used)
    | _ => do
      discard (settle used s.cursor)
      pure .ordinary
  let edge := (← get).pending.size
  DA8.latch first rest
  return {s with
    latch, used := ← costSince edge, cursor := 0, committed := false
    spent := s.spent + s.cursor, elapsed := s.elapsed + s.cursor}

private def boundaryOf : Source.ExitDemand → TimeBoundary
  | .deadline => .deadline
  | .drain => .drain

/-- The validators can take different times. Both failures must enter the
shared handler with exactly the same occupancy relative to resume. -/
theorem selection_conflict_time (common ec mc : Nat) (fits : mc ≤ ec)
    (flag : Reg) (yes no target : Nat) :
    let test := RelocTerm.constBranch flag yes no
    common + mc + termCycles test false + (ec - mc) + termCycles (.jumpAbs target) true =
      common + ec + (termCycles test true + termCycles (.jumpAbs target) true) := by
  simp only [termCycles]
  omega

private structure Gate where
  accepted : Nat
  rejected : Nat
  cycles : Nat

private def validationGate (flag : Reg) (faultDelay : Nat) : Code Gate := do
  let site ← here
  let test := RelocTerm.skipIf flag site true
  finish test
  let rejected ← here
  pad faultDelay
  finish (.jumpAbs 0)
  let accepted ← here
  finish (.jumpAbs 0)
  return ⟨accepted,rejected,termCycles test true + termCycles (.jumpAbs 0) true⟩

/-- Split before the destructive TEV read. The relative branch spans
only the fixed edge validator and its two absolute jumps, never a user arm.
Only the two ways into the same conflict continuation need equal costs. -/
private def dispatchSelection (i : BoardId r) (s : Frame r ps) (src : Selection r)
    (edge message conflict : Frame r ps → Code Unit) : Code Unit := do
  let .flex _ := r.boards[i].kind | throw "awaitAny requires Flex"
  let pin := src.pin
  unless pin.board == i && pin.preload.isNone && !pin.flush && !pin.readTag do
    throw "awaitAny requires exclusive local GPIO event ownership"
  let .gpio n _ := pin.source | throw "awaitAny requires GPIO"
  let regs ← FlexSelect.arm n src.rising (← liftM (src.inbox.localTag i)) (← s.resolve src.generation)
  let split ← here
  let branch := RelocTerm.constBranch regs.flag (split+4) (split+1)
  let common := (← costSince 0) + termCycles branch true
  finish branch
  FlexSelect.validateEdge regs
  let ec ← costSince 0
  let eg ← validationGate regs.flag 0
  FlexSelect.validateMessage regs
  let mc ← costSince 0
  unless mc ≤ ec do throw "message validator exceeds conflict budget"
  let mg ← validationGate regs.flag (ec-mc)
  let edgeCost := common + ec + eg.cycles
  patch eg.accepted (← here)
  edge (s.resume edgeCost)
  let left ← here
  finish (.jumpAbs 0)
  patch mg.accepted (← here)
  copy regs.generation regs.received
  message (s.resume (common + mc + mg.cycles + (← costSince 0)))
  let right ← here
  finish (.jumpAbs 0)
  patch eg.rejected (← here)
  patch mg.rejected (← here)
  conflict (s.resume edgeCost)
  let exit ← mark
  patch left exit
  patch right exit

/-- Only sample reads and preparation may move with a periodic head.
No second observation, store, clock read or control effect may move. -/
private def terminalLatch : Block r Γ E → Option Bool
  | .seq a b => do
    let done ← terminalLatch a
    if done then none else terminalLatch b
  | .located _ a | .stage _ a => terminalLatch a
  | .emit (.memory (.load ..)) | .wait _ => some false
  | .emit (.commitDA8 _) => some true
  | _ => none

/-- Price both footer encodings from one layout. Only waits depend on
the choice. The branch displacement excludes the one-time entry shift. -/
private structure PeriodPlan where
  carry : Nat
  entryPad : List Instr
  edge : Nat
  before : List Instr
  after : List Instr

private def periodPlan (out : Frame r ps) (ticks : Nat) (form : LoopFooter) :
    Except String PeriodPlan := do
  match out.latch with
  | .reserved edge setup =>
    let tail := out.used + form.cycles
    let some gaps := Scheduling.Boundary.splitTerminal ticks out.elapsed setup tail
      | throw "entry deadline missed"
    let shift := Scheduling.Boundary.carry ticks out.elapsed tail
    return ⟨shift,← padding shift,edge,← padding gaps.before,← padding gaps.after⟩
  | .ordinary =>
    let some delay := TimeBoundary.deadline.plan ticks (out.elapsed + out.used) form.cycles
      | throw "entry deadline missed"
    return ⟨0,[],0,[],← padding delay⟩
  | .reserve => throw "missing terminal DA8 commitment"

private def countedFooter (head : Nat) (out : Frame r ps) (period : Option Duration)
    (exit : Source.ExitDemand) : Code (LoopFooter × Nat × Nat) := do
  let spent ← if period.isSome then pure 0 else do
    let f ← closeSpan out (boundaryOf exit)
    pure f.spent
  let state ← get
  let words := (state.blocks.extract head state.blocks.size).foldl
    (fun n b => n + b.wordCount) state.pending.size
  let some dt := period | do
    let form := if LoopFooter.fits words then LoopFooter.direct else .viaJump
    return (form,spent + form.cycles,0)
  let ticks := dt.cycles.toNat
  let direct ← liftM (periodPlan out ticks .direct)
  let (form,plan) ← if LoopFooter.fits (words + direct.before.length + direct.after.length)
    then pure (LoopFooter.direct,direct)
    else do pure (LoopFooter.viaJump,← liftM (periodPlan out ticks .viaJump))
  fillLoopGaps head plan.edge plan.entryPad plan.before plan.after
  return (form,ticks,plan.carry)

/-- Entry supplies its extra effects. A closed function body uses Empty.
    The same traversal owns control flow, pending bursts and deadlines. -/
private def emitter (resolve : Frame r ps → E → Transport.Registers r → Code (LocalCall.Service r × Wiring r)) (ext : E → UserOp r)
    (routes : Routes r) (i : BoardId r) :
    ControlIR.Emitter r (arguments ps) E (Frame r ps) where
  batch := fun chain s driver => ControlIR.runEpochs
    (fun t (frame,state) => (do
      let work := t.trace.cursor.lower != 0 || t.trace.events.any fun (e,_) =>
        !(e matches .stamp _)
      if !work then return frame
      let start ← if frame.pending.isEmpty then pure frame else issuePending i frame
      issueTimed resolve ext i start t : Code _).run state)
    (fun (frame,state) cut => (do
      let ready ← issuePending i {frame with cold := false}
      boundary i (← closeSpan ready .cut) cut : Code _).run state)
    id (fun _ _ tail => tail) chain (s,driver)
  enter := fun plan s =>
    -- Transparent prefixes keep the entry cold. A first await arms its
    -- own mask and restores TIM on wake, even in a listener loop. Mark the
    -- whole armed preparation here so it cannot clear a pending request.
    -- Other leaves must also flush adjacent loads before changing effects.
    let burst := if s.pending.isEmpty then pure s else issuePending i s
    match plan with
    | .monitor .. | .select .. => issuePending i {s with cold := false}
    | .seq .. | .stage .. | .located .. => pure s
    | .loop (kind := .forever) .. | .loop (kind := .counted 0) .. => issuePending i s
    | .par .. | .offset .. => burst
    | .event (e := e) =>
      match e with
      | .sync _ | .halt => issuePending i {s with cold := false}
      | .loadDA8 .. => if s.rows.isEmpty && s.calls.isEmpty then s.start else issuePending i s
      | .external op .. =>
        if (ext op) matches .invoke .. then burst
        else s.start >>= issuePending i
      | _ => s.start >>= issuePending i
    | _ => s.start >>= issuePending i
  flush := issuePending i
  leaf := fun region s => do
    match region with
    | .par .. | .offset .. =>
      issueTimed resolve ext i s (← liftM (ControlIR.timed region))
    | .emit (.commitDA8 writes) => commit i s writes
    | .emit (.loadDA8 ch data) => pure {s with pending := s.pending.push (ch,data)}
    | .emit (.external op dt _) => do
      if let .word word := ext op then
        unless dt == 0 do throw "unexpected local effect duration"
        localOp i s word
      else issueTimed resolve ext i s (← liftM (ControlIR.timed region))
    | .emit (.memory op) => memoryOp s i op
    | .emit (.receive box half id) => do
      let tag ← liftM (box.localTag i)
      let s ← reachCursor s
      let start := (← get).pending.size
      let reg ← slot
      scratch reg (← variableReg (Storage.scratchWord tag half).val)
      s.charge (← costSince start) (some (id.key,reg))
    | .emit (.publish sender box hi lo) => do
      unless sender == i do throw "remote message sender"
      let (dst,tag) ← liftM (box.destination routes sender)
      let s ← reachCursor s
      let start := (← get).pending.size
      send (← variableReg dst) (← variableReg tag.val) (← operand s hi) (← operand s lo)
      s.charge (← costSince start)
    | .emit (.device (.sample board _ serial)) => do
      let id : ResultId .word := ⟨board.val,serial⟩
      let f ← closeSpan s .deadline
      let reg ← slot
      readCSR reg ttlAddr
      return {f with results := ← liftM (f.results.bind id.key reg), used := 2, elapsed := s.elapsed + max s.cursor s.used}
    | .emit (.sync cut) => do
      boundary i (← closeSpan s .cut) cut
    | .emit .halt => do
      let next ← closeSpan s .drain
      emit [lowRsm 0]
      finish .haltHold
      return next
    | _ => throw "unsupported entry effect or timing scope"
  monitor := fun box body bodyCode s => do
    unless safePreparation ext body do throw "invalid armed preparation"
    let f ← closeSpan s .drain
    let out ← withMonitor (← liftM (box.localTag i)) (bodyCode f)
    return (out.closed .cut 0).resume (← costSince 0)
  select := fun src aCode bCode cCode s after => do
    let start ← closeSpan s .cut
    dispatchSelection i start src
      (fun f => do discard (closeSpan (← aCode f) (boundaryOf after)))
      (fun f => do discard (closeSpan (← bCode f) (boundaryOf after)))
      (fun f => do discard (closeSpan (← cCode f) (boundaryOf after)))
    return start
  branch := fun policy test a b aCode bCode s after => do
    if policy == .fixed && !(linear ext a && linear ext b) then throw "fixed arms require linear operations"
    let t ← liftM ((Block.choice policy test a b).controlSummary (checkEffect ∘ ext))
    let start ← closeSpan s .deadline
    let flag ← slot
    predicate start test flag
    let arm (enter : Nat) :=
      let prefixCost := (if s.cursor == 0 then s.used else 0) + 2 + enter
      {start with used := if policy == .fixed then prefixCost else 0}
    let close (exitCost : Nat) (f : Frame r ps) : Code (Wiring r) := do
      if policy == .fixed then
        let .fixed budget := t.time | throw "invalid fixed join"
        closeAt f budget exitCost
      else discard (closeSpan f (boundaryOf after))
      return f.history.wiring
    let (left,right) ← Assembly.choose .padded flag
      (fun enter cost => do close cost (← aCode (arm enter)))
      (fun enter cost => do close cost (← bCode (arm enter)))
    let wiring ← liftM (left.join right)
    let start := {start with history := {start.history with wiring}}
    if let .fixed ticks := t.time then
      return {start with spent := s.spent + s.cursor + ticks}
    return start
  iterate := fun kind period _ body prepareCode bodyCode s req => do
    if kind == .counted 0 then return s
    let exit := req.bodyExit
    let start ← closeSpan s (boundaryOf req.entry)
    match kind with
    | .indexed ⟨_,_,n⟩ | .counted n =>
      unless n < 2^32 do throw "iteration count exceeds word"
      let before := (← get).pending.size
      let count ← variableReg n
      let setup ← costSince before
      let flag ← slot
      -- The induction body has its own time origin and the same pins.
      let mut inner := {start with spent := 0, history := {start.history with latest := {}}}
      if let .indexed c := kind then
        unless c.owner == i do throw "remote induction variable"
        inner := {inner with counters := (c,count) :: inner.counters}
      if period.isSome && !linear ext body then throw "periodic control needs a linear body"
      let latch := if period.isSome && terminalLatch body == some true then
        LatchSlot.reserve else .ordinary
      let head ← mark
      let out ← bodyCode {inner with latch}
      let (form,iteration,carry) ← countedFooter head out period exit
      emit (form.update count flag)
      let site ← here
      finish (form.test flag head site)
      finish (form.back head site)
      emit form.exitPad
      return {start with
        spent := start.spent + Scheduling.Boundary.loopRelease n setup iteration 0,
        history := {start.history with wiring := out.history.wiring}
        used := carry, counterSetup := setup}
    | .whileTrue test =>
      let flag ← slot
      let out ← loopWhileWith (do
        let header ← closeSpan (← prepareCode start) .deadline
        predicate header test flag
        return (flag,header)) fun header => do
          -- The header dominates this iteration. Keep its bindings
          -- private to the loop and start the body on its own clock.
          let frame := {start with
            locals := header.locals, results := header.results
            history := {start.history with wiring := header.history.wiring}}
          closeSpan (← bodyCode frame) (boundaryOf exit)
      return {start with history := {start.history with wiring := out.history.wiring}}
    | .forever =>
      let (_,_,out) ← repeatBody do
        closeSpan (← bodyCode start) (boundaryOf exit)
      return {start with history := {start.history with wiring := out.history.wiring}}

def emitRegion (resolve : Frame r ps → E → Transport.Registers r → Code (LocalCall.Service r × Wiring r)) (ext : E → UserOp r)
    (routes : Routes r) (i : BoardId r)
    {region : Block r (arguments ps) E}
    (plan : ControlIR.FramePlan region) : ControlIR.Child (Frame r ps) :=
  (emitter resolve ext routes i).assemble plan

end CatSeq.Entry
