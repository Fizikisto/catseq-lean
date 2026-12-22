import Scheduling.Dialect.Boundary
import RTMQ.Dialect.Program.Control
import RTMQ.Dialect.Func.RTFunc
import RTMQ.Linking.Linker
import RTMQ.Conversion.ScheduleToMachine.Wait

namespace RTMQ.Lowering.Barrier
open RTMQ.Spec RTMQ.IR

def receivers (fab : BroadcastPlan r) :=
  (List.finRange r.boards.size).filterMap fun i =>
    if h : i = fab.master then none else some (i,fab.route i h)

private def frmField (slot : Reg) (v : Word) :=
  Instr.sfs frmAddr (.direct slot) :: writeWord frmAddr v

def sendRt (destination : Word) (tag : Fin 8192) (msg : Broadcast) : List Instr :=
  frmField 3 destination ++ frmField 2 (0x100000 + BitVec.ofNat 32 tag.val) ++
  frmField 1 0 ++ [.sfs frmAddr (.direct 0),
    match msg with
    | .wake => .amk frmAddr (.reg 1) (.imm 0) .next
    | .decision => .amk frmAddr (.reg 1) (.reg condReg) .next]

private def pulse (pin : Fin 32) : List Instr :=
  let (bit,pos) := bitFields pin.val
  let mask : AmkMask := .xp bit pos
  [.amk ttlAddr mask (.reg 1) .next,.amk ttlAddr mask (.reg 0) .next]

def arm (tag : Nat) : SyncLink → List Instr
  | .ttlTrigger => [lowRsm 0x80]
  | .rtlink => monitorWords (BitVec.ofNat 20 tag)

def postWake (tag : Nat) : Broadcast → List Instr
  | .wake => [runningRsm]
  | .decision => [.sfs scpAddr (.direct 0),.clo scpAddr (BitVec.ofNat 20 (2*tag+1)) .pause,
      .nop .next,.csr condReg scpAddr,runningRsm]

private def postCycles (msg : Broadcast) := linearBodyCycles (postWake 0 msg)

/-- All times are relative to entry into this barrier. The launch envelope
    and path delays belong to the calibrated route. -/
def ValidBarrierRoute (route : BarrierRoute) (phase : BarrierPhase) (msg : Broadcast)
    (park send : Nat) :=
  (route.link == .rtlink || msg == .wake) &&
  (route.link != .rtlink || route.receiverLag + park ≤ route.budget.limit phase) &&
  route.receiverLag + park + holdArmCycles ≤ route.senderLead + send + route.transit

theorem armedByArrival (valid : ValidBarrierRoute route phase msg park send)
    (receiver : receiverStart ≤ base + route.receiverLag)
    (sender : base + route.senderLead ≤ senderStart) :
    receiverStart + park + holdArmCycles ≤ senderStart + send + route.transit := by
  have bound := (Bool.and_eq_true_iff.mp valid).2
  simp only [decide_eq_true_eq] at bound
  omega

private def supportsGpio : BoardKind → Bool
  | .master => true
  | _ => false

def triggerWords (cfg : TriggerConfig) : Except String (List Instr × List Instr) := do
  let preload := cfg.preload.elim [] fun v => writeWord ttsAddr (v.zeroExtend 32)
  let flush := if cfg.flush then [Instr.clo tevAddr 0 .next] else []
  unless !cfg.readTag || cfg.source == .gpio do throw "tag read requires a GPIO trigger"
  return (flush ++ preload ++ [lowRsm cfg.source.mask],
    (if cfg.readTag then [Instr.csr 20 ttsAddr,.csr 21 tevAddr] else []) ++ [runningRsm])

def delay (deadline used : Nat) : Except String (List Instr) := do
  let some n := Scheduling.TimeBoundary.deadline.plan deadline used 0
    | throw "barrier release exceeds aligned epoch"
  unless n ≤ 2^32 do throw "barrier wait exceeds timer range"
  return Gap.emit .minWords n

private structure Alignment where
  sender : List Instr
  sendTime : SyncLink → Nat
  ready : BarrierRoute → Nat
  epoch : Nat

private def align (routes : List (BoardId r × BarrierRoute)) (destination : Word)
    (tag : Fin 8192) (pulsePin : Fin 32) (msg : Broadcast) (terminal : Bool) : Alignment :=
  let rt := routes.any fun (_,route) => route.link == .rtlink
  let ttl := routes.any fun (_,route) => route.link == .ttlTrigger
  let frame := if rt then sendRt destination tag msg else []
  let sender := frame ++ (if ttl then pulse pulsePin else [])
  let sendTime := fun link => if link == .rtlink then frame.length-1 else frame.length
  let ready := fun (route : BarrierRoute) =>
    sendTime route.link + route.transit + route.release + postCycles msg
  let skew (id : BoardId r) := if terminal then 0 else r.boards[id].trigSkew
  let epoch := routes.foldl (fun t (id,route) => max t (ready route-skew id))
    sender.length
  ⟨sender,sendTime,ready,epoch⟩

/-- Common reference relative to barrier entry, excluding RSM restoration.
The no-broadcast singleton enters at its own clock, without skew padding. -/
abbrev WakeClock := Except String Int

private def synchronized (routes : List (BoardId r × BarrierRoute)) (destination : Word)
    (tag : Fin 8192) (pin : Fin 32) : WakeClock := do
  unless routes.all (fun (_,route) => route.link == .rtlink) do
    throw "startAfter requires calibrated RTLink receivers"
  return (align routes destination tag pin .wake false).epoch

def denseClock (fab : BroadcastPlan r) : WakeClock :=
  synchronized (receivers fab) fab.destination fab.tag fab.pulsePin

def domainClock : SyncFabric r → WakeClock
  | .single i => .ok (-(r.boards[i].trigSkew : Int))
  | .coordinated b => synchronized b.receivers (BitVec.ofNat 32 b.destination.val) b.tag b.pulsePin

/-- The same admission for a point or the exact lower bound of an affine
edge-to-entry budget. Never clamp a negative residual to zero. -/
def startCost (clock : WakeClock) (cfg : TriggerConfig) (d : TriggerDeadline) :
    Except String { cost : Int // cost ≤ d.available } := do
  if cfg.source == .gpio then throw "startAfter needs a dedicated trigger edge"
  let (_,after) ← triggerWords cfg
  let cost := (d.release : Int) + linearBodyCycles after + (← clock)
  if ok : cost ≤ d.available then return ⟨cost,ok⟩
  throw s!"startAfter too early by {cost - d.available} ticks (wake and barrier {cost}, available after preparation {d.available})"

/-- Preserve the actual dispatch tick. Put slack at the end of the
aligned release, including on receivers. A singleton has no release block. -/
def startBlocks (clock : WakeClock) (cfg : TriggerConfig)
    (blocks : Except String (Array LinkBlock)) : Except String (Array LinkBlock) := do
  let bs ← blocks
  let some d := cfg.deadline | return bs
  let cost ← startCost clock cfg d
  let pad ← delay (d.available - cost.val).toNat 0
  if bs.isEmpty then return #[⟨pad,.fallthrough 1⟩]
  return bs.modify (bs.size-1) fun b => {b with body := b.body ++ pad}

theorem start_exact {cfg : TriggerConfig} {clock : WakeClock} {d : TriggerDeadline}
    {cost} (_ : startCost clock cfg d = .ok cost) :
    cost.val + ((d.available - cost.val).toNat : Int) = d.available := by
  have := cost.property
  omega

/-- Local block IDs start at zero. The last fallthrough names the continuation. -/
private def emitFor (master : BoardId r) (routes : List (BoardId r × BarrierRoute))
    (destination : Word) (tag : Fin 8192) (pulsePin : Fin 32) (i : BoardId r)
    (phase : BarrierPhase) (msg : Broadcast) (terminal : Bool) :
    Except String (Array LinkBlock) := do
  let plan := align routes destination tag pulsePin msg terminal
  let skew (id : BoardId r) := if terminal then 0 else r.boards[id].trigSkew
  if i = master then
    return #[⟨plan.sender,.fallthrough 1⟩,⟨← delay (plan.epoch+skew i) plan.sender.length,.fallthrough 2⟩]
  else
    let some route := routes.lookup i | throw "inactive barrier receiver"
    let setup := arm tag.val route.link
    unless ValidBarrierRoute route phase msg setup.length (plan.sendTime route.link) do throw "invalid barrier route budget"
    if route.link == .ttlTrigger then
      unless supportsGpio r.boards[i].kind do throw "board does not support GPIO trigger"
    return #[⟨setup,.barrierHold 1⟩,⟨postWake tag.val msg,.fallthrough 2⟩,
      ⟨← delay (plan.epoch+skew i) (plan.ready route),.fallthrough 3⟩]

/-- Terminal fragments with no post-wake receiver padding. -/
inductive Terminal : Except String (Array LinkBlock) → List Instr → Prop where
  | none : Terminal (.ok #[]) []
  | send (xs ys : List Instr) (x : bodyAllowed xs) (y : bodyAllowed ys) :
      Terminal (.ok #[⟨xs,.fallthrough 1⟩,⟨ys,.fallthrough 2⟩]) (xs ++ ys)
  | receive (xs ys : List Instr) (x : bodyAllowed xs) (y : bodyAllowed ys) :
      Terminal (.ok #[⟨xs,.barrierHold 1⟩,⟨ys,.fallthrough 2⟩,⟨[],.fallthrough 3⟩])
        (xs ++ [.nop .hold] ++ ys)

def fragment (fab : BroadcastPlan r) (i : BoardId r) (phase : BarrierPhase) (msg : Broadcast)
    (terminal := false) : Except String (Array LinkBlock) :=
  emitFor fab.master (receivers fab) fab.destination fab.tag fab.pulsePin i phase msg terminal

theorem terminalSolo (fab : BroadcastPlan r) (solo : receivers fab = []) :
    fragment fab fab.master .steady .wake true =
      .ok #[⟨[],.fallthrough 1⟩,⟨[],.fallthrough 2⟩] := by
  unfold fragment
  rw [solo]
  simp only [emitFor,↓reduceIte]
  rfl'

def domain (fab : SyncFabric r) (i : BoardId r) (phase : BarrierPhase) (msg : Broadcast)
    (terminal := false) : Except String (Array LinkBlock) := do
  match fab with
  | .single board =>
    unless board == i do throw "inactive barrier participant"
    return #[]
  | .coordinated bus =>
    emitFor bus.master bus.receivers (BitVec.ofNat 32 bus.destination.val)
      bus.tag bus.pulsePin i phase msg terminal

/-- Equal elapsed durations preserve the entry skew at the drain.
Charge the receiver's positive lag against the steady parking budget. -/
def drainRoute (leader member : BoardId r) (route : BarrierRoute) : BarrierRoute :=
  {route with receiverLag := max route.receiverLag (r.boards[member].trigSkew - r.boards[leader].trigSkew)}

theorem drain_armed {leader member : BoardId r} {route : BarrierRoute}
    (ok : ValidBarrierRoute (drainRoute leader member route) .steady .wake park send)
    (entry : worker + r.boards[leader].trigSkew = master + r.boards[member].trigSkew)
    (earliest : master + elapsed + route.senderLead ≤ sender) :
    worker + elapsed + park + holdArmCycles ≤ sender + send + route.transit := by
  apply armedByArrival ok (base := master + elapsed) _ earliest
  simp only [drainRoute]
  omega

def drained (fab : SyncFabric r) : SyncFabric r :=
  match fab with
  | .single i => .single i
  | .coordinated bus =>
    .coordinated {bus with
      receivers := bus.receivers.map fun (i,q) => (i,drainRoute bus.master i q)
      nonempty := by simpa using bus.nonempty
      unique := by simpa [List.map_map,Function.comp_def] using bus.unique
      supported := by
        rw [List.all_map]
        exact bus.supported}

theorem single_empty (i : BoardId r) (phase : BarrierPhase) (msg : Broadcast) (terminal : Bool) :
    domain (.single i) i phase msg terminal = .ok #[] := by
  simp [domain, pure, Except.pure]


/-- Applied to the actual selected receiver, independent of the other
routes or of a later replay. The two budgets enter through phase. -/
structure Admission (route : BarrierRoute) (phase : BarrierPhase) (msg : Broadcast) : Prop where
  valid : ValidBarrierRoute route phase msg 4 10
  budget : route.receiverLag + 4 ≤ route.budget.limit phase
  armed : ∀ {base receiver sender : Nat}, receiver ≤ base + route.receiverLag →
    base + route.senderLead ≤ sender → receiver + 6 ≤ sender + 10 + route.transit

private theorem admitted {r : Rig} {master i : BoardId r} {routes : List (BoardId r × BarrierRoute)}
    {dest : Word} {tag : Fin 8192} {pin : Fin 32} {phase msg terminal blocks route}
    (compiled : emitFor master routes dest tag pin i phase msg terminal = .ok blocks)
    (worker : i ≠ master) (active : routes.lookup i = some route) (rt : route.link = .rtlink) :
    Admission route phase msg := by
  obtain ⟨l,t,eq,_⟩ := List.lookup_eq_some_iff.mp active
  have present : routes.any (fun (_,q) => q.link == .rtlink) = true :=
    List.any_eq_true.mpr ⟨(i,route),by simp [eq],by simp [rt]⟩
  have good : ValidBarrierRoute route phase msg 4 10 = true := by
    by_cases h : ValidBarrierRoute route phase msg 4 10 = true
    · exact h
    · have count : (sendRt dest tag msg).length - 1 = 10 := by cases msg <;> rfl
      have size : (arm tag.val .rtlink).length = 4 := rfl
      simp [emitFor,align,worker,active,rt,present,count,size,h] at compiled
      contradiction
  refine ⟨good,?_,fun h g => armedByArrival good h g⟩
  simpa [rt] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2

theorem domain_admitted {bus : CoordinatedFabric r} {i : BoardId r} {phase msg terminal blocks route}
    (compiled : domain (.coordinated bus) i phase msg terminal = .ok blocks)
    (worker : i ≠ bus.master) (active : bus.receivers.lookup i = some route)
    (rt : route.link = .rtlink) : Admission route phase msg :=
  admitted (dest := BitVec.ofNat 32 bus.destination.val) (tag := bus.tag) (pin := bus.pulsePin)
    (terminal := terminal) compiled worker active rt

theorem fragment_admitted {fab : BroadcastPlan r} {i : BoardId r} {phase msg terminal blocks route}
    (compiled : fragment fab i phase msg terminal = .ok blocks)
    (worker : i ≠ fab.master) (active : (receivers fab).lookup i = some route)
    (rt : route.link = .rtlink) : Admission route phase msg :=
  admitted (dest := fab.destination) (tag := fab.tag) (pin := fab.pulsePin)
    (terminal := terminal) compiled worker active rt

end RTMQ.Lowering.Barrier
