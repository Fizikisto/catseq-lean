import Pipeline.RTMQ.Onboard
import RTMQ.Replay.ImageReplay
import RTMQ.Checker.BoardState
import RTMQ.Conversion.ProgramToMachine.ProgramCFG

/-! Offline transport. The exclusive supervisor owns session identity,
    complete readback and release. Only the linked Master broadcasts a wake. -/
open CatSeq
namespace Pipeline.RTMQ.Onboard.Replay
open Template RTMQ.IR RTMQ.Spec RTMQ.Lowering RTMQ.Controller.Onboard
open ImageReplay (Machine)

variable {r : Rig} {s : Schema} {inst : Installation r s} {k : BoardKind}

abbrev Fleet (r : Rig) := (i : BoardId r) → Machine r.boards[i].kind

private def put (xs : Fleet r) (i : BoardId r) (x : Machine r.boards[i].kind) : Fleet r :=
  fun j => if h : i = j then h ▸ x else xs j

private def fetch (im : Image s) (u : Machine k) : Except String (Machine k) := do
  let some v := fetchStep im.words u
    | throw s!"rejected at PC {u.pc} tick {u.wallClock} instruction {repr im.words[u.pc]?}"
  return v

private def untilHold (im : Image s) (initial : Machine k) : Except String (Machine k) := do
  let mut u := initial
  for _ in [:im.words.size+1] do
    if u.holdAt.isSome then return u
    u ← fetch im u
  throw "preparation exhausted image"

private def wake (u : Machine k) (t : Nat) : Except String (Machine k) := do
  let some v := resumeAt u t | throw s!"invalid wake at {t} for PC {u.pc}"
  return v

private def readback (u : Machine k) (offset n : Nat) :=
  (List.range n).map fun j => u.tcsMem.getD (fixedGprLimit+offset+j) 0

private def checkPark (inv : IdleBoard) (u : Machine k) : Except String Unit := do
  unless u.pc == 2 && u.stk == 0 && u.rsm == 0 && u.holdAt.isSome &&
      u.ext.deadline.isNone && !u.pendingResume && !u.resumeMisaligned && u.toCoreState.excClean &&
      u.chiStaged.isNone && u.gloStaged.isNone do throw "not at loading hold"
  inv.audit k u

private def load (u : Machine k) (tick : Nat) (j : Nat) (lo hi : Word) :
    Except String (Machine k) := do
  let some a := decode lo | throw "invalid PL0"
  let some b := decode hi | throw "invalid PL1"
  unless u.stk == 0 && u.holdAt.isSome && u.pc == 2 &&
      (a matches .glo _ _) && (b matches .ghi _ _) && (lo.extractLsb' 24 8) == window j &&
      (hi.extractLsb' 24 8) == window j do throw "incorrect register destination or order"
  let some v := injectRemoteInstr u tick a | throw "GLO deposit failed"
  let some w := injectRemoteInstr v (tick+1) b | throw "GHI deposit failed"
  return w

/-- Deliver one ordered addressed vector from the Master's FRM trace.
    The caller supplies exactly one recipient's drained frames. -/
def receive (parked : Machine k) (address : Fin 65536) (transit : Nat)
    (xs : List Word) (frames : List (Nat × Frame)) : Except String (Machine k) := do
  unless frames.length == xs.length && xs.length ≤ RTMQ.RegisterWindow.driverWidth do
    throw "wrong projection length"
  let mut u := parked
  for ((tick,frame),j) in frames.zipIdx do
    unless frame[3].toNat == address.val && frame[2] == 0x400000 do
      throw "unexpected instruction route"
    u ← load u (tick+transit) j frame[1] frame[0]
  unless readback u 0 xs.length == xs do throw "received stale or incorrect words"
  return u

private def payload (shot : Shot inst) (n : Nat) (i : BoardId r) : Except String (List Word) := do
  let values := ((← inst.image i).plan.payload shot.binding)
  return values ++ header shot.ticket n i.val values.length

private def prepare (shot : Shot inst) (n : Nat) (parked : Fleet r) :
    Except String (Fleet r × List Receipt) := do
  let fab := inst.fabric
  let master := fab.leader
  let all := (← fab.members.mapM (payload shot n)).flatten
  let start := fab.members.foldl (fun t i => max t (parked i).wallClock) 0 + holdArmCycles
  let mut m := parked master
  for (v,j) in all.zipIdx do
    let (a,b) := loadPair (window j) v
    m ← load m (start+2*j) j (encode a) (encode b)
  unless readback m 0 all.length == all do throw "Master ingress mismatch"
  let sent := m.ext.sent.length
  m ← untilHold (← inst.image master) (← wake m (m.wallClock+2))
  let frames := (m.ext.sent.take (m.ext.sent.length-sent)).reverse
  let mut states := put parked master m
  let mut remaining := frames
  for i in fab.members do
    if i != master then
      let .coordinated bus := fab | throw "unexpected receiver"
      let some route := bus.receivers.lookup i | throw "missing receiver"
      let xs ← payload shot n i
      let u ← receive (states i) (inst.addresses.resolve i).node.castSucc route.transit xs
        (remaining.take xs.length)
      remaining := remaining.drop xs.length
      states := put states i (← untilHold (← inst.image i) (← wake u (u.wallClock+2)))
  unless remaining.isEmpty do throw "extra delivery"
  let mut reports := #[]
  for i in fab.members do
    let im ← inst.image i
    let u := states i
    let v ← untilHold im (← wake u (u.wallClock+holdArmCycles))
    unless v.pc == im.ready && v.stk.toNat == slotBase && v.rsm == 4 &&
        v.ext.deadline.isNone && !v.pendingResume && !v.resumeMisaligned && v.toCoreState.excClean do
      throw s!"board {i.val}: not ready"
    let p := im.plan
    let live := p.inputs.size+p.timers.size
    let some slot := readyValues v.toCoreState live | throw "operand not ready"
    reports := reports.push (⟨shot.ticket,n,i.val,readback v 0 p.inputs.size,slot⟩ : Receipt)
    states := put states i v
  return (states,reports.toList)

structure Segment where
  start : Nat
  elapsed : Nat
  events : Array ImageReplay.Event
  deriving BEq, Repr

structure Trace extends Segment where
  later : Array Segment := #[]
  wakes : List (Nat × Frame) := []
  deriving BEq, Repr

def Trace.epochs (t : Trace) := #[t.toSegment] ++ t.later

/-- Absolute machine-clock inputs supplied by the environment, in cut order.
The payload is mailbox data, never a new parameter vector. -/
inductive Arrival where
  | trigger (tick : Nat) (aux : BitVec 2) (release : Nat := 0)
  | message (tick : Nat) (tag : BitVec 20) (hi lo : Word) (release : Nat := 0)

private def accept (v : Machine k) : Arrival → Option (Machine k)
  | .message t tag hi lo d => receiveData v t tag hi lo d
  | .trigger t aux d => by
    cases k with
    | master => exact triggerGpioWakeup v t aux d
    | _ => exact none

private def windows (b : Binding s) (expected : Option (Duration × Nat)) :
    Source.Epochs r (Source.Island r s) → Except String (List (Duration × Duration × Option (Duration × Nat)))
  | .last a => pure [(a.origin.eval b,(a.origin + a.finish).eval b,expected)]
  | .sync a cut xs => do
    let offset ← match cut with
      | .trigger pin start => start.resolve s pin.release
      | _ => pure none
    let tail ← windows b (offset.map fun (d,k) => (d.eval b,k)) xs
    return (a.origin.eval b,(a.origin + a.finish).eval b,expected) :: tail

/-- Follow the linked image through every cut. Only fetches between
linked entry and drain PCs contribute to the respective local trace. -/
private def execute (shot : Shot inst) (i : BoardId r) (u : Machine r.boards[i].kind)
    (tick : Nat) (dispatch : List (Nat × Frame)) (arrivals : List Arrival) :
    Except String (Machine r.boards[i].kind × Trace) := do
  let im ← inst.image i
  let mut v ← wake u tick
  let mut frames := dispatch
  let mut inputs := arrivals
  let mut timerUses := im.arms.toList
  let mut segments := #[]
  let mut start := im.start
  let spans ← windows shot.binding none inst.schedule.epochs
  unless spans.length == im.cuts.size+1 do throw "cut count mismatch"
  for ((origin,duration,expected),(stop,nextStart)) in spans.zip (im.cuts.toList ++ [(im.finish,0)]) do
    let mut target := none
    for _ in [:im.words.size+1] do
      if v.holdAt.isSome then
        if i == inst.fabric.leader then
          let input :: rest := inputs | throw "missing external input"
          if let some (offset,latency) := expected then
            let .trigger edge _ d := input | throw "expected calibrated trigger"
            unless latency == d do throw "trigger release differs from calibration"
            target := some ((edge : Int) + offset.cycles + r.boards[i].trigSkew)
          let some w := accept v input | throw "invalid external input"
          v := w
          inputs := rest
        else
          let msg :: rest := frames | throw "missing wake"
          let .coordinated bus := inst.fabric | throw "unexpected delivery"
          let some route := bus.receivers.lookup i | throw "missing receiver"
          let some w := ProgramCFG.deliverFrame bus.tag (BitVec.ofNat 32 bus.destination.val)
              route msg v | throw "barrier delivery failed"
          v := w
          frames := rest
        unless v.holdAt.isNone && !v.pendingResume && !v.resumeMisaligned && v.toCoreState.excClean do
          throw "unmatched or early event"
      if v.pc == start then break
      if let some use := timerUses.head? then
        if use.pc == v.pc then
          unless readTcs v.toCoreState (window use.use.slot) == some (use.use.timer.result shot.binding) &&
              v.ext.deadline.isNone && v.rsm == 4 && !v.pendingResume do
            throw "invalid trigger alignment timer"
          timerUses := timerUses.tail
      v ← fetch im v
    unless v.pc == start && v.rsm == 4 && v.ext.deadline.isNone do throw "invalid epoch entry"
    unless readyValues v.toCoreState (im.plan.inputs.size+im.plan.timers.size) ==
        some (im.plan.values shot.binding) do throw "changed operand after wake"
    let t := v.wallClock
    if i == inst.fabric.leader && expected.isSome then
      unless target == some ((t : Int) + origin.cycles) do throw "missed trigger-relative origin"
    let mut out := #[]
    for _ in [:im.words.size+1] do
      if v.pc == stop then break
      let some op := im.words[v.pc]?.bind decode | throw "invalid timed instruction"
      if let some use := timerUses.head? then
        if use.pc == v.pc then
          let arm := use.use
          let base := (t : Int) + origin.cycles
          unless (v.wallClock : Int) == base + (arm.arm.eval shot.binding).cycles &&
              readTcs v.toCoreState (window arm.slot) == some (arm.timer.result shot.binding) &&
              v.ext.deadline.isNone && v.rsm == 4 && !v.pendingResume do
            throw "invalid dynamic timer entry"
          timerUses := timerUses.tail
      let next ← fetch im v
      let events ← ImageReplay.outputs v.wallClock v.toCoreState op _ next.ext.board
      out := out ++ events.map fun e => {e with cycle := e.cycle-t}
      v := next
    unless v.pc == stop && v.holdAt.isNone && v.ext.deadline.isNone && v.rsm == 4 &&
        !v.pendingResume && !v.resumeMisaligned && v.toCoreState.excClean &&
        v.chiStaged.isNone && v.gloStaged.isNone &&
        (v.wallClock : Int) == t + duration.cycles do throw "epoch drain mismatch"
    segments := segments.push (⟨t,v.wallClock-t,out⟩ : Segment)
    start := nextStart
  unless frames.isEmpty && inputs.isEmpty && timerUses.isEmpty do throw "unused frame, event or timer"
  let some first := segments[0]? | throw "no payload"
  let parked ← untilHold im v
  let wakes := (parked.ext.sent.take (parked.ext.sent.length-u.ext.sent.length)).reverse
  let count := if i == inst.fabric.leader && inst.fabric.members.length > 1 then spans.length else 0
  unless wakes.length == count do throw "unexpected wake count"
  return (parked,⟨first,segments.extract 1 segments.size,wakes⟩)

structure Runtime (inst : Installation r s) where
  private mk ::
  session : Session
  idle : IdleInvariant r
  phase : RTMQ.Controller.Onboard.Phase
  fleet : Fleet r

def install (image : Installation r s) (key : Session) (idle : IdleInvariant r)
    (entry : Fleet r) : Except String (Runtime image) := do
  unless key.installation == image.identity do throw "incorrect installation identity"
  let mut fleet := entry
  for i in image.fabric.members do
    unless (entry i).pc == 0 && (entry i).holdAt.isNone do throw "invalid installation entry"
    let u ← untilHold (← image.image i) (entry i)
    checkPark (idle.board i) u
    fleet := put fleet i u
  return ⟨key,idle,.idle 0,fleet⟩

private def once (rt : Runtime inst) (shot : Shot inst) (n : Nat) (stop : Bool)
    (budget : Option Nat) (arrivals : List Arrival) :
    Except String (Runtime inst × Array Trace) := do
  let (armed,acks) ← prepare shot n rt.fleet
  let fab := inst.fabric
  let master := fab.leader
  let now := fab.members.foldl (fun t i => max t (armed i).wallClock) 0 + holdArmCycles
  let begin := fab.members.foldl (fun t i => max t (rt.fleet i).wallClock) 0
  if budget.any (now-begin > ·) then throw "preparation missed release budget"
  let phase := step rt.session rt.phase (.commit acks)
  unless phase = .running shot.request n do throw "uncommitted or mismatched snapshot"
  let (m,trace) ← execute shot master (armed master) now [] arrivals
  let mut states := put armed master m
  let mut traces := #[]
  let mut completed := #[]
  for i in fab.members do
    let (v,obs) ← if h : i = master then pure (h.symm ▸ m,trace)
      else do
        execute shot i (armed i) now trace.wakes []
    for (a,b) in obs.epochs.zip trace.epochs do
      unless a.start + r.boards[master].trigSkew == b.start + r.boards[i].trigSkew do
        throw "incoherent payload entry"
    checkPark (rt.idle.board i) v
    let p := (← inst.image i).plan
    let envelope ← payload shot n i
    unless readback v 0 envelope.length == envelope do throw "envelope changed"
    completed := completed.push (⟨shot.ticket,n,i.val,readback v 0 p.inputs.size,
      readback v slotBase (p.inputs.size+p.timers.size)⟩ : Receipt)
    traces := traces.push obs
    states := put states i v
  let next := step rt.session phase (.complete completed.toList stop)
  if next = .blocked then throw "completion mismatch"
  return ({rt with phase := next, fleet := states},traces)

/-- Sequential transport owner. Thread the returned runtime even on error.
    A failed exchange cannot be retried in the same session. -/
def submit (rt : Runtime inst) (ticket : Ticket) (args : List (String × Template.Value))
    (stopAfter : Option Nat := none) (budget : Option Nat := none)
    (arrivals : Nat → List Arrival := fun _ => []) :
    Runtime inst × Except String (Shot inst × Array (Array Trace)) := Id.run do
  let failed := fun e => ({rt with phase := Phase.blocked}, Except.error e)
  let shot ← match inst.bind ticket args with
    | .error e => return failed e
    | .ok shot => pure shot
  let phase := step rt.session rt.phase (.prepare shot.request)
  unless phase = .loading shot.request 0 do return failed "invalid preparation"
  let mut current := {rt with phase}
  let mut traces := #[]
  for n in [:ticket.count] do
    let stop := stopAfter == some (n+1)
    match once current shot n stop budget (arrivals n) with
    | .error e => return failed e
    | .ok (next,obs) =>
      current := next
      traces := traces.push obs
    if stop then break
  return (current,.ok (shot,traces))

end Pipeline.RTMQ.Onboard.Replay
