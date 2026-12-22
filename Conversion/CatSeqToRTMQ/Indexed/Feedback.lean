import Conversion.CatSeqToRTMQ.Indexed.State
import RTMQ.Analysis.HeldLatch
import RTMQ.Checker.IslandChecker

namespace CatSeq.Servo
open RTMQ.IR RTMQ.Spec RTMQ.Lowering IslandChecker

/-- Absolute clocks in a single linked execution. The environment supplies
the completion history and attests to the external DDS amplitude mode.
The machine model cannot infer either from the DGT register. -/
structure Capture where
  completed : Nat
  stop : Nat
  through : Nat
  value : BitVec 20
  deriving Repr, DecidableEq

structure Input (r : Rig) where
  board : BoardId r
  lane : Fin 2
  amplitudeMode : Bool
  valid : List Nat
  captures : List Capture

private def stable (bus : Nat → BitVec 20) (v : BitVec 20) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => bus (start+n) == v && stable bus v start n

private theorem stable_at {bus v start n t} (ok : stable bus v start n)
    (lo : start ≤ t) (hi : t < start+n) : bus t = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨last,prev⟩ := Bool.and_eq_true_iff.mp ok
    by_cases h : t = start+n
    · rw [h]; exact eq_of_beq last
    · exact ih prev (by omega)

/-- Check the input tape of this execution. These are successive clocks
of one bus, never bindings of a parameter family. -/
def Capture.matches (w : Capture) (valid : List Nat) (i : Fin 2) (x : RspState) : Bool :=
  let bus := fun t => Rsp.bus x t (Feedback.readMua i)
  valid.contains w.completed && w.completed < w.stop &&
    valid.all (fun t => t ≤ w.completed || w.stop < t) &&
    bus w.completed == w.value &&
    stable bus w.value w.stop (w.through - w.stop + 1)

theorem Capture.evidence {w : Capture} {valid x} {h : Feedback.Sample}
    (ok : w.matches valid h.lane x) :
    Feedback.Evidence h (fun _ => x) (· ∈ valid) w.value w.completed w.stop w.through := by
  simp only [Capture.matches, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨last,before⟩,clear⟩,value⟩,stable⟩ := ok
  refine ⟨last,before,?_,value,?_⟩
  · intro t lo hi mem
    have := clear t mem
    omega
  · intro t lo hi
    exact stable_at stable lo (by omega)

theorem Capture.replay {w : Capture} {valid x} {h : Feedback.Sample}
    (ok : w.matches valid h.lane x) {t} (lo : w.stop ≤ t) (hi : t ≤ w.through) :
    (Rsp.latch x t h.lane (.route (Feedback.readMua h.lane))).lanes[h.lane].parallelData =
      Feedback.parallelCode w.value := by
  rw [Feedback.read_code, (Capture.evidence (h := h) ok).stable t lo hi]

/-- Follow the certified linked prefix through transfers and returns.
A task ends at its return PC, with no requirement for a terminal hold. -/
private def observe (im : Array Word) (fetches : Nat) (start : State .rsp) :
    Except String (List ImageReplay.Event) := do
  let mut s := start
  let mut events := #[]
  for _ in [:fetches] do
    let some op := im[s.pc]?.bind decode | throw "feedback replay decode"
    let some next := fetchStep im s | throw "feedback replay fetch"
    events := events ++ (← ImageReplay.outputs s.wallClock s.toCoreState op .rsp next.ext.board)
    s := next
  return events.toList

private def bankEvent (i : Fin 2) (e : ImageReplay.Event) : Bool :=
  match e.output with
  | .route n .. | .gate n .. => n == i.val
  | _ => false

/-- Independent digital oracle. Take only requested edges and timestamps
from the journal. Never consult inferred Facts or a provider's effects. -/
private def checkLane (i : Fin 2) (start finish : State .rsp) (idle target : ServoStandby)
    (input : Option (Input r)) (rows : List (Nat × Option FeedbackEdge))
    (events : List ImageReplay.Event) (config : List ObsEvent) : Except String Unit := do
  let initial := start.ext.board
  let mut l := initial.lanes[i]
  unless rows.length == events.length do throw s!"RF{i}: missing or extra commit"
  if rows.isEmpty then
    unless input.isNone && config.isEmpty && l == finish.ext.board.lanes[i] do
      throw s!"RF{i}: untouched lane changed or unused evidence"
    return
  let some tape := input | throw s!"RF{i}: missing input evidence"
  unless tape.amplitudeMode do throw s!"RF{i}: unknown DDS amplitude mode"
  let .running _ := idle | throw "feedback requires a trusted running entry"
  let mux : Word := if i == 0 then 0x01800000 else 0x01900000
  let live : Word := if i == 0 then 0x11800000 else 0x21900000
  let mut windows := tape.captures
  let mut held : Option Capture := none
  let mut previous := start.wallClock
  let mut earliest := previous
  let mut stopped : Option Nat := none
  let mut settings := config
  let mut releasing := false
  let mut released := false
  for ((tick,edge),event) in rows.zip events do
    unless event.cycle == tick && !released do throw s!"RF{i}: wrong commit time or late write"
    if releasing && edge.isSome then throw "interrupted release"
    if edge matches none | some (.commit (.setStatic _)) | some (.commit (.setSetpoint _)) then
      if held.any (·.through ≥ tick) then throw "stability window crosses invalidation"
    let mut gate := false
    match edge with
    | some (.commit .freeze) =>
      let w :: rest := windows | throw s!"RF{i}: missing last valid sample"
      unless earliest ≤ w.completed && w.stop == tick && tick ≤ w.through &&
          w.through ≤ finish.wallClock && w.matches tape.valid i initial do
        throw s!"RF{i}: invalid or unstable sample history"
      windows := rest
      held := some w
      stopped := some tick
      l := {l with gate := 0, digitalLatch := false}
      gate := true
    | some (.commit .blank) =>
      l := {l with route := 0x80000, parallelData := 0}
    | some (.commit .restoreHeld) | some (.commit .pulseStart) =>
      let some w := held | throw "unqualified restore"
      unless tick ≤ w.through do throw "expired sample"
      l := {l with route := mux, parallelData := (w.value.extractLsb' 4 16) ^^^ 0x8000}
    | some .reconnect | some (.commit .showLive) => l := {l with route := live}
    | some (.commit .resumeFeedback) =>
      unless l.route == live && l.gate == 0 do throw "enable without live reconnect"
      if let some f := stopped then
        unless tape.valid.all (fun t => t < f || tick < t) do throw "update during freeze"
      if held.any (·.through ≥ tick) then throw "stability window crosses restart"
      stopped := none
      held := none
      earliest := tick+1
      l := {l with gate := 1, digitalLatch := false}
      gate := true
    | some (.commit (.setStatic c)) =>
      held := none
      l := {l with route := ((c.bits ^^^ 0x8000).zeroExtend 32 <<< 4), parallelData := c.bits}
    | some (.commit (.setSetpoint x)) =>
      held := none
      let expected := (if i == 0 then 0x10000000 else 0x20000000) |||
        (BitVec.ofInt 20 x.value).zeroExtend 32
      let cfg :: rest := settings | throw "missing MIX setpoint"
      unless cfg.addr == 0x37 && cfg.value == expected && previous < cfg.cycle && cfg.cycle < tick do
        throw "wrong MIX setpoint or placement"
      settings := rest
      l := {l with regs := l.regs.set 6 expected, route := 0x80000, parallelData := 0}
    | none =>
      -- The only admitted raw suffix is the explicit disable and constant
      -- idle latch. A blank or static write alone cannot discharge a hold.
      if !releasing then
        releasing := true
        l := {l with gate := 0, digitalLatch := false}
        gate := true
      else
        let .released route data _ := target | throw "release needs a released target"
        unless route < 0x100000 && tick == previous + RspOp.releaseCycles route do
          throw "invalid release suffix"
        l := {l with route, parallelData := data}
        held := none
        releasing := false
        released := true
    let expected := if gate then dgtCfgAddr else rfgInpAddr
    let (addr,word,snapshot) ← match event.output with
      | .gate _ v lanes => pure (dgtCfgAddr,v,lanes[i])
      | .route _ v lanes => pure (rfgInpAddr,v,lanes[i])
      | _ => throw "unexpected feedback event"
    unless addr == expected && word == (if gate then l.gate else l.route) && snapshot == l do
      throw s!"RF{i}: wrong gate, route or code at {tick}"
    previous := tick
  if let some f := stopped then
    unless tape.valid.all (fun t => t < f || finish.wallClock < t) do throw "update during freeze"
  unless windows.isEmpty && held.isNone && !releasing && settings.isEmpty &&
      l == finish.ext.board.lanes[i] do throw s!"RF{i}: incomplete feedback discharge"
  if target matches .released .. then
    unless released do throw s!"RF{i}: missing explicit release"

private def board (i : BoardId r) (origin : Nat) (log : List Observation) (tapes : List (Input r))
    (idle target : IdleBoard) (im : Array Word) (fetches : Nat) (start finish : State .rsp) :
    Except String Unit := do
  let events ← observe im fetches start
  for e in events do
    if e.output matches .extDds .. | .extAdc .. then throw "feedback mode changed within task"
  let cfg := finish.ext.board.configTrace
  let initial := start.ext.board.configTrace
  let changed := (cfg.take (cfg.length - initial.length)).reverse
  for ch in List.finRange 2 do
    let requests := log.filter (fun x => x.board == i.val && x.lane == ch)
    let rows ← requests.reverse.mapM fun x => do
      let t := r.boards[i].issueOffset (origin + x.tick) ch.val
      unless t ≥ 0 do throw "feedback edge before entry"
      pure (start.wallClock + t.toNat,x.edge)
    let input := tapes.find? fun t => t.board == i && t.lane == ch
    checkLane ch start finish idle.servos[ch] target.servos[ch] input rows
      (events.filter (bankEvent ch)) (changed.filter (·.bank == some ch.val))

/-- Check the very same image and fetch count as the ordinary Controller
boundary certificate. Order is checked separately on each physical lane,
including when parallel arms are listed in reverse time order. -/
def verify {r : Rig} (fab : SyncFabric r) (inv target : IdleInvariant r)
    (tapes : Option (List (Input r))) (s : SeqState r)
    {body : RigidIsland r pointDomain} {inputs : RigInput r}
    (run : PointRun .loopFixed3Word body inputs fab.participates) : Except String Unit := do
  let some log := s.feedback | do
    unless tapes.isNone do throw "missing feedback journal"
    return
  let some ts := tapes | throw "no feedback contract"
  unless (ts.map (fun t => (t.board,t.lane))).eraseDups.length == ts.length do
    throw "duplicate feedback input"
  for t in ts do
    unless log.any (fun row => row.board == t.board.val && row.lane == t.lane) do
      throw "unused feedback input"
  for x in log do
    unless fab.members.any (fun i => i.val == x.board && r.boards[i].kind == .rsp) do
      throw "feedback request outside RSP domain"
  for mem in fab.members.attach do
    let i := mem.val
    if hk : r.boards[i].kind = .rsp then
      let exec := run.runAt i ((fab.mem_members i).mp mem.property)
      let start : State .rsp := hk ▸ (inputs i).entry
      let finish : State .rsp := hk ▸ exec.2.exit
      board i s.feedbackOrigin log ts (inv.board i) (target.board i) exec.1 exec.2.fetches start finish

end CatSeq.Servo
