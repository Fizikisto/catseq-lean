import RTMQ.Spec.Boards.Common
namespace RTMQ.Spec
-- Master §CTR/CSM. Tape entries count cumulative input events at each cycle.
abbrev Counts := Vector (BitVec 20) 32
structure MasterState extends Gpio where
  counterTape : Nat → Fin 32 → BitVec 20 := fun _ _ => 0
  (preloads offsets snapshot : Counts := .replicate 32 0)
  ttsOffset : Word := 0
  taggerFifo : List (BitVec 31 × Word) := []
  ctrReady : Vector Nat 32 := .replicate 32 0
instance : BoardIO MasterState where
  cacheProfile := masterCache
  ledMask _ := 15
  kind _ a := if a == ctrAddr || a == dioAddr then some .subfile
    else if [csmAddr,ttlAddr,ttsAddr,tevAddr].contains a then some .flag else none
  get s e a trigger := do
    if a == csmAddr && !trigger then return 0
    if a == ttsAddr then return e.taggerFifo.head?.elim 0x80000000 (fun r => r.1.zeroExtend 32)
    if a == tevAddr then return ← if trigger then e.taggerFifo.head?.map Prod.snd else some 0
    if a == ctrAddr then
      let b := bank s a
      if !trigger then return (← e.preloads[b]?).zeroExtend 32
      guard (s.wallClock ≥ e.ctrReady.getD b 0)
      return (← e.snapshot[b]?).signExtend 32
    gpioGet s e.toGpio a trigger
  onRead e a := some (if a == tevAddr then {e with taggerFifo := e.taggerFifo.tail} else e)
  put s e a m v := do
    if a == ttsAddr then return {e with ttsOffset := v - BitVec.ofNat 32 s.wallClock}
    if a == tevAddr then return {e with taggerFifo := []}
    if a == csmAddr then
      let counts := Vector.ofFn fun i => if v.getLsbD i then e.counterTape s.wallClock i + e.offsets[i] else e.snapshot[i]
      let ready := Vector.ofFn fun i => if v.getLsbD i then s.wallClock+1+csmCtrGap else e.ctrReady[i]
      return {e with snapshot := counts, ctrReady := ready}
    if a == ctrAddr then
      let b := bank s a
      guard (b < 32)
      let offset := v.extractLsb' 0 20 - e.counterTape s.wallClock ⟨b % 32, Nat.mod_lt _ (by decide)⟩
      return {e with preloads := e.preloads.set! b (v.extractLsb' 0 20), offsets := e.offsets.set! b offset}
    return {e with toGpio := ← gpioPut s e.toGpio a m v (-1) 0}
abbrev MasterExt := CohExt MasterState

-- Master §GPIO Subsystem, §TTS/TEV and §Resume Request Channels.
def triggerGpioWakeup (s : NodeState MasterExt) (arrival : Nat) (auxTrg : BitVec 2 := 0)
    (release : Nat := 0) : Option (NodeState MasterExt) := do
  let s ← settleTimer (← externalArrival s arrival) false
  let e := s.ext.board
  let inv := e.dio.getD 1 0
  let pos := e.dio.getD 2 0
  let neg := e.dio.getD 3 0
  let prev := (if arrival == 0 then 0 else e.extTtlIn (arrival-1)) ^^^ inv
  let cur := e.extTtlIn arrival ^^^ inv
  let events := e.dio.getD 0 0 &&& e.ttl &&&
    ((~~~pos &&& ~~~neg &&& cur) ||| (pos &&& ~~~prev &&& cur) ||| (neg &&& prev &&& ~~~cur))
  let stamp := (e.ttsOffset + BitVec.ofNat 32 arrival).extractLsb' 0 31
  let u := if events != 0 && e.taggerFifo.length < 8192 then
    {s with ext.board.taggerFifo := e.taggerFifo ++ [(stamp,events)]} else s
  if (events != 0 && s.rsm.getLsbD 7) || (auxTrg.getLsbD 0 && s.rsm.getLsbD 8) ||
      (auxTrg.getLsbD 1 && s.rsm.getLsbD 9) then
    return ← resumeAt u arrival release <|> some {u with pendingResume := true, resumeMisaligned := true, excFlags := u.excFlags ||| 2}
  return u
end RTMQ.Spec
