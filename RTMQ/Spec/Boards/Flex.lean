import RTMQ.Spec.Boards.Common

namespace RTMQ.Spec

/-- Flex Rev.0.1, Platform Options. Each SPI master has its own frame buffer. -/
structure FlexCaps where
  nDio : Nat
  nCou : Nat
  nCin : Nat
  nSpi : Nat
  nSpiSeg : Nat
  deriving Repr, DecidableEq

namespace Flex

def installed : FlexCaps := ⟨8, 12, 6, 16, 4⟩
def ichLimit : Nat := 2^16 - 2^8
def scratchFrames : Nat := 2^8
def scratchWords : Nat := 2 * scratchFrames
def dataBytes : Nat := flexCache.bytes
abbrev Code := BitVec 20
abbrev Stamp := BitVec 24

structure Pin where
  port : Nat
  bit : Fin 32
  deriving DecidableEq, Repr

inductive Event where
  | launch (lane : Nat) (frame : Word) (bits : Nat)
  | complete (lane : Nat) (frame : Word)
  | idleRequest
  | latch (lane : Nat) (value : Code)
  deriving DecidableEq, Repr

structure Transfer where
  due : Nat
  frame : Word -- MSB-aligned top segment at launch
  bits : Nat
  deriving Inhabited

structure Spi where
  segments : Array Word
  ctl : Word := 0
  cnt : Word := 0
  active : Option Transfer := none
  -- AD5791 input register and DAC latch are distinct.
  input : Code := 0
  output : Code := 0
  control : Code := 0
  deriving Inhabited

structure Lane where
  (phase ftw pow amp ofs : Word := 0)
  deriving Inhabited

structure State where
  caps : FlexCaps
  /-- Active-low /LDAC connections from the assembly wiring. -/
  ldac : Nat → Option Pin
  gpio : Gpio := {}
  ctr : Array Word
  captures : Array Word
  counterTape : Nat → Nat → Word
  counterOffset : Array Word
  counterReady : Array Nat
  stampOffset : Stamp := 0
  tags : Array (Stamp × Word) := #[]
  ena : Word := 0
  opt : Word := 0
  dds : Vector Lane 8 := .replicate 8 {}
  lastCycle : Nat := 0
  /-- Quantized DDS transfer supplied by the target for SIG reads. -/
  sample : Bool → Word → Word → Word → Code
  iou : Array Word
  cou : Array Word
  iin : Array Word
  parallelIn : Nat → Nat → Word
  spi : Array Spi
  trace : Array (Nat × Event) := #[]

def initial (c : FlexCaps) (ldac : Nat → Option Pin)
    (sample : Bool → Word → Word → Word → Code) : State :=
  {caps := c, ldac, sample, ctr := .replicate c.nDio 0, captures := .replicate c.nDio 0,
   counterTape := fun _ _ => 0, counterOffset := .replicate c.nDio 0,
   counterReady := .replicate c.nDio 0, iou := .replicate c.nCou 0, cou := .replicate c.nCou 0,
   iin := .replicate c.nCin 0, parallelIn := fun _ _ => 0,
   spi := .replicate c.nSpi {segments := .replicate c.nSpiSeg 0}}

def selector (a : CsrAddr) := if 0x1f ≤ a && a ≤ 0x23 then 0x1f else a

private def pinHigh (e : State) (p : Pin) :=
  ((e.cou.getD p.port 0) ^^^ (e.iou.getD p.port 0)).getLsbD p.bit.val

private def latch (e : State) (t i : Nat) (s : Spi) :=
  {e with spi := e.spi.set! i {s with output := s.input}, trace := e.trace.push (t,.latch i s.input)}

private def finish (e : State) (i : Nat) (x : Transfer) (s : Spi) : State := Id.run do
  let data := x.frame.extractLsb' 8 20
  let cmd := x.frame.extractLsb' 28 4
  let s := {s with active := none}
  let s := if x.bits == 24 && cmd == 1 then {s with input := data}
    else if x.bits == 24 && cmd == 2 then {s with control := data} else s
  let e := {e with spi := e.spi.set! i s, trace := e.trace.push (x.due,.complete i x.frame)}
  if x.bits == 24 && cmd == 1 && (e.ldac i).any (fun p => !pinHigh e p) then
    return latch e x.due i s
  return e

private def nextDue (e : State) := e.spi.foldl (fun (best : Option Nat) s =>
  match best, s.active with
  | v, none => v | none, some x => some x.due | some n, some x => some (min n x.due)) none

/-- Complete from the captured launch data, in physical time order even across long waits. -/
def advance (e : State) (untilCycle : Nat) : State := Id.run do
  let mut e := e
  for _ in [:e.spi.size] do
    let some t := nextDue e | break
    if t > untilCycle then break
    for i in [:e.spi.size] do
      let s := e.spi[i]!
      if let some x := s.active then
        if x.due == t then e := finish e i x s
    if (nextDue e).isNone then e := {e with trace := e.trace.push (t,.idleRequest)}
  let dds := Vector.ofFn fun (i : Fin 8) =>
    let d := e.dds[i]
    if e.ena.getLsbD i then {d with phase := d.phase + d.ftw * BitVec.ofNat 32 (untilCycle-e.lastCycle)} else d
  return {e with dds, lastCycle := untilCycle}

private def putParallel (e : State) (t b : Nat) (invert : Bool) (v : Word) : Option State := do
  guard (b < e.caps.nCou)
  let mut u := if invert then {e with iou := e.iou.set! b v} else {e with cou := e.cou.set! b v}
  for i in [:u.spi.size] do
    if let some p := e.ldac i then
      if p.port == b && pinHigh e p && !pinHigh u p then u := latch u t i u.spi[i]!
  return u

private def putSpi (e : State) (t i b : Nat) (v : Word) : Option State := do
  let s ← e.spi[i]?
  let n := e.caps.nSpiSeg
  if b < n then return {e with spi := e.spi.set! i {s with segments := s.segments.set! b v}}
  if b == n then return {e with spi := e.spi.set! i {s with ctl := v &&& 0x3ffff}}
  guard (b == n+1 && s.active.isNone && n > 0)
  let bits := (v &&& 1023).toNat
  let sent := ((v >>> 10) &&& 1023).toNat
  guard (bits > 0 && sent ≤ bits && bits ≤ n*32)
  let frame ← s.segments[n-1]?
  let due := t + bits * 2 * ((s.ctl &&& 0xfff).toNat+1)
  return {e with spi := e.spi.set! i {s with cnt := v &&& 0xfffff, active := some ⟨due,frame,bits⟩},
                 trace := e.trace.push (t,.launch i frame bits)}

private def dioMask (e : State) := BitVec.ofNat 32 (2^(min e.caps.nDio 32)-1)

instance : BoardIO State where
  cacheProfile := flexCache
  selector _ := selector
  ledMask _ := 0
  kind e a :=
    if [0x16,0x19,0x1a,0x1b,0x1c,0x1d,0x1e].contains a then some .flag
    else if a == 0x23 then some .readOnly
    else if [0x17,0x18].contains a || (0x1f ≤ a && a ≤ 0x27) ||
        (0x28 ≤ a && a.toNat < 0x28 + e.caps.nSpi) then some .subfile else none
  get s e a trigger := do
    let b := bank s (selector a)
    let g := e.gpio
    let dir := g.dio[0]
    if a == 0x16 then return if trigger then (g.ttl &&& ~~~dir) |||
      ((g.extTtlIn s.wallClock ^^^ g.dio[1]) &&& dir) else g.ttl
    if a == 0x17 then return ← g.dio[b]?
    if a == 0x18 then
      if !trigger then return ← e.ctr[b]?
      guard (s.wallClock ≥ (← e.counterReady[b]?))
      return (← e.captures[b]?).extractLsb' 0 20 |>.signExtend 32
    if a == 0x19 || a == 0x1c then return 0
    if a == 0x1a then return e.tags[0]?.elim 0x80000000 (fun x => x.1.zeroExtend 32)
    if a == 0x1b then return ← if trigger then e.tags[0]?.map Prod.snd else some 0
    if a == 0x1d then return e.ena
    if a == 0x1e then return e.opt
    if 0x1f ≤ a && a ≤ 0x23 then
      let d ← e.dds[b]?
      return match a.toNat with
        | 0x1f => d.ftw | 0x20 => d.pow | 0x21 => d.amp | 0x22 => d.ofs
        | _ => (e.sample (e.opt.getLsbD b) (d.phase+d.pow) d.amp d.ofs).zeroExtend 32
    if a == 0x24 then return ← e.iou[b]?
    if a == 0x25 then return ← e.cou[b]?
    if a == 0x26 then return ← e.iin[b]?
    if a == 0x27 then return e.parallelIn s.wallClock b ^^^ (← e.iin[b]?)
    guard (a ≥ 0x28)
    let p ← e.spi[a.toNat-0x28]?
    if b == e.caps.nSpiSeg then return p.ctl
    if b == e.caps.nSpiSeg+1 then return p.cnt
    return ← p.segments[b]?
  onRead e a := some (if a == 0x1b then {e with tags := e.tags.extract 1 e.tags.size} else e)
  put s e a _ v := do
    let b := bank s (selector a)
    let t := s.wallClock
    if a == 0x16 then return {e with gpio.ttl := v &&& dioMask e}
    if a == 0x17 then
      guard (b < 4)
      return {e with gpio.dio := e.gpio.dio.set! b (v &&& dioMask e)}
    if a == 0x18 then
      guard (b < e.ctr.size)
      return {e with ctr := e.ctr.set! b (v &&& 0xfffff), counterOffset := e.counterOffset.set! b (v-e.counterTape t b)}
    if a == 0x19 then
      let captures := e.captures.mapIdx fun i old => if v.getLsbD i then
        (e.counterTape t i + e.counterOffset[i]!) &&& 0xfffff else old
      let ready := e.counterReady.mapIdx fun i old => if v.getLsbD i then t+1+csmCtrGap else old
      return {e with captures, counterReady := ready}
    if a == 0x1a then return {e with stampOffset := (v.extractLsb' 0 24) - BitVec.ofNat 24 t}
    if a == 0x1b then return {e with tags := #[]}
    if a == 0x1c then return {e with dds := Vector.ofFn fun i => if v.getLsbD i then
      {e.dds[i] with phase := e.dds[i].pow} else e.dds[i]}
    if a == 0x1d then return {e with ena := v &&& 255}
    if a == 0x1e then return {e with opt := v &&& 255}
    if 0x1f ≤ a && a ≤ 0x22 then
      let d ← e.dds[b]?
      let d := match a.toNat with
        | 0x1f => {d with ftw := v} | 0x20 => {d with pow := v}
        | 0x21 => {d with amp := v &&& 0xffff} | _ => {d with ofs := v &&& 0xfffff}
      return {e with dds := e.dds.set! b d}
    if a == 0x24 || a == 0x25 then return ← putParallel e t b (a == 0x24) v
    if a == 0x26 then
      guard (b < e.iin.size)
      return {e with iin := e.iin.set! b v}
    guard (a ≥ 0x28)
    putSpi e t (a.toNat-0x28) b v


/-- A distinct peripheral type installs the smaller address limits on the actual
    RT-Core path. The standard node continues to implement FRM, SCP and TIM. -/
structure Ext where
  node : CohExt State

private def carrier (s : NodeState Ext) : NodeState (CohExt State) :=
  {toCoreState := s.toCoreState, ext := s.ext.node}

private def wrap (s : NodeState (CohExt State)) : NodeState Ext :=
  {toCoreState := s.toCoreState, ext := {node := s.ext}}

private def reserved (a : CsrAddr) := 0x12 ≤ a && a ≤ 0x15

private def request (s : NodeState Ext) (arrival release : Nat) (gpio := false) : NodeState Ext :=
  let missed := {s with
    pendingResume := true,
    resumeMisaligned := s.resumeMisaligned || !gpio || s.excEnable.getLsbD 1,
    excFlags := s.excFlags ||| 2}
  if let some armed := s.holdAt then
    if !s.resumeMisaligned && armed ≤ arrival then
      {s with holdAt := none, pendingResume := false, wallClock := arrival+release, fetchAt := arrival+release}
    else missed
  else missed

private def settle (s : NodeState Ext) (waitForEvent : Bool) : Option (NodeState Ext) := do
  guard (s.lastIchPc < ichLimit && s.pc < ichLimit)
  let e := s.ext.node.board
  let doneAt := e.spi.foldl (fun (best : Option Nat) port => match port.active with
    | none => best | some x => some (max x.due (best.getD 0))) none
  let timer := s.ext.node.deadline
  let awaiting := waitForEvent && s.holdAt.isSome
  let mut target := s.wallClock
  if awaiting then
    let wake := ([if s.rsm.getLsbD 6 then doneAt else none,
                  if s.rsm.getLsbD 2 then timer else none].filterMap id).min?
    target := max target (wake.getD target)
  let mut u := {s with ext.node.board := advance e target}
  if let some t := timer then
    if t ≤ target then
      u := {u with ext.node.deadline := none}
      if u.rsm.getLsbD 2 then u := request u t 0
  if let some t := doneAt then
    if t ≤ target && u.rsm.getLsbD 6 then u := request u t 0
  return u

instance : Peripherals Ext where
  -- Preserve the GPIO conflict protocol: the event is queued in TTS
  -- and classified by software after disarming. Never use this for TIM.
  cancelOnMask _ mask next :=
    mask.getLsbD 7 && !next.getLsbD 7 && !mask.getLsbD 2 && !mask.getLsbD 6
  kind e a := if reserved a then none else Peripherals.kind e.node a
  selector e := Peripherals.selector e.node
  high e := Peripherals.high e.node
  stage e cs a v := {e with node := Peripherals.stage e.node cs a v}
  get s a trigger := do
    guard (!reserved a)
    if a == scpAddr && bank s.toCoreState a == 0 && trigger then
      guard ((s.ext.node.scp.getD 0 0).toNat < scratchWords)
    Peripherals.get (carrier s) a trigger
  onRead e a := do return {e with node := ← Peripherals.onRead e.node a}
  put s a m v release := do
    guard (!reserved a)
    if a == scpAddr && bank s.toCoreState a == 0 then guard (v.toNat < scratchWords)
    return wrap (← Peripherals.put (carrier s) a m v release)
  settle := settle

def receive (s : NodeState Ext) (arrival : Nat) (tag : BitVec 20) (hi lo : Word) : Option (NodeState Ext) := do
  guard (tag.toNat < scratchFrames)
  return wrap (← receiveData (carrier s) arrival tag hi lo)

/-- Sample the enabled GPIO edges and enqueue the running 24-bit stamp before wakeup. -/
def gpioArrival (s : NodeState Ext) (arrival : Nat) (release := 0) : Option (NodeState Ext) := do
  let u ← settle (← externalArrival s arrival) false
  let e := u.ext.node.board
  let g := e.gpio
  let prev := (if arrival == 0 then 0 else g.extTtlIn (arrival-1)) ^^^ g.dio[1]
  let cur := g.extTtlIn arrival ^^^ g.dio[1]
  let events := dioMask e &&& g.dio[0] &&& g.ttl &&&
    ((~~~g.dio[2] &&& ~~~g.dio[3] &&& cur) ||| (g.dio[2] &&& ~~~prev &&& cur) ||| (g.dio[3] &&& prev &&& ~~~cur))
  if events == 0 then return u
  let stamp := e.stampOffset + BitVec.ofNat 24 arrival
  let u := if e.tags.size < 1024 then {u with ext.node.board.tags := e.tags.push (stamp,events)} else u
  return if u.rsm.getLsbD 7 then request u arrival release (gpio := true) else u

/-- Execute one decoded instruction from the positive-address resident partition. -/
def fetch (image : Array Word) (s : NodeState Ext) : Option (NodeState Ext) := do
  guard (image.size ≤ ichLimit && s.pc < ichLimit)
  let i ← decode (← image[s.pc]?)
  stepInstr s i

private theorem spi_dispatch (s : CoreState) (e : State) (a : CsrAddr) (mask v : Word)
    (ha : 0x28 ≤ a) :
    BoardIO.put s e a mask v = putSpi e s.wallClock (a.toNat - 0x28) (bank s a) v := by
  have low (c : CsrAddr) (hc : c < 0x28) : (a == c) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    subst c
    exact Nat.not_lt_of_ge ha hc
  have past : ¬ a ≤ 34#8 := by change ¬ a.toNat ≤ 34; change 40 ≤ a.toNat at ha; omega
  have pastSel : ¬ a ≤ 35#8 := by change ¬ a.toNat ≤ 35; change 40 ≤ a.toNat at ha; omega
  change 40#8 ≤ a at ha
  simp (disch := decide) [BoardIO.put, low, past, pastSel, selector, ha, guard]

theorem put_segment (s : CoreState) (e : State) (a : CsrAddr) (mask v : Word)
    (ha : 0x28 ≤ a) (lane : Spi) (hl : e.spi[a.toNat - 0x28]? = some lane)
    (hb : bank s a < e.caps.nSpiSeg) :
    BoardIO.put s e a mask v = some {e with
      spi := e.spi.set! (a.toNat - 0x28)
        {lane with segments := lane.segments.set! (bank s a) v}} := by
  rw [spi_dispatch s e a mask v ha]
  simp [putSpi, hl, hb]

theorem put_control (s : CoreState) (e : State) (a : CsrAddr) (mask v : Word)
    (ha : 0x28 ≤ a) (lane : Spi) (hl : e.spi[a.toNat - 0x28]? = some lane)
    (hb : bank s a = e.caps.nSpiSeg) :
    BoardIO.put s e a mask v = some {e with
      spi := e.spi.set! (a.toNat - 0x28)
        {lane with ctl := v &&& 0x3ffff}} := by
  rw [spi_dispatch s e a mask v ha]
  simp [putSpi, hl, hb]

theorem put_count (s : CoreState) (e : State) (a : CsrAddr) (mask v : Word)
    (ha : 0x28 ≤ a) (lane : Spi) (hl : e.spi[a.toNat - 0x28]? = some lane)
    (hb : bank s a = e.caps.nSpiSeg + 1) (idle : lane.active = none)
    (hn : 0 < e.caps.nSpiSeg) (frame : Word) (hf : lane.segments[e.caps.nSpiSeg-1]? = some frame)
    (bits : Nat) (hbts : (v &&& 1023).toNat = bits) (pos : 0 < bits)
    (mosi : ((v >>> 10) &&& 1023).toNat ≤ bits) (fits : bits ≤ e.caps.nSpiSeg * 32) :
    BoardIO.put s e a mask v = some {e with
      spi := e.spi.set! (a.toNat - 0x28) {lane with
        cnt := v &&& 0xfffff
        active := some ⟨s.wallClock + bits * 2 * ((lane.ctl &&& 0xfff).toNat + 1), frame, bits⟩}
      trace := e.trace.push (s.wallClock, .launch (a.toNat - 0x28) frame bits)} := by
  rw [spi_dispatch s e a mask v ha]
  simp at hbts mosi
  have out : ¬ e.caps.nSpiSeg + 1 < e.caps.nSpiSeg := by omega
  simp [putSpi, hl, hb, idle, hn, hf, hbts, pos, mosi, fits, out, guard]

private theorem preserve_outputs (f : Nat → State → Option (ForInStep State))
    (P : State → Prop) (step : ∀ i u, P u → ∃ w, f i u = some (.yield w) ∧ P w)
    (indices : List Nat) (initial : State) (h : P initial) :
    ∃ u, forIn indices initial f = some u ∧ P u := by
  induction indices generalizing initial with
  | nil => exact ⟨initial, rfl, h⟩
  | cons i rest ih =>
    obtain ⟨w, hw, hp⟩ := step i initial h
    simpa [List.forIn_cons, hw] using ih w hp

theorem put_cou (s : CoreState) (e : State) (mask v : Word)
    (b : Nat) (sel : bank s 0x25 = b) (valid : b < e.caps.nCou) :
    ∃ u, BoardIO.put s e 0x25 mask v = some u ∧
      u.cou = e.cou.set! b v ∧ u.iou = e.iou := by
  change ∃ u, putParallel e s.wallClock (bank s 0x25) false v = some u ∧ _
  simp only [sel, putParallel, valid, guard, ite_true, pure_bind, Bool.false_eq_true, ite_false,
    bind_pure, Std.Legacy.Range.forIn_eq_forIn_range']
  apply preserve_outputs _ (fun u => u.cou = e.cou.set! b v ∧ u.iou = e.iou)
  · intro i u h
    split
    · split <;> exact ⟨_, rfl, h⟩
    · exact ⟨_, rfl, h⟩
  · exact ⟨rfl, rfl⟩

/-- While issuing straight-line code, wakeups can update resume and exception state.
    The board advances through the issue clock even if another lane completes. -/
theorem settle_running (s : NodeState Ext) (free : s.holdAt = none)
    (pc : s.pc < ichLimit) (last : s.lastIchPc < ichLimit) :
    ∃ u, Peripherals.settle s true = some u ∧
      u.toCoreState = {s.toCoreState with pendingResume := u.pendingResume, resumeMisaligned := u.resumeMisaligned, excFlags := u.excFlags} ∧
      u.ext.node.board = advance s.ext.node.board s.wallClock := by
  change ∃ u, settle s true = some u ∧ _
  simp only [settle, pc, last, decide_true, Bool.and_self, guard, ite_true, pure_bind,
    free, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false]
  repeat' first | split | split at *
  all_goals simp [request, free] <;> simp [← free]

/-- Outside the Flex-reserved and scratch CSRs the wrapper forwards the write
    to its standard node and shares the core exception registers. -/
theorem put_resident_node (s : NodeState Ext) (a : CsrAddr) (mask value : Word)
    (port : 0x25 ≤ a) :
    Peripherals.put s a mask value 0 =
      (Peripherals.put (E := CohExt State) ⟨s.toCoreState, s.ext.node⟩ a mask value 0).map
        (fun u => ⟨u.toCoreState, {node := u.ext}⟩) := by
  have allowed : ¬ a ≤ 21#8 := by change ¬ a.toNat ≤ 21; change 37 ≤ a.toNat at port; omega
  have scratch : a ≠ 14#8 := by
    intro h
    subst a
    contradiction
  simp [Peripherals.put, reserved, allowed, scratch, carrier, wrap, guard, Option.map_eq_bind]
  rfl

/-- Earliest armed SPI deadline, if any, is after this observation time. -/
def NoCompletionThrough (e : State) (t : Nat) : Prop := (nextDue e).all (fun due => t < due)

theorem advance_quiet (e : State) (t : Nat) (quiet : NoCompletionThrough e t) :
    (advance e t).spi = e.spi ∧ (advance e t).cou = e.cou ∧
      (advance e t).iou = e.iou ∧ (advance e t).trace = e.trace := by
  unfold advance
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = indices
  cases indices with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons i rest =>
    cases h : nextDue e with
    | none => simp [List.forIn_cons, h, Id.run]; exact ⟨rfl,rfl,rfl,rfl⟩
    | some due =>
      have later : t < due := by simpa [NoCompletionThrough, h] using quiet
      simp [List.forIn_cons, h, later, Id.run]; exact ⟨rfl,rfl,rfl,rfl⟩

end Flex
end RTMQ.Spec
