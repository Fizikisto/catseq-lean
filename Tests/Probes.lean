import CatSeq.Artifact

namespace Tests.Probes
open RTMQ.Spec RTMQ.IR

-- The calibration fixtures preserve the recorded instruction streams.
private abbrev TriggerCode := BitVec 20
private def select (a : CsrAddr) (slot : Reg) : Instr := .sfs a (.direct slot)
private def amkTcs (a : CsrAddr) (mask src : Reg) (f : Flow) : Instr :=
  .amk a (.reg mask) (.reg src) f
private def amkNibbleTcs (a : CsrAddr) (mask src : Reg) (f : Flow) : Instr :=
  .amk a (.xp (mask.extractLsb' 4 4) (mask.extractLsb' 0 4)) (.reg src) f
private def ttlNibble (mask src : Reg) (f : Flow) : Instr :=
  .amk ttlAddr (.xp (mask.extractLsb' 4 4) (mask.extractLsb' 0 4))
    (.xp (src.extractLsb' 4 4) (src.extractLsb' 0 4)) f
private def relativeJump (condition : Reg) (delta : BitVec 8) : Instr :=
  .amk ptrAddr (.reg condition) (.imm delta) .pause
private def sbgTrigger (mask data : Reg) : Instr := amkTcs sbgAddr mask data .next

private def codedHoldWords (code : TriggerCode) : List Instr :=
  [.clo rsmAddr 0 .next, .csr 6 excAddr, select scpAddr 2] ++
    writeWord scpAddr (0x80000000 ||| code.zeroExtend 32) ++ [.clo rsmAddr 2 .next, .nop .hold]

private def codedWakePayload (code : TriggerCode) : List Instr :=
  [select scpAddr 3, .clo scpAddr code .next]

private def writeSlot (reg slot : Reg) (value : Word) : List Instr :=
  select reg slot :: writeWord reg value

private def stamp (rd : Reg) : List Instr :=
  [select wclAddr 0, .nop .pause, .csr rd wclAddr]

/-- Capture the read-to-clear exception bits once, then park with all resume lanes off.
State is read from TCS over the bus after the shot. -/
private def finish (marker : BitVec 20) : List Instr :=
  [.csr 8 excAddr, .clo rsmAddr 0 .next, .glo 10 marker, .nop .hold]

private def smoke (n : Nat) : List Instr :=
  let body := (writeWord timAddr 10 ++ [Instr.nop .hold, Instr.alu .add 9 (.reg 9) (.reg 7)] ++ [Instr.alu .add 6 (.reg 6) (.reg 1), .nop .next, .alu .neq 5 (.reg 6) (.reg 0), .nop .next]).toArray
  [.clo rsmAddr 4 .next, .glo 6 (BitVec.ofNat 20 n), .glo 7 1, .glo 9 0] ++
    stamp 11 ++ (body.toList ++ [relativeJump 5 (BitVec.ofInt 8 (-Int.ofNat body.size))]) ++ stamp 12 ++ finish 0x534d

private def cliffCode (nonce : Nat) : TriggerCode := BitVec.ofNat 20 (0x5a000 + nonce)

private def cliffRwg (park nonce : Nat) : List Instr :=
  (codedHoldWords (cliffCode nonce)).take 5 ++
    [.clo rsmAddr 6 .next] ++ writeWord timAddr 4096 ++ stamp 11 ++
    List.replicate park (.nop .next) ++ [.nop .hold] ++ stamp 12 ++
    [select scpAddr 3, .nop .next, .nop .next, .nop .next, .nop .next, .csr 9 scpAddr] ++
    finish (cliffCode nonce)

private def send (flags : Word) (address : Word) (first second : Word) : List Instr :=
  writeSlot 0x0d 3 address ++ writeSlot 0x0d 2 (flags ||| 128) ++
    writeSlot 0x0d 1 first ++ writeSlot 0x0d 0 second

private def cliffMaster (remote nonce : Nat) : List Instr :=
  -- Both frames use TAG=128 and the same physical egress. The first wakes the
  -- downloaded local image; the broadcast supplies the coded peripheral wake.
  [.clo rsmAddr 0 .next] ++ send 0x00700000 (BitVec.ofNat 32 remote) 0x03f01000 0x00d00000 ++
    List.replicate 64 (.nop .next) ++
    (match codedWakePayload (cliffCode nonce) with
     | [first, second] => send 0x00500000 0xffff (encode first) (encode second)
     | _ => []) ++
    finish (cliffCode nonce)

private def epochCode (nonce : Nat) : TriggerCode := BitVec.ofNat 20 (0x5b000 + nonce)

private def armTimed (code : TriggerCode) : List Instr :=
  (codedHoldWords code).take 5 ++ [.clo rsmAddr 6 .next] ++ writeWord timAddr 4096

private def readCode (rd : Reg) : List Instr :=
  [select scpAddr 3, .nop .pause, .csr rd scpAddr]

private def epochReceiver (nonce : Nat) : List Instr :=
  armTimed (epochCode nonce) ++ [.nop .hold] ++ [.csr 13 excAddr] ++ readCode 14

private def broadcastCode (code : TriggerCode) : List Instr :=
  match codedWakePayload code with
  | [first, second] => send 0x00500000 0xffff (encode first) (encode second)
  | _ => []

private def epochMasterWithPad (remote nonce : Nat) (pad : List Instr) : List Instr :=
  [.clo rsmAddr 0 .next] ++ send 0x00700000 (BitVec.ofNat 32 remote) 0x03f01000 0x00d00000 ++
    pad ++ broadcastCode (epochCode nonce)

private def epochMaster (remote nonce : Nat) : List Instr :=
  epochMasterWithPad remote nonce (List.replicate 200 (.nop .next))

/-- The bench envelope replaces the startup fallback timer with a short
local wait, consumes it, and measures the lockstep block between WCL stamps. -/
private def epochShot (master : Bool) (remote nonce : Nat) (body : List Instr) : List Instr :=
  (if master then epochMaster remote nonce else epochReceiver nonce) ++
    [.clo rsmAddr 4 .next] ++ writeWord timAddr 32 ++ [.nop .hold] ++
    stamp 11 ++ body ++ stamp 12 ++ finish (epochCode nonce)

private def inshotRwg (park nonce : Nat) : List Instr :=
  epochReceiver nonce ++ cliffRwg park nonce

private def inshotMaster (remote nonce : Nat) : List Instr :=
  epochMaster remote nonce ++ List.replicate 64 (.nop .next) ++
    broadcastCode (cliffCode nonce) ++ finish (cliffCode nonce)

private def linkCode (nonce : Nat) : TriggerCode := BitVec.ofNat 20 (0x60000 + nonce)
private def linkTag (nonce : Nat) : Nat := 0x800 + nonce

private def readMailboxWord (addr : Nat) (rd : Reg) : List Instr :=
  writeSlot scpAddr 0 (BitVec.ofNat 32 addr) ++ [.nop .pause, .csr rd scpAddr]

/-- Both timestamps come from the Master clock. The first WCL read issues
one slot before FRM.PL1 sends the request. The second is the first post-H
instruction. The ACK contains an identifying word and the RWG COD readback. -/
private def linkMaster (remote nonce tag : Nat) : List Instr :=
  let req := linkCode nonce
  [.clo rsmAddr 0 .next] ++
  send 0x00700000 (BitVec.ofNat 32 remote) 0x03f01000 0x00d00000 ++
  List.replicate 200 (.nop .next) ++
  writeSlot scpAddr 2 0 ++
  writeSlot scpAddr 1 (BitVec.ofNat 32 (0x80000000 + linkTag nonce)) ++
  [.clo rsmAddr 6 .next] ++ writeWord timAddr 4096 ++
  writeSlot 0x0d 3 (BitVec.ofNat 32 remote) ++
  writeSlot 0x0d 2 (BitVec.ofNat 32 (0x700000 + tag)) ++
  writeSlot 0x0d 1 (encode (select scpAddr 3)) ++
  [select 0x0d 0, .chi 0x0d 0xe9] ++ stamp 11 ++
  [.clo 0x0d req .next, .nop .hold, .csr 12 wclAddr, .clo rsmAddr 0 .next] ++
  readMailboxWord (2 * linkTag nonce) 13 ++ readMailboxWord (2 * linkTag nonce + 1) 14 ++
  finish req

/-- RWG records its own turnaround separately. It returns the live COD
register in a directed data frame through its backplane remote 0. -/
private def linkRwg (nonce : Nat) : List Instr :=
  let req := linkCode nonce
  [.clo rsmAddr 0 .next] ++ writeSlot scpAddr 1 0 ++ armTimed req ++
  [select wclAddr 0, .nop .pause, .nop .hold, .csr 11 wclAddr, .clo rsmAddr 0 .next] ++
  readCode 9 ++ writeSlot 0x0d 3 0 ++ writeSlot 0x0d 2 (BitVec.ofNat 32 (0x300000 + linkTag nonce)) ++
  writeSlot 0x0d 1 0x52574732 ++
  [select 0x0d 0, .csr 12 wclAddr, amkTcs 0x0d 1 9 .next] ++ finish req

private def rwgMute : List Instr :=
  -- PDM source 1 is hard zero, independently for all four RF ports.
  -- Clear only DDS TX_ENABLE[19:16]; the mask writes no IO_UPDATE strobe.
  [.clo 0x22 0x1111 .next] ++ loadWord 6 0x000f0000 ++
    [.nop .next, amkTcs 0x20 6 0 .next]

private def rwgCheck : List Instr :=
  rwgMute ++
    writeSlot 0x2b 0 0 ++ writeSlot 0x2a 0 0x11000000 ++
    loadWord 6 1 ++ loadWord 7 1 ++ [.nop .next, sbgTrigger 6 7, .nop .pause, .nop .pause] ++
    [.csr 9 0x22, .csr 11 0x20, .csr 12 0x2b, .csr 13 0x2a] ++ finish 0x5257

/-- Preserve the calibrated marker delays used for the WCL measurement. -/
private def markerWait (n : Nat) : List Instr :=
  if n < 11 then List.replicate n (.nop .next)
  else writeWord timAddr (BitVec.ofNat 32 (n - 1)) ++ [.nop .hold]

private def markerBody (master : Bool) (settle : Nat) : List Instr :=
  if master then [.glo 16 7] ++ markerWait (settle + 2500 + 7)
  else markerWait settle ++ [.glo 16 11] ++ markerWait 2499 ++ [.glo 16 3] ++ markerWait 7

private def markerImage (master : Bool) (packed : Nat) : Except String (List Instr) := do
  let settle := packed / 1024
  if 0 < settle && settle ≤ 5000000 then
    return epochShot master 3 (packed % 1024) (markerBody master settle)
  else throw "marker settle must be 1–5,000,000 cycles"

/-- Dedicated acceptance images. RWG-specific effects are tested by bus readback. -/
private def busImage (mode : String) (parameter : Nat) : Except String (List Instr) := do
  match mode with
    | "hw-smoke" =>
      if 0 < parameter && parameter ≤ 65535 then pure (smoke parameter)
      else throw "hw-smoke count must be 1–65535"
    | "hw-cliff-rwg" =>
      if parameter / 1024 ≤ 1024 then pure (cliffRwg (parameter / 1024) (parameter % 1024))
      else throw "hw-cliff-rwg park must be at most 1024 cycles"
    | "hw-cliff-master" =>
      if 2 ≤ parameter / 1024 && parameter / 1024 ≤ 13 then
        pure (cliffMaster (parameter / 1024) (parameter % 1024))
      else throw "hw-cliff-master remote must be 2–13"
    | "hw-inshot-rwg" =>
      if parameter / 1024 ≤ 1024 then pure (inshotRwg (parameter / 1024) (parameter % 1024))
      else throw "hw-inshot-rwg park must be at most 1024 cycles"
    | "hw-inshot-master" =>
      if 2 ≤ parameter / 1024 && parameter / 1024 ≤ 13 then
        pure (inshotMaster (parameter / 1024) (parameter % 1024))
      else throw "hw-inshot-master remote must be 2–13"
    | "hw-link-master" =>
      if 2 ≤ parameter / 2048 && parameter / 2048 ≤ 13 then
        pure (linkMaster (parameter / 2048) (parameter % 1024) (128 * (parameter / 1024 % 2)))
      else throw "hw-link-master remote must be 2–13"
    | "hw-link-rwg" =>
      if parameter < 1024 then pure (linkRwg parameter)
      else throw "hw-link-rwg nonce must be below 1024"
    | "hw-rwg-mute" =>
      if parameter == 0 then pure rwgMute else throw "hw-rwg-mute takes 0"
    | "hw-rwg-check" =>
      if parameter == 0 then pure rwgCheck else throw "hw-rwg-check takes 0"
    | _ => throw s!"unknown hardware probe template {mode}"

private def pause (n : Nat) : List Instr := List.replicate n (.nop .pause)

-- All POF/FTE/FT*/APE/AP* banks use the FTE selector.
private def selectTone (i : Nat) : Instr := select 0x25 (BitVec.ofNat 8 i)
private def lowA : BitVec 20 := 41943
private def highA : BitVec 20 := 78643

private def off : List Instr :=
  [.clo 0x22 0x1111 .next, .clo 0x20 0 .next] ++ pause 3

private def gateOff : List Instr :=
  off ++ [selectTone 0, .clo 0x2b 0 .next, amkNibbleTcs 0x21 0x10 1 .next] ++ pause 2

private def mark (pin : Nat) : Word := (1 : Word) <<< (16 + pin)

private def selectGpio (pin : Nat) : List Instr :=
  loadWord 6 ((1 : Word) <<< pin) ++ [.nop .next, amkTcs 0x18 6 0 .next,
    select 0x19 0, amkTcs 0x19 6 0 .next]

private def digital (pin nonce : Nat) : List Instr :=
  off ++ selectGpio pin ++
    loadWord 6 (mark pin) ++ [.nop .next, amkTcs 0x21 6 0 .next] ++ pause 2 ++
    [amkTcs 0x21 6 6 .next] ++ pause 22 ++
    [amkTcs 0x21 6 0 .next] ++ finish (BitVec.ofNat 20 (0x59100 + nonce))

/-- RF0 DDS SPI writes use the existing ARM/OASM RF0 wiring and profile layout.
PDM remains hard-zero during this setup. -/
private def ddsWrite (register first second third size : Nat) : List Instr :=
  writeSlot 0x16 4 2 ++ writeSlot 0x16 3 (BitVec.ofNat 32 (register * 2^24 + first)) ++
  writeSlot 0x16 2 (BitVec.ofNat 32 second) ++ writeSlot 0x16 1 (BitVec.ofNat 32 third) ++
  writeSlot 0x16 5 (BitVec.ofNat 32 (3 * 2^30 + 2^20 + 0xff00 + 8 * (1 + size))) ++
  pause 43 ++ [.clo 0x20 8 .next] ++ pause 2

private def setupRf : List Instr :=
  off ++ ddsWrite 0 0x006020 0x02000000 0 4 ++
  ddsWrite 14 0x08ff00 0 0 8 ++
  -- RF0 association and gain; configurations without -M keep SBGs 0–31.
  writeSlot 0x23 0 1 ++ writeSlot 0x23 1 0 ++ writeSlot 0x23 2 0 ++ writeSlot 0x23 3 0 ++
  [select 0x23 17, amkNibbleTcs 0x23 0xf0 0 .next] ++
  (List.range 32).flatMap (fun i =>
    [selectTone i, .clo 0x2b 0 .next] ++ writeWord 0x2a 0x11000000) ++
  [selectTone 0] ++ writeWord 0x25 0x11000010 ++ writeWord 0x26 0x33333333 ++
  [.clo 0x24 0 .next, amkNibbleTcs 0x21 0x10 1 .next] ++ pause 3 ++ off ++ finish 0x59000

/-- Gap zero selects a single plateau. Otherwise the second commit follows the
first by gap issue slots, with the first AP0 rewrite at gap minus two.
The independent guard scan touches AP0 at age gap and strobes again at age 24. -/
private def shot (pin gap nonce : Nat) (postWrite : Bool) : List Instr :=
  off ++ selectGpio pin ++
  [selectTone 0, .clo 0x2b 0 .next, amkNibbleTcs 0x21 0x10 1 .next] ++ pause 3 ++
  [.clo 0x2b (if gap = 0 then highA else lowA) .next] ++
  loadWord 6 (mark pin ||| 1) ++ loadWord 7 (mark pin) ++
  [.clo 0x22 0x1110 .next] ++ pause 80 ++
  [.csr 9 0x22, .csr 11 0x20, .csr 12 0x2b, .csr 13 0x26] ++
  [sbgTrigger 6 6] ++
  (if gap = 0 then pause 24 else
    let writeAge := if postWrite then gap else gap - 2
    let nextAge := if postWrite then 24 else gap
    List.replicate (writeAge - 1) (.nop .next) ++ [.clo 0x2b highA .next] ++
    List.replicate (nextAge - writeAge - 1) (.nop .next) ++
    [sbgTrigger 6 6] ++ pause 24) ++
  [.clo 0x2b 0 .next] ++ pause 2 ++ [amkNibbleTcs 0x21 0x10 1 .next] ++
  [amkTcs 0x21 7 0 .next] ++ pause 14 ++ gateOff ++ finish (BitVec.ofNat 20 (0x59200 + nonce))

private def nops (n : Nat) : List Instr := List.replicate n (.nop .next)

private def waitSlots (n : Nat) : List Instr := pause (n / 7) ++ nops (n % 7)

private def pulseWidth (paired : Bool) : Nat := if paired then 64 else 168

private def phaseReadback : List Instr :=
  [.csr 9 0x22, .csr 11 0x20, .csr 12 0x2b, .csr 13 0x26, .csr 14 0x25]

/-- AP0 is written three issue slots before each following combined commit.
The same list of offsets is used for the schedule checker. -/
private def ap0Stage (slots : Nat) (a : BitVec 20) : List Instr :=
  waitSlots (slots - 3) ++ [.clo 0x2b a .next] ++ nops 2

private def mixedBody (period : Nat) (paired : Bool) : List Instr :=
  let width := pulseWidth paired
  let rise := sbgTrigger 6 6
  let fall := sbgTrigger 6 7
  [rise] ++ ap0Stage (width - 1) 0 ++ [fall] ++
  if paired then
    ap0Stage (period - width - 1) highA ++ [rise] ++ ap0Stage (width - 1) 0 ++ [fall]
  else []

private def ap0Ready (hold : Nat) (xs : List Instr) : Bool := Id.run do
  let mut time := 0
  let mut ready := 0
  for inst in xs do
    match inst with
    | .clo a _ .next => if a == ap0Addr && time < ready then return false
    | .amk a (.reg _) (.reg _) .next =>
      if a == sbgAddr then
        if time < ready then return false
        ready := time + hold
    | _ => pure ()
    time := time + (if inst == .nop .pause then 7 else 1)
  return true

private def mixedEdges (pin period : Nat) (paired reload : Bool) : List Instr :=
  off ++ selectGpio pin ++ [selectTone 0] ++
  writeWord 0x25 (if reload then 0x11000010 else 0x00000000) ++
  [.clo 0x24 0 .next, .clo 0x2b 0 .next, amkNibbleTcs 0x21 0x10 1 .next] ++ pause 3 ++
  [.clo 0x2b highA .next] ++ loadWord 6 (mark pin ||| 1) ++ loadWord 7 1 ++
  [.clo 0x22 0x1110 .next] ++ pause 80 ++ phaseReadback ++
  mixedBody period paired ++ pause 24 ++ gateOff ++ finish 0x59300

/-- In this image each mark issues one slot before the PDM write. SBG
parameters remain unchanged between the two RF pulses. -/
private def pdmEdges (pin period : Nat) : List Instr :=
  let width := pulseWidth true
  let rise : List Instr := [amkTcs 0x21 6 6 .next, .clo 0x22 0x1110 .next]
  let fall : List Instr := [amkTcs 0x21 6 0 .next, .clo 0x22 0x1111 .next]
  off ++ selectGpio pin ++ [selectTone 0] ++ writeWord 0x25 0x00000000 ++
  [.clo 0x24 0 .next, .clo 0x2b highA .next, amkNibbleTcs 0x21 0x10 1 .next] ++ pause 80 ++
  phaseReadback ++
  loadWord 6 (mark pin) ++ [.nop .next] ++ rise ++ waitSlots (width - 2) ++ fall ++
  waitSlots (period - width - 2) ++ rise ++ waitSlots (width - 2) ++ fall ++
  pause 24 ++ gateOff ++ finish 0x59300

private def masterMask (pin : Nat) : Reg :=
  BitVec.ofNat 8 (16 * 2^(pin % 2) + pin / 2)

private def masterPulse (pin : Nat) : List Instr :=
  let mask := masterMask pin
  [ttlNibble mask mask .next] ++ waitSlots 167 ++ [ttlNibble mask 0 .next]

/-- The bench needs an explicit DIR write even when its readback is zero.
The host checks that this group is already configured for output. -/
private def masterLine (pin : Nat) : List Instr :=
  loadWord 6 (BitVec.ofNat 32 (255 * 2^(8 * (pin / 8)))) ++
    [select 0x19 0, amkTcs 0x19 6 0 .next, ttlNibble (masterMask pin) 0 .next] ++
    waitSlots 100 ++ masterPulse pin ++ finish 0x59400

private def crossMaster (pin nonce : Nat) : List Instr :=
  [ttlNibble (masterMask pin) 0 .next] ++ epochMasterWithPad 3 nonce (waitSlots 900) ++
    masterPulse pin ++ finish (epochCode nonce)

/-- Only a matching SCP code can resume the RF commit. With no wake,
the already-committed zero amplitude remains active. -/
private def crossRwg (nonce : Nat) : List Instr :=
  let code := epochCode nonce
  -- codedHoldWords uses TCS 6 to clear EXC.
  let commit := sbgTrigger 7 7
  off ++ [selectTone 0] ++ writeWord 0x25 0x11000010 ++
    [.clo 0x24 0 .next, .clo 0x2b 0 .next] ++ loadWord 7 1 ++ nops 1 ++
    [commit] ++ pause 3 ++ [.clo 0x2b highA .next, .clo 0x22 0x1110 .next] ++
    pause 80 ++ phaseReadback ++ writeSlot scpAddr 1 0 ++ codedHoldWords code ++
    [commit] ++ ap0Stage 167 0 ++ [commit] ++ pause 4 ++ gateOff ++
    [select scpAddr 3, .nop .pause, .csr 15 scpAddr] ++ finish code

private def preloadTone (tone : Reg) : List Instr :=
  [selectTone tone.toNat, .clo 0x24 0 .next] ++
    writeWord 0x25 0x11000010 ++ writeWord 0x26 0 ++ writeWord 0x2a 0x11000000 ++ [.clo 0x2b highA .next]

/-- Recorded preload with all RF ports hard-zero during setup. -/
private def prepareRf : List Instr :=
  [.clo 0x22 0x1111 .next] ++ pause 2 ++ preloadTone 0 ++ preloadTone 32 ++
    loadWord 6 0x11 ++ [.nop .next, sbgTrigger 6 6] ++ pause 2

private def preloadProbe : List Instr :=
  prepareRf ++
  [select 0x25 0, .nop .pause, .csr 11 0x26, .csr 12 0x2b,
   select 0x25 32, .nop .pause, .csr 13 0x26, .csr 14 0x2b,
   .clo 0x2b 0 .next, select 0x25 0, .clo 0x2b 0 .next,
   .nop .pause, sbgTrigger 6 6, .nop .pause, .nop .pause] ++ finish 0x59410

/-- Opt in to the common-epoch images without changing legacy packed requests.
Payload fields are AP0[34:15], off cycles[14:10], and epoch nonce[9:0]. -/
private def calibrationFlag : Nat := 2^40
private def calibrationWidth : Nat := 200
private def phaseFt0 : Word := BitVec.ofNat 32 ((53 * 2^32 + 125) / 250)
private def edgeFt0 : Word := BitVec.ofNat 32 ((50 * 2^32 + 125) / 250)

private inductive PhaseMode | continuous | reload deriving DecidableEq

private inductive Calibration
  | edge | sbg | pdm
  deriving DecidableEq

private def calibrationCommit : Instr := sbgTrigger 7 7

private def calibrationSetup (amp : BitVec 20) (kind : Calibration)
    (phase : PhaseMode := .continuous) : List Instr :=
  off ++ [selectTone 0] ++ writeWord 0x25 (0x11000000 ||| (if phase == .reload then 0x10 else 0)) ++
  writeWord 0x26 (if kind = .edge then edgeFt0 else phaseFt0) ++ writeWord 0x2a 0x11000000 ++
  [.clo 0x24 0 .next, .clo 0x2b (if kind = .pdm then amp else 0) .next] ++
  loadWord 7 1 ++ [.nop .next, calibrationCommit] ++ pause 3 ++
  (if kind = .pdm then nops 2 else [.clo 0x2b amp .next, .clo 0x22 0x1110 .next]) ++ pause 3

private def calibrationShutdown : List Instr :=
  off ++ [.clo 0x2b 0 .next] ++ nops 2 ++ [calibrationCommit] ++ pause 3

/-- Host cleanup can run directly while the ICH is parked. Hard-zero PDM
and DDS before clearing and latching every AP0 bank. -/
private def calibrationCleanup : List Instr :=
  [.clo rsmAddr 0 .next] ++ writeWord 0x22 0x1111 ++ writeWord 0x20 0 ++ pause 3 ++
    (List.range 128).flatMap (fun tone => [selectTone tone] ++ writeWord 0x2b 0) ++
    loadWord 7 0x1111 ++ nops 1 ++ [calibrationCommit] ++ pause 3 ++ [selectTone 0]

private def calibrationBursts (amp : BitVec 20) (gap : Nat) (phase : PhaseMode) :
    Calibration → List Instr
  | .edge =>
    let flatTop := match phase with
      | .continuous => ap0Stage (calibrationWidth - 1) 0
      | .reload =>
        -- Start with POF=0 and reload on the rising strobe. After the hold,
        -- clear FTE[4] at ages 21/22 so the falling strobe only applies AP0=0.
        waitSlots 20 ++ writeWord 0x25 0x11000000 ++ ap0Stage (calibrationWidth - 23) 0
    [calibrationCommit] ++ flatTop ++ [calibrationCommit]
  | .sbg =>
    [calibrationCommit] ++ ap0Stage (calibrationWidth - 1) 0 ++ [calibrationCommit] ++
    ap0Stage (gap - 1) amp ++ [calibrationCommit] ++
    ap0Stage (calibrationWidth - 1) 0 ++ [calibrationCommit]
  | .pdm =>
    let enable : Instr := .clo 0x22 0x1110 .next
    let mute : Instr := .clo 0x22 0x1111 .next
    [enable] ++ waitSlots (calibrationWidth - 1) ++ [mute] ++ waitSlots (gap - 1) ++
    [enable] ++ waitSlots (calibrationWidth - 1) ++ [mute]

private def calibrationSlots : List Instr → Nat
  | [] => 0
  | .nop .pause :: tail => 7 + calibrationSlots tail
  | _ :: tail => 1 + calibrationSlots tail

/-- Both conditional jumps must fall through. A TIM fallback or an invalid
COD jumps to the disarmed park before the first RF enable. The host clears
COD before arming and verifies the initial mute. -/
private def calibrationWakeGuard (nonce : Nat) : List Instr :=
  [.glo 6 (epochCode nonce), .nop .next,
   .alu .neq 5 (.reg 14) (.reg 6), .alu .neq 4 (.reg 13) (.reg 0),
   relativeJump 5 3, relativeJump 4 2, relativeJump 1 3,
   .clo rsmAddr 0 .next, .nop .hold]

/-- Calibrate between the Master's next issue after wake transmission and
the RWG's first post-wake issue. The receiver reads EXC and COD in ten
slots. Its successful in-image guard costs 4 + 7 + 7 + 10 slots. -/
private def calibrationMarkerAt : Nat :=
  10 + (4 + 7 + 7 + 10) + calibrationSlots (calibrationSetup 0 .edge)

private theorem calibrationSetup_aligned :
    calibrationSlots (calibrationSetup 0 .edge) = calibrationSlots (calibrationSetup 0 .sbg) ∧
    calibrationSlots (calibrationSetup 0 .edge) = calibrationSlots (calibrationSetup 0 .pdm) ∧
    calibrationSlots (calibrationSetup 0 .edge) = calibrationSlots (calibrationSetup 0 .edge .reload) ∧
    calibrationSlots (calibrationBursts 0 0 .reload .edge) =
      calibrationSlots (calibrationBursts 0 0 .continuous .edge) := by
  decide

private def calibrationMaster (nonce : Nat) : List Instr :=
  let mask := masterMask 2
  epochShot true 3 nonce
    ([ttlNibble mask 0 .next] ++ waitSlots (calibrationMarkerAt - 1) ++
     [ttlNibble mask mask .next] ++ waitSlots (calibrationWidth - 1) ++ [ttlNibble mask 0 .next])

private def calibrationRwg (kind : Calibration) (amp : BitVec 20) (gap nonce : Nat)
    (phase : PhaseMode := .continuous) : Except String (List Instr) := do
  -- Give the last measured edge its own settling window before applying
  -- the independent PDM hard mute in the shutdown sequence.
  let body := calibrationSetup amp kind phase ++ calibrationBursts amp gap phase kind ++
    pause 8 ++ calibrationShutdown
  if !(ap0Ready 14 body) then
    throw "calibration AP0 staging violates the 14-cycle SBG hold"
  return epochShot false 3 nonce (calibrationWakeGuard nonce ++ body)

private def compileCalibration (mode : String) (payload : Nat) : Except String (List Instr) := do
  if mode == "hw-scope-clean" then
    if payload = 0 then return calibrationCleanup
    else throw "calibration cleanup takes a zero payload"
  let amp := payload / 32768
  let gap := (payload / 1024) % 32
  let nonce := payload % 1024
  if !(0 < amp && amp ≤ highA.toNat) then
    throw "calibration AP0 must be positive and at most 0.15 FS"
  match mode with
  | "hw-scope-cross-master" =>
    if gap = 0 then return calibrationMaster nonce
    else throw "calibration Master marker requires a zero gap field"
  | "hw-scope-cross-rwg" | "hw-scope-cross-rwg-reload" | "hw-scope-fall-skew" =>
    let phase := if mode == "hw-scope-cross-rwg-reload" then PhaseMode.reload else .continuous
    if gap = 0 then calibrationRwg .edge (BitVec.ofNat 20 amp) gap nonce phase
    else throw "calibration edge pulse requires a zero gap field"
  | "hw-scope-phase-sbg" | "hw-scope-phase-pdm" =>
    if 17 ≤ gap && gap ≤ 23 && gap % 5 != 0 then
      calibrationRwg (if mode == "hw-scope-phase-pdm" then .pdm else .sbg) (BitVec.ofNat 20 amp) gap nonce
    else throw "53 MHz phase calibration requires off_cycles in 17–23, excluding 20"
  | _ => throw s!"unknown common-epoch calibration template {mode}"

private def scopeImage (mode : String) (packed : Nat) : Except String (List Instr) := do
  if packed ≥ calibrationFlag then
    return ← compileCalibration mode (packed - calibrationFlag)
  let pin := (packed / 32) % 2
  let gap := packed % 32
  let nonce := packed / 64
  if !mode.startsWith "hw-scope-cross-" && nonce ≥ 64 then throw "scope nonce must be below 64"
  match mode with
    | "hw-scope-init" => pure setupRf
    | "hw-scope-clean" => pure gateOff
    | "hw-scope-master-line" =>
      if packed < 32 then pure (masterLine packed)
      else throw "Master TTL pin must be below 32"
    | "hw-scope-cross-master" =>
      if packed / 1024 < 32 then pure (crossMaster (packed / 1024) (packed % 1024))
      else throw "Master TTL pin must be below 32"
    | "hw-scope-cross-rwg" =>
      if packed < 1024 then pure (crossRwg packed) else throw "cross nonce must be below 1024"
    | "hw-scope-digital" => pure (digital pin nonce)
    | "hw-scope-fall" =>
      if ap0Ready 12 (mixedBody 0 false) then pure (mixedEdges pin 0 false true)
      else throw "invalid falling-edge schedule"
    | "hw-scope-phase-reset" | "hw-scope-phase-sbg" | "hw-scope-phase-pdm" =>
      if gap < 5 then
        let period := 150 + gap
        if mode == "hw-scope-phase-pdm" then pure (pdmEdges pin period)
        else if ap0Ready 12 (mixedBody period true) then
          pure (mixedEdges pin period true (mode == "hw-scope-phase-reset"))
        else throw "invalid SBG phase schedule"
      else throw "phase residue must be 0–4"
    | "hw-scope-rf" | "hw-scope-guard" =>
      if gap = 0 || (6 ≤ gap && gap ≤ 20) then pure (shot pin gap nonce (mode == "hw-scope-guard"))
      else throw "scope gap must be zero or 6–20 cycles"
    | _ => throw s!"unknown calibration template {mode}"


def compile (mode : String) (arg : Nat) : Except String (Array Word) := do
  let code ← match mode with
    | "hw-mot-preload" => if arg == 0 then pure preloadProbe else throw "preload takes 0"
    | "hw-mot-master" => markerImage true arg
    | "hw-mot-rwg" => markerImage false arg
    | _ => if mode.startsWith "hw-scope-" then scopeImage mode arg else busImage mode arg
  return code.toArray.map encode

def sha256Hex (words : Array Word) : String := CatSeq.Artifact.sha256Hex words

-- CHASSIS2_CALIBRATION §7. The count and the big-endian digest lock each image.
private def golden : List (String × Nat × Nat × String) := [
    ("hw-mot-preload", 0, 46, "f9ab3127648df00d5ee3daaee151d9cd1c4c60e2c0179f7f1933e989cebcefe3"),
    ("hw-mot-master", 102400, 243, "3d52593c1d0f2c1192348967491349d272a54a355694d8c3717d5e2c96c5b7ec"),
    ("hw-mot-rwg", 102400, 42, "4f5899d4a205d00172a4fe3e37a24a9e660142b884f6042070ef8fde5300a3f4"),
    ("hw-scope-init", 0, 288, "e5ff0ca415affa94da2f76df51166f97de847b2919f7eeafec8629d2dec16456"),
    ("hw-scope-clean", 0, 10, "447db7ce634250b1888940ae910b41842b5b30673b8889fd383b40bc67fcccf3"),
    ("hw-scope-master-line", 2, 56, "47464b2ad9669f95b2dff866dfdc1bc7c5c1f47e2f52dac2c9deb50c19ed067a"),
    ("hw-scope-cross-master", 2049, 193, "00ff2e1636b0b5c92640c1d9c01455b09eeb3a3b6da3573584d20c7d33e5df9a"),
    ("hw-scope-cross-rwg", 1, 166, "cda8412ae0423a5eccd6f02bfd99fd794f5cbd9fe11fb36ea4c5b3fcb7bace16"),
    ("hw-scope-digital", 0, 45, "cb6b3b07b2403dae03b4b1be481a6509e324d3f7ef5f29ea8c7c335ed6ba9f9a"),
    ("hw-scope-fall", 0, 180, "7d1150aed0f974470ad6af40c2c00e3902b8e41287337d71f489755980785fbd"),
    ("hw-scope-phase-reset", 0, 202, "87a1f8f5b64515029adc4ff81fdd85025c8043b73deefe6835cf1e5211a55720"),
    ("hw-scope-phase-sbg", 0, 202, "39a434f61ed7c6a9927453280b3dd88c5c057b6658a3b44b0d4a5fd016d5c5d0"),
    ("hw-scope-phase-pdm", 0, 191, "e5069a7a9de5422e30c6fa02832e4f1037d82ee9c2706ae17852ea8a4d2ea649"),
    ("hw-scope-rf", 14, 179, "9ed2ca7910e161ce8dbc63fb4cfbd0c8d02504a9e25a74eab48cca5fab0c31ef"),
    ("hw-scope-guard", 14, 189, "9b9a6d7581a162d4ba27cd21695f845136681c3ba9184cec3c8d5f4ffc287d89"),
    ("hw-smoke", 5, 23, "f154b18736edfb52b4c41d41eb836b714b930465f426b14dcfb5a27e59df34b7"),
    ("hw-cliff-rwg", 55296, 79, "329a37709f9beacde3bfe03ee4855732861ad46c9b81a17806ec4a250731f0ff"),
    ("hw-cliff-master", 3072, 93, "6d5f336bc6af7cdc9c2310e5e1f113a49f62f26dafe7ffbef5196a65abe6cd3f"),
    ("hw-inshot-rwg", 46080, 83, "e81127fe15d80bfbcd5938a394c5cdce0ffe5e651b2140e653f0545aef78ae11"),
    ("hw-inshot-master", 3072, 305, "ee749554626f39feb56408865698f6d2b9c7d0483756a0fb7fabd8412ee75f72"),
    ("hw-link-master", 6144, 254, "48c241d8defe850a17c2f915e5ac6657472f9bbafd64c2f84b2136165e3edbcd"),
    ("hw-link-rwg", 0, 36, "8a06ac56bfeaab9fc10946e2eeefd5b59d1854b142c7c402fac68380f0bad941"),
    ("hw-rwg-mute", 0, 5, "c060980d5804a0e5c6ae4e2aec58396900842d277be56627fcf209698298b2f2"),
    ("hw-rwg-check", 0, 27, "1758a355c0b8ea008ed198e412257d0f534a2317bf1fb504b17f5d553ce6b7dd"),
    ("hw-smoke", 1, 23, "2ede0533ae80f059c47d016906f4a8b28bafe0e6acb717053d7ea89b0c232f09")]

#guard sha256Hex #[] == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard golden.all fun (mode,arg,count,hash) =>
  match compile mode arg with
  | .ok ws => ws.size == count && sha256Hex ws == hash
  | .error _ => false

def checkGolden : IO Unit := do
  for (mode,arg,count,hash) in golden do
    match compile mode arg with
    | .error message => throw (IO.userError s!"{mode} {arg}: {message}")
    | .ok words =>
      unless words.size == count && sha256Hex words == hash do
        throw (IO.userError s!"probe byte mismatch for {mode} {arg}")
  IO.println s!"{golden.length} locked probe images verified"

end Tests.Probes
