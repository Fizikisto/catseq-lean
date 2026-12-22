import RTMQ.Contracts.Layout
import RTMQ.Assembly.Builder

namespace RTMQ.Assembly
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

def send (dst tag hi lo : Reg) : Code Unit := do
  for (bank,r) in [(3,dst),(2,tag),(1,hi),(0,lo)] do
    emit [.sfs frmAddr (.direct bank), amkWriteSubfile frmAddr (.reg r)]

def monitor (tag : Nat) : Code Unit :=
  emit (monitorWords (BitVec.ofNat 20 tag))

def scratch (dest addr : Reg) : Code Unit := do
  emit [.sfs scpAddr (.direct 0),amkWriteSubfile scpAddr (.reg addr) .pause,.nop .next]
  readCSR dest scpAddr

/-- Return the resume label. Timed continuations restore the running
mask after optional tag handling. An empty wake sequence deliberately
retains the protocol mask, e.g. during DA8 boot or Controller restart. -/
def awaitCut (arm wake : List Instr) : Code Nat := do
  emit arm
  finish (.barrierHold ((← here)+1))
  let resume ← here
  emit wake
  return resume

def awaitArmed : Code Unit := discard (awaitCut [] [runningRsm])

def withMonitor (tag : Storage.FrameTag) (body : Code α) : Code α := do
  monitor tag.val
  let out ← body
  awaitArmed
  return out

/-- Wait only on this frame tag. Other deposits, including stop, remain silent. -/
def waitHostCmd (tag : Storage.FrameTag) : Code Unit := do
  withMonitor tag (pure ())

private def gpioBit (pin : Nat) (addr : CsrAddr) (on : Bool) : Instr :=
  let (bit,pair) := RTMQ.IR.bitFields pin
  .amk addr (.xp bit pair) (if on then .xp bit pair else .imm 0) .next

private def prepareEdge (pin : Nat) (rising : Bool) : Code Reg := do
  unless pin < 32 do throw "Flex GPIO pin outside word"
  let ttl : CsrAddr := 0x16
  let dio : CsrAddr := 0x17
  let setBit := gpioBit pin
  let scratch ← slot
  emit [.sfs dio (.direct 0),setBit dio true,.nop .pause]
  readCSR scratch dio
  -- Disable other input notifications without disturbing output pads.
  emit [.amk ttl (.reg scratch) (.imm 0) .next,
        .sfs dio (.direct 1),setBit dio false,
        .sfs dio (.direct 2),setBit dio rising,
        .sfs dio (.direct 3),setBit dio (!rising)]
  return scratch

/-- Single-source waits own and reset the FIFO. Keep the GPIO-only
epilogue unchanged, including TTS before the destructive TEV read. -/
def waitFlexEdge (pin : Nat) (rising : Bool) (stamp : Option Reg) : Code Nat := do
  let scratch ← prepareEdge pin rising
  discard (awaitCut [.clo 0x1b 0 .next,gpioBit pin 0x16 true,lowRsm 0x80]
    [runningRsm,gpioBit pin 0x16 false])
  if let some dst := stamp then readCSR dst 0x1a
  readCSR scratch 0x1b
  return (← get).pending.size

namespace FlexSelect

def mask : BitVec 20 := 0x82

structure Registers where
  generation : Reg
  received : Reg
  expectedPin : Reg
  flag : Reg
  tmp : Reg

/-- A dirty FIFO or an already changed input is an admission failure.
Park without destroying the evidence. The sender must wait until the
subsequent barrier is armed, and keep the frame stable through dispatch. -/
def arm (pin : Nat) (rising : Bool) (tag : Storage.FrameTag) (generation : Reg) :
    Code Registers := do
  emit [lowRsm 0]
  let flag ← prepareEdge pin rising
  let addr ← variableReg (Storage.scratchWord tag 0).val
  let regs : Registers := ⟨generation,← slot,← variableReg (2^pin),flag,← slot⟩
  scratch regs.received addr
  alu .equ flag regs.received (.reg generation)
  readCSR regs.tmp 0x1a
  alu .lst regs.tmp regs.tmp (.imm 0)
  alu .and_ flag flag (.reg regs.tmp)
  let site ← here
  finish (.skipIf flag site true)
  finish .haltHold
  -- CDM shares resume channel 1 with TGM.
  emit [.sfs scpAddr (.direct 2),amkWriteSubfile scpAddr (.imm 0) .next]
  emit (tagMonitorWords (BitVec.ofNat 20 tag.val))
  emit [gpioBit pin 0x16 true,lowRsm mask]
  awaitArmed
  emit [gpioBit pin 0x16 false,.sfs scpAddr (.direct 1),amkWriteSubfile scpAddr (.imm 0) .next]
  scratch regs.received addr
  readCSR flag 0x1a
  alu .lst flag flag (.imm 0)
  return regs

/-- Only reached on a nonempty TTS. Require exactly one event on
the chosen pin and no change to the message generation. -/
def validateEdge (r : Registers) : Code Unit := do
  readCSR r.flag 0x1b
  readCSR r.tmp 0x1a
  alu .equ r.flag r.flag (.reg r.expectedPin)
  alu .lst r.tmp r.tmp (.imm 0)
  alu .and_ r.flag r.flag (.reg r.tmp)
  alu .equ r.tmp r.received (.reg r.generation)
  alu .and_ r.flag r.flag (.reg r.tmp)

def validateMessage (r : Registers) : Code Unit := do
  alu .add r.tmp r.generation (.imm 1)
  alu .equ r.flag r.received (.reg r.tmp)

end FlexSelect

/-- Configure an uninverted Flex input without enabling edge notifications.
    The following edge arm owns the notification mask. -/
def configureFlexInput (caps : FlexCaps) (pin : Nat) : Code Unit := do
  unless pin < min 32 caps.nDio do throw "missing Flex GPIO input"
  emit [.sfs 0x17 (.direct 0),gpioBit pin 0x17 true,
        .sfs 0x17 (.direct 1),gpioBit pin 0x17 false]

end RTMQ.Assembly
