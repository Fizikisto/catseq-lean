import RTMQ.Machine.Words
import RTMQ.Dialect.Board.Rsp
import RTMQ.Profile.Rig

namespace RTMQ.IR
open RTMQ.Spec

inductive MaskUse where
  | mask (src : AmkSrc)
  | source (mask : AmkMask)
  | shared
  | pair (value : Word)

def MaskUse.tailWords (r : Reg) : MaskUse → List Instr
  | .pair v => loadImm (r+1) v
  | _ => []

def MaskUse.width : MaskUse → Nat
  | .pair v => immWidth v
  | _ => 0

def MaskUse.issue (a : CsrAddr) (r : Reg) : MaskUse → Instr
  | .mask src => .amk a (.reg r) src .next
  | .source bits => .amk a bits (.reg r) .next
  | .shared => .amk a (.reg r) (.reg r) .next
  | .pair _ => .amk a (.reg r) (.reg (r+1)) .next

/-- All preparation words issue in one cycle each. The last word is the
    observable action. Port times are measured from that word. -/
structure PeripheralPlan where
  prepare : List Instr
  issue : Instr
  servoAtoms : List (List Instr) := []
  servoWrites : List ServoWrite := []
  stagePort : Option (Fin 4) := none
  strobePorts : BitVec 4 := 0
  updatePorts : BitVec 4 := 0
  sampledCounters : Word := 0
  counterRead : Option (Fin 32) := none
  writeMask : Option Word := none
  scratch : Option (Word × MaskUse × CsrAddr) := none

def PeripheralPlan.words (p : PeripheralPlan) := p.prepare ++ [p.issue]
def PeripheralPlan.cycles (p : PeripheralPlan) := p.prepare.length + 1

def selectBank (a : CsrAddr) (i : Nat) := Instr.sfs a (.direct (BitVec.ofNat 8 i))

/-- One banked literal write. A selector, when needed, is part of the same
    indivisible allocation as the high/low word pair. -/
structure ToneRow where
  lane : Fin 128
  row : Fin 11
  value : Word
  select : Bool

/-- CHI mutates these rows before CLO issues the write trigger. -/
def stagesToneHigh (a : CsrAddr) : Bool := fteAddr ≤ a && a ≤ apeAddr

/-- Only POF and AP0 allow a low-only literal, directly after their lane selector. -/
def ToneRow.narrowLiteral (x : ToneRow) : Bool :=
  (x.row == 0 || x.row == 7) && x.value >>> 20 == 0

def ToneRow.words (x : ToneRow) : List Instr :=
  let addr := pofAddr + BitVec.ofNat 8 x.row.val
  let selector := selectBank fteAddr x.lane
  if x.narrowLiteral then [selector, .clo addr (x.value.truncate 20) .next]
  else if x.select then selector :: writeWord addr x.value
  else writeWord addr x.value

def compactWrite (addr : CsrAddr) (value : Word) : List Instr :=
  if RspOp.compactLiteral addr value then [.clo addr (value.truncate 20) .next] else writeWord addr value

/-- Within a servo transaction the board scheduler fences other servo writes
    and calls. A group selector therefore survives through adjacent fields;
    each coefficient write remains a separately placeable instruction atom. -/
def servoAtoms (bank : Fin 2) (last : Option CsrAddr) : List DspSetting → List (List Instr)
  | [] => []
  | w :: rest =>
    let owner := rspSelector w.reg.addr
    let words := compactWrite w.reg.addr w.value
    (if last == some owner then words else selectBank owner bank :: words) ::
      servoAtoms bank (some owner) rest

/-- Servo writes have no destination register. -/
def RspOp.servoPlan (bank : Fin 2) (anchor : ServoAnchor) (setup : List DspSetting := []) :
    PeripheralPlan :=
  let atoms := servoAtoms bank none setup
  let tailWords := selectBank anchor.addr bank :: compactWrite anchor.addr anchor.value
  let effects := setup.map fun w => ServoWrite.mk bank w.reg.addr (w.value &&& rspFieldMask w.reg.addr)
  { prepare := atoms.flatten ++ tailWords.dropLast
    issue := .clo anchor.addr (anchor.value.truncate 20) .next
    servoAtoms := atoms, servoWrites := effects ++ [⟨bank,anchor.addr,anchor.value⟩] }

theorem RspOp.servo_words (bank : Fin 2) (anchor : ServoAnchor) (setup : List DspSetting) :
    (servoPlan bank anchor setup).words = (servoAtoms bank none setup).flatten ++
      selectBank anchor.addr bank :: compactWrite anchor.addr anchor.value := by
  unfold PeripheralPlan.words servoPlan compactWrite
  simp only [List.append_assoc]
  split <;> rfl

def ServoAnchor.checkedWrites (action : ServoAnchor) (active : Bool)
    (bank : Fin 2) (setup : List DspSetting) : Except String (List ServoWrite) := do
  discard (action.transition active)
  let writes := (RspOp.servoPlan bank action setup).servoWrites
  checkServoOrder writes
  return writes

theorem RspOp.releaseCycles_eq_plan (bank : Fin 2) (route : Word) :
    releaseCycles route = (servoPlan bank (.route route)).cycles := by
  unfold releaseCycles PeripheralPlan.cycles servoPlan compactWrite
  simp only [ServoAnchor.addr]
  split <;> rename_i h <;> simp only [h,↓reduceIte] <;> rfl

def PeripheralPlan.splitMask (p : PeripheralPlan) :=
  p.scratch.filter fun _ => !p.prepare.isEmpty

def PeripheralPlan.stageMask (p : PeripheralPlan) (r : Reg) (m : Word) (u : MaskUse)
    (a : CsrAddr) : PeripheralPlan :=
  {p with prepare := loadImm r m ++ u.tailWords r ++ [.nop .next]
          issue := u.issue a r, scratch := some (m,u,a)}

def PeripheralPlan.withScratch (p : PeripheralPlan) (scratch : Reg) : PeripheralPlan :=
  match p.splitMask with
  | none => p
  | some (m,u,a) => p.stageMask scratch m u a

/-- A fragment refers to a checked board operation, not to user-supplied machine words. -/
inductive PeripheralPart
  | setup (offset length : Nat)
  | issue

def PeripheralPart.plan (part : PeripheralPart) (p : PeripheralPlan) : Option PeripheralPlan := do
  match part with
  | .issue => return {p with prepare := []}
  | .setup offset length =>
    guard (0 < length && offset+length ≤ p.prepare.length)
    let words := (p.prepare.drop offset).take length
    return {prepare := words.dropLast,issue := ← words.getLast?}

/-- Times in the plan are relative to the first preparation word. A release
    time is the first legal consumer cycle, including the intervening gap. -/
inductive PeripheralResource
  | csr (a : CsrAddr) | selector (a : CsrAddr) | counter (channel : Fin 32)
  | tonePort (port : Fin 4) | strobePort (port : Fin 4)
  deriving DecidableEq

structure AccessTime where
  resource : PeripheralResource
  cycle : Nat

structure PeripheralTiming where
  needs : List AccessTime := []
  releases : List AccessTime := []

private def readGap (k : BoardKind) (a : CsrAddr) :=
  let subfile := a == frmAddr || match k with
    | .master => a == ctrAddr
    | .rwg _ => pofAddr ≤ a && a ≤ ap3Addr
    | .rsp => rspSubfile a
    | .flex _ => true
  if subfile then subfileReadGap else csrGap

def PeripheralPlan.timing (p : PeripheralPlan) (k : BoardKind) : PeripheralTiming := Id.run do
  let mut needs := []
  let mut releases := []
  for (word,t) in p.words.zipIdx do
    match word with
    | .csr _ a =>
      needs := ⟨.csr a,t⟩ :: ⟨.selector (match k with | .rsp => rspSelector a | _ => a),t⟩ :: needs
      if let some ch := p.counterRead then needs := ⟨.counter ch,t⟩ :: needs
    | .sfs a _ => releases := ⟨.selector a,t+1+subfileReadGap⟩ :: releases
    | .chi a _ =>
      if stagesToneHigh a then
        if let some port := p.stagePort then needs := ⟨.tonePort port,t⟩ :: needs
    | .clo a .. | .amk a .. =>
      if a != ptrAddr && p.writeMask != some 0 then
        releases := ⟨.csr a,t+1+readGap k a⟩ :: releases
        if let some port := p.stagePort then needs := ⟨.tonePort port,t⟩ :: needs
    | _ => pure ()
  let t := p.prepare.length
  for port in List.finRange 4 do
    if p.strobePorts.getLsbD port then
      needs := ⟨.strobePort port,t⟩ :: needs
      releases := ⟨.strobePort port,t+parUpdCycles⟩ :: releases
    if p.updatePorts.getLsbD port then releases := ⟨.tonePort port,t+parUpdCycles⟩ :: releases
  if p.sampledCounters != 0 then
    for ch in List.finRange 32 do
      if p.sampledCounters.getLsbD ch then releases := ⟨.counter ch,t+1+csmCtrGap⟩ :: releases
  return ⟨needs,releases⟩

end RTMQ.IR
