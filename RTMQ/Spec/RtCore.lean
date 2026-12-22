import RTMQ.Spec.ISA
namespace RTMQ.Spec
-- ISA §Core Architecture; StdCohNode §Pipeline Latency; ground truth §§2–5.
structure CoreState where
  (pc lastIchPc wallClock fetchAt : Nat := 0)
  (lnk rsm stk : Word := 0)
  holdAt : Option Nat := none
  (pendingResume resumeMisaligned : Bool := false)
  -- EXC reads clear flags, never the independent timing fault history.
  (excEnable excFlags : Word := 0)
  tcsMem : Vector Word 4096 := (Vector.replicate 4096 0).set! 1 (-1)
  tcsReady : Vector Nat 4096 := .replicate 4096 0
  (stkWriteReadyAt stkReadReadyAt : Nat := 0)
  gloStaged : Option Reg := none
  chiStaged : Option (CsrAddr × BitVec 12) := none
  selectorReady : Vector Nat 256 := .replicate 256 0
  csrReady : Vector Nat 256 := .replicate 256 0
  cursor : Vector Reg 256 := .replicate 256 0
  (op0 op1 : Word := 0)
  (mulReadyAt divReadyAt : Nat := 0)
def CoreState.excClean (s : CoreState) := s.excEnable == 0 && s.excFlags == 0
structure NodeState (E : Type) extends CoreState where
  ext : E
inductive CsrClass where | numeric | flag | subfile | readOnly deriving DecidableEq
class Peripherals (E : Type) where
  -- Only an explicitly modeled non-timer source may discharge a
  -- masked request here. A timing fault is never discharged.
  cancelOnMask : E → Word → Word → Bool := fun _ _ _ => false
  kind : E → CsrAddr → Option CsrClass
  selector : E → CsrAddr → CsrAddr := fun _ a => a
  get : NodeState E → CsrAddr → Bool → Option Word -- true issues READ, false uses the write latch
  onRead : E → CsrAddr → Option E := fun e _ => some e
  -- Physical latches, excluding the write trigger. No architectural read here.
  high : E → Vector Reg 256 → CsrAddr → BitVec 12 := fun _ _ _ => 0
  stage : E → Vector Reg 256 → CsrAddr → BitVec 12 → E := fun e _ _ _ => e
  put : NodeState E → CsrAddr → Word → Word → (release : Nat) → Option (NodeState E) -- mask and merged value
  settle : NodeState E → Bool → Option (NodeState E) := fun s _ => some s
def bank (s : CoreState) (selector : CsrAddr) := (s.cursor.getD selector.toNat 0).toNat
def tcsIndex (s : CoreState) (r : Reg) (writing : Bool) : Option Nat := do
  if r.toNat < fixedGprLimit then return r.toNat
  guard (s.wallClock ≥ (if writing then s.stkWriteReadyAt else s.stkReadReadyAt))
  let i := s.stk.toNat + r.toNat
  guard (i < tcsCapacity)
  return i
def readTcs (s : CoreState) (r : Reg) (ghi := false) : Option Word := do
  let i ← tcsIndex s r false
  guard (r == 0 || r == 1 || s.wallClock ≥ s.tcsReady.getD i 0 || (ghi && s.gloStaged == some r))
  return if r == 0 then 0 else if r == 1 then -1 else s.tcsMem.getD i 0
def writeTcs (s : NodeState E) (r : Reg) (v : Word) : Option (NodeState E) := do
  guard (r.toNat ≥ 2)
  let i ← tcsIndex s.toCoreState r true
  return {s with tcsMem := s.tcsMem.set! i v, tcsReady := s.tcsReady.set! i (s.wallClock + 1 + tcsGap)}
def resumeAt (s : NodeState E) (t : Nat) (release : Nat := 0) : Option (NodeState E) := do
  guard (!s.resumeMisaligned && t ≥ s.wallClock && t ≥ (← s.holdAt))
  return {s with holdAt := none, pendingResume := false, wallClock := t + release, fetchAt := t + release}
def externalArrival (s : NodeState E) (arrival : Nat) : Option (NodeState E) := do
  guard (arrival ≥ s.wallClock && (s.holdAt.isSome || arrival == s.wallClock))
  return {s with wallClock := arrival, fetchAt := max arrival s.fetchAt}
private def evalArg (s : CoreState) : RegOrImm8 → Option Word
  | .reg r => readTcs s r | .imm i => some (i.signExtend 32)
private def xpVal (x p : BitVec 4) : Word := x.zeroExtend 32 <<< (2 * p.toNat)
def aluValue (op : AluOp) (a b : Word) : Word :=
  let flag (p : Bool) : Word := if p then -1 else 0
  let n := b.toNat % 32
  match op with
  | .and_ => a &&& b | .ian => ~~~a &&& b | .bor => a ||| b | .xor_ => a ^^^ b
  | .sgn => if a.msb then -b else b | .add => a+b | .sub => a-b
  | .cad => flag (a+b < a) | .csb => flag (a < b) | .neq => flag (a != b) | .equ => flag (a == b)
  | .lst => flag (a.slt b) | .lse => flag (a.sle b) | .shl => a <<< n | .shr => a >>> n
  | .rol => a.rotateLeft n | .sar => a.sshiftRight n
private def result (s : CoreState) (op : MulDivOp) : Option Word := do
  let p := s.op0.toNat * s.op1.toNat
  match op with
  | .plo | .phi =>
    guard (s.wallClock ≥ s.mulReadyAt)
    return BitVec.ofNat 32 (if op == .plo then p else p / 2^32)
  | .div | .mod =>
    guard (s.wallClock ≥ s.divReadyAt && s.op1 != 0)
    return if op == .div then s.op0 / s.op1 else s.op0 % s.op1
variable [Peripherals E]
def csrClass (s : NodeState E) (a : CsrAddr) : Option CsrClass :=
  if a == ptrAddr || a == stkAddr then some .numeric else if a == rsmAddr then some .flag
  else if a == excAddr then some .flag
  else if [lnkAddr, faiAddr, macAddr].contains a then some .readOnly else Peripherals.kind s.ext a
def csrValue (s : NodeState E) (a : CsrAddr) (trigger : Bool) : Option Word := do
  let selected := s.selectorReady.getD (Peripherals.selector s.ext a).toNat 0
  guard (!trigger || s.wallClock ≥ max selected (s.csrReady.getD a.toNat 0))
  if a == ptrAddr then return BitVec.ofNat 32 (if s.holdAt.isSome then s.lastIchPc else s.pc)
  if a == excAddr then return if trigger then s.excFlags else s.excEnable
  if a == lnkAddr then return s.lnk
  if a == stkAddr then return s.stk
  if a == rsmAddr then return s.rsm ||| (if trigger && s.holdAt.isSome then 1 else 0)
  Peripherals.get s a trigger
private def readCsr (s : NodeState E) (a : CsrAddr) : Option (Word × NodeState E) := do
  let v ← csrValue s a true
  if a == excAddr then return (v,{s with excFlags := 0})
  if a.toNat ≤ stkAddr.toNat then return (v,s)
  return (v,{s with ext := ← Peripherals.onRead s.ext a})
def masked (old mask value : Word) := (old &&& ~~~mask) ||| (value &&& mask)
private def commit (s : NodeState E) (a : CsrAddr) (mask v : Word) (kind : CsrClass) (release : Nat) : Option (NodeState E) := do
  let t := s.wallClock + 1
  let s := {s with
    csrReady := s.csrReady.set! a.toNat (t + if kind == .subfile then subfileReadGap else csrGap)}
  if a == ptrAddr then
    guard (v.toNat < ichCapacity)
    return {s with pc := v.toNat, lnk := BitVec.ofNat 32 (s.pc+1)}
  if a == stkAddr then return {s with stk := v, stkWriteReadyAt := t+stkWriteGap, stkReadReadyAt := t+stkReadGap}
  if a == rsmAddr then
    -- ISA §RSM requests a clear. A subsequent HOLD can still see a
    -- stale request (§9 calibration), so no synchronous discharge here.
    let pending := s.pendingResume && (s.resumeMisaligned || !Peripherals.cancelOnMask s.ext s.rsm v)
    let s := {s with rsm := v &&& ~~~1, pendingResume := pending}
    return ← if v.getLsbD 0 then resumeAt s s.wallClock else some s
  if a == excAddr then return {s with excEnable := v}
  Peripherals.put s a mask v release
private def writeCsr (s : NodeState E) (a : CsrAddr) (f : Flow) (mask : Option Word) (v : Word) (release : Nat) :
    Option (NodeState E × Bool) := do
  let kind ← csrClass s a
  -- Only the driver EXC[1] update. No halt or EHN dispatch semantics.
  guard (kind != .readOnly && (a != ptrAddr || f == .pause) &&
    (!(a == excAddr) || (mask == some 2 && f == .next)))
  let m := mask.getD (-1)
  let mode := m.toNat % 4
  if mask.isSome && (if kind == .numeric then mode < 2 else m == 0) then return (s,false)
  let value ← if mask.isNone || (kind == .numeric && mode == 2) then some v else do
    let old ← csrValue s a false
    pure (if kind == .numeric then old + v else masked old m v)
  return (← commit s a m value kind release, a == ptrAddr)
def replaceHigh (v : Word) (hi : BitVec 12) : Word := hi ++ v.truncate 20

/-- High storage is distinct from the WRITE action. A positive ICH
    address has no high bits. References to PTR still require bounds. -/
def retainedHigh (s : NodeState E) (a : CsrAddr) : BitVec 12 :=
  if a == stkAddr then s.stk.extractLsb' 20 12
  else if a == rsmAddr then s.rsm.extractLsb' 20 12
  else if a == ptrAddr then 0
  else Peripherals.high s.ext s.cursor a

def stageHigh (s : NodeState E) (a : CsrAddr) (v : BitVec 12) : NodeState E :=
  {s with
    stk := if a == stkAddr then replaceHigh s.stk v else s.stk
    rsm := if a == rsmAddr then replaceHigh s.rsm v else s.rsm
    ext := Peripherals.stage s.ext s.cursor a v
    chiStaged := some (a,v)}

def Instr.flow : Instr → Flow | .amk _ _ _ f | .clo _ _ f => f | _ => .next
private def issue (s : NodeState E) (i : Instr) (release : Nat := 0) : Option (NodeState E × Bool) := do
  let base := {s with gloStaged := none}
  match i with
  | .clo a v f =>
    -- Forward an adjacent literal (also for write-only destinations).
    -- Interrupted pairs use the destination's own latch, never another CSR's.
    let hi := match s.chiStaged with
      | some (dest, h) => if dest == a then h else retainedHigh s a
      | none => retainedHigh s a
    writeCsr {base with chiStaged := none} a f none (hi ++ v) release
  | .amk a m src f =>
    let base := {base with chiStaged := none}
    -- ISA §NOP assigns all three flow flags to this exact AMK encoding.
    if i == .nop f then return (base,false)
    let mask ← match m with | .xp x p => some (xpVal x p) | .reg r => readTcs s.toCoreState r
    let (v,u) ← match src with
      | .xp x p => some (xpVal x p,base) | .imm n => some (n.signExtend 32,base)
      | .csr r => readCsr base r | .reg r => do pure (← readTcs s.toCoreState r,base)
    writeCsr u a f (some mask) v release
  | .chi a v =>
    guard ((← csrClass s a) != .readOnly && !(a == excAddr))
    return (stageHigh base a v,false)
  | .sfs a target =>
    guard ((← csrClass s a) == .subfile && Peripherals.selector s.ext a == a)
    let b ← match target with | .direct n => some n | .reg r => do pure ((← readTcs s.toCoreState r).extractLsb' 0 8)
    return ({base with
      chiStaged := none, cursor := s.cursor.set! a.toNat b,
      selectorReady := s.selectorReady.set! a.toNat (s.wallClock+1+subfileReadGap)},false)
  | .glo r n => return (← writeTcs {base with gloStaged := some r} r (n.signExtend 32),false)
  | .ghi r n => return (← writeTcs base r (n ++ (← readTcs s.toCoreState r true).extractLsb' 0 20),false)
  | .csr r a =>
    let (v,u) ← readCsr base a
    return (← writeTcs u r v,false)
  | .alu op r a b => return (← writeTcs base r (aluValue op (← evalArg s.toCoreState a) (← evalArg s.toCoreState b)),false)
  | .mulDiv op r => return (← writeTcs base r (← result s.toCoreState op),false)
  | .opl r b => return ({base with
      op0 := ← readTcs s.toCoreState r, op1 := ← evalArg s.toCoreState b,
      mulReadyAt := s.wallClock+1+mulGap, divReadyAt := s.wallClock+1+divGap},false)
-- With waitTimer false, leave a freshly armed hold open to external events.
def stepLocal (s : NodeState E) (i : Instr) (waitTimer : Bool) : Option (NodeState E) := do
  guard (s.holdAt.isNone && !s.resumeMisaligned && s.wallClock == s.fetchAt && s.pc < ichCapacity &&
    !(i.flow == .hold && s.pendingResume))
  let (u,jump) ← issue s i
  let f := i.flow
  -- StdCohNode §Pipeline Latency counts ten cycles for a taken PTR write with P.
  let cost := if jump then ptrJumpCycles else if f == .pause then 1 + pauseExtraCycles else 1
  let t := s.wallClock + cost
  Peripherals.settle {u with
    lastIchPc := s.pc, pc := if jump then u.pc else s.pc+1, fetchAt := t, wallClock := t,
    holdAt := if f == .hold && !u.pendingResume then some (s.wallClock+holdArmCycles) else none} waitTimer
def stepInstr (s : NodeState E) (i : Instr) := stepLocal s i true
def fetchStep (image : Array Word) (s : NodeState E) : Option (NodeState E) := do
  guard (s.pc < ichCapacity)
  stepInstr s (← decode (← image[s.pc]?))
def runImage (image : Array Word) (count : Nat) (s : NodeState E) := count.foldM (fun _ _ => fetchStep image) s
-- External instruction frames issue at arrival without consuming an ICH slot.
def injectRemoteInstr (s : NodeState E) (arrival : Nat) (i : Instr) (release : Nat := 0) : Option (NodeState E) := do
  guard (i.flow == .next)
  let arrived ← Peripherals.settle (← externalArrival s arrival) false
  let (u,jump) ← issue arrived i release
  guard (!jump)
  Peripherals.settle {u with fetchAt := if u.holdAt.isSome then arrival+1 else u.fetchAt} false
end RTMQ.Spec
