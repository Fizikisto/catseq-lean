import RTMQ.Conversion.FuncToMachine.RTFuncCompiler
import Conversion.CatSeqToRTMQ.Device.Commit
import Conversion.CatSeqToRTMQ.Device.Resolution

namespace CatSeq
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

abbrev VReg := Value

inductive RtVal (α : Type) where
  | const (value : α)
  | reg (source : VReg)
  deriving DecidableEq

instance : Coe Freq (RtVal Freq) := ⟨.const⟩
instance : Coe Amp (RtVal Amp) := ⟨.const⟩
instance : Coe Phase (RtVal Phase) := ⟨.const⟩
instance : Coe (BitVec 20) (RtVal (BitVec 20)) := ⟨.const⟩
instance : Coe UInt32 (RtVal UInt32) := ⟨.const⟩
instance : Coe VReg (RtVal α) := ⟨.reg⟩

structure SymbolicTone where
  freq : RtVal Freq
  amp : RtVal Amp
  phase : RtVal Phase
  phaseReset : Bool := false
  deriving DecidableEq

def SymbolicTone.input (t : ToneState SymbolicTone SymbolicTone) (finish : Bool) :
    Except String SymbolicTone :=
  match finish,t with
  | false, .held x | true, .segment x => .ok x
  | true, _ => .error "no evolving ramp to stop"
  | false, _ => .error "expected steady tone"

abbrev SymbolicFrame := SbgFrame (ToneState SymbolicTone SymbolicTone)

/-- Register-valued expressions and amplitude assumptions needed for
operand lowering. The shared device state owns all physical transitions. -/
structure FunctionOperands where
  device : Device.State := {unknown := 0x7777}
  active : Std.TreeMap (Fin 128) SymbolicFrame := {}
  staged : List (Fin 128 × SymbolicFrame) := []
  protectedPorts : List (Fin 4) := []
  previouslyClosed : BitVec 4 := 0
  ampBounds : List (Fin 128 × Nat) := []

/-- Only a commit promotes pending values. A same-tick logical anchor
can affect patch inheritance without making its words active. -/
def FunctionOperands.frame (sh : FunctionOperands) (idx : Fin 128) :=
  sh.active[idx]?.getD {}

def FunctionOperands.stage (s : FunctionOperands) (i : Fin 128) (t : SymbolicFrame) : FunctionOperands :=
  {s with staged := (i,t) :: s.staged.filter (·.1 != i)}

def FunctionOperands.capture (s : FunctionOperands) (ports : BitVec 4) : FunctionOperands :=
  let (captured,pending) := s.staged.partition fun (i,_) => ports.getLsbD (i.val/32)
  captured.foldl (init := {s with staged := pending}) fun sh (i,v) =>
    {sh with active := sh.active.insert i v}

theorem FunctionOperands.stage_unchanged (s : FunctionOperands) (i j : Fin 128)
    (v : SymbolicFrame) : ((s.stage i v).frame j) = s.frame j := rfl

theorem FunctionOperands.capture_one (s : FunctionOperands) (empty : s.staged = [])
    (v : SymbolicFrame) (i : Fin 128) (ports : BitVec 4) :
    ((s.stage i v).capture ports).frame i =
      if ports.getLsbD (i.val / 32) then v else s.frame i := by
  cases h : ports.getLsbD (i.val / 32) <;>
    simp [capture,stage,empty,List.partition,List.partition.loop,h,frame]

def FunctionOperands.join (a b : FunctionOperands) : FunctionOperands :=
  {device := a.device.join b.device
   active := a.active.filterMap fun i x => b.active[i]?.map x.join
   staged := ((a.staged.map Prod.fst ++ b.staged.map Prod.fst).eraseDups).map fun i =>
     let t := a.staged.lookup i
     (i,if t == b.staged.lookup i then t.getD {} else {})
   ampBounds := (a.ampBounds ++ b.ampBounds).eraseDups
   previouslyClosed := a.previouslyClosed ||| b.previouslyClosed
   protectedPorts := (a.protectedPorts ++ b.protectedPorts).eraseDups}

structure SubState (k : BoardKind) where
  locals : Nat := 0
  gpioSamples : List (Nat × VReg) := []
  constants : List (Value × Word) := []
  blocks : Array (RTBlock k) := #[]
  params : Fin 9 := 0
  body : Array (RTStmt k) := #[]
  result : Option (List VReg) := none
  operands : FunctionOperands := {}
  label : String := ""
  board : Option Nat := none
  -- A projected region resolves the complete set of coincident commits
  -- together. Raw SubM statements have already fixed their issue order.
  collecting : Bool := false

abbrev SubM (k : BoardKind) := StateT (SubState k) (Except String)

namespace SubM

def freshLocal : SubM k VReg := do
  let n := (← get).locals
  modify fun s => {s with locals := n + 1}
  return .localSlot n

private def emit (v : RTStmt k) : SubM k Unit := do
  if (← get).result.isSome then throw "statement after return"
  modify fun s => {s with body := s.body.push v}

def param (i : Fin 8) : SubM k VReg := do
  if i.val ≥ (← get).params.val then throw "undefined block argument"
  return .arg i

def constImm (w : Word) : SubM k VReg := do
  let v ← freshLocal
  emit (.constant v w)
  modify fun s => {s with constants := (v, w) :: s.constants}
  return v

def alu (op : AluOp) (a : VReg) (b : Operand) : SubM k VReg := do
  let v ← freshLocal
  emit (.alu op v (.value a) b)
  return v

instance : Coe VReg Operand := ⟨Operand.value⟩

def add (a : VReg) (b : Operand) : SubM k VReg := alu .add a b

def sub (a : VReg) (b : Operand) : SubM k VReg := alu .sub a b

def and_ (a : VReg) (b : Operand) : SubM k VReg := alu .and_ a b

def or_ (a : VReg) (b : Operand) : SubM k VReg := alu .bor a b

def xor_ (a : VReg) (b : Operand) : SubM k VReg := alu .xor_ a b

def shl (a : VReg) (b : Operand) : SubM k VReg := alu .shl a b

def shr (a : VReg) (b : Operand) : SubM k VReg := alu .shr a b

def eq_ (a : VReg) (b : Operand) : SubM k VReg := alu .equ a b

def neq_ (a : VReg) (b : Operand) : SubM k VReg := alu .neq a b

def lt_ (a : VReg) (b : Operand) : SubM k VReg := alu .csb a b

private def pipeline (op : MulDivOp) (a : VReg) (b : Operand) : SubM k VReg := do
  let mut divisor := b
  if usesDivision op then
    let constants := (← get).constants
    let w := match b with
      | .literal n => some (n.signExtend 32)
      | .value v => constants.lookup v
    if w == some 0 then throw "division by zero"
    if let (none, .value d) := (w, b) then
      -- equ produces all ones for zero. Subtraction maps only zero to one.
      divisor := .value (← sub d (← eq_ d (.literal 0)))
  emit (.operands a divisor)
  let v ← freshLocal
  emit (.result op v)
  return v

def mulLo (a : VReg) (b : Operand) : SubM k VReg := pipeline .plo a b

/-- Both halves consume the same OPL transaction. -/
def wideProduct (a : VReg) (b : Operand) : SubM k (VReg × VReg) := do
  let lo ← mulLo a b
  let hi ← freshLocal
  emit (.result .phi hi)
  return (lo,hi)

def wordOperand (w : Word) : SubM k Operand := do
  let n := w.truncate 8
  if n.signExtend 32 == w then return .literal n
  return .value (← constImm w)

def mulHi (a : VReg) (b : Operand) : SubM k VReg := pipeline .phi a b

def div (a : VReg) (b : Operand) : SubM k VReg := pipeline .div a b

def mod (a : VReg) (b : Operand) : SubM k VReg := pipeline .mod a b

def readOp (op : BoardOp k) : SubM k VReg := do
  let some p := lowerBoardOp k op 19 | throw "invalid peripheral operation"
  let .csr .. := p.issue | throw "operation has no readback"
  let v ← freshLocal
  emit (.peripheral op v)
  return v

private def noteStage (idx : Fin 128) (fte ape : Word) : SubM k Unit := do
  let mut facts := (← get).operands
  unless (← get).collecting do
    facts := {facts with device := ← liftM (facts.device.stage idx (.ofControls fte ape))}
  modify fun s => {s with operands := facts.stage idx {}}

def emitOp (op : BoardOp k) (authorized : Fin 128 → Bool := fun _ => true) : SubM k Unit := do
  let v ← freshLocal
  emit (.peripheral op v)
  match k, op with
  | .rsp, .servo ch anchor setup =>
    unless (← get).collecting do
      let lanes ← liftM (Servo.resolve (← get).operands.device.servo (.servo ch anchor setup))
      modify fun s => {s with operands.device.servo := lanes}
  | .rwg _, .pdmWrite w =>
    let sh := (← get).operands
    unless sh.protectedPorts.all (fun p => w.extractLsb' (4*p.val) 3 == 0) do
      throw ((← get).label ++ "protected RF port cannot be muted")
    let closed : BitVec 4 := (List.finRange 4).foldl (init := sh.previouslyClosed) fun (bits : BitVec 4) (p : Fin 4) =>
      if w.extractLsb' (4*p.val) 3 == 0 then bits else bits ||| (1 <<< p.val)
    let device ← liftM (sh.device.writePdm 0x7777 w)
    modify fun s => {s with operands.device := device, operands.previouslyClosed := closed}
  | .rwg _, .rwgStage i t => noteStage i t.fte t.ape
  | .rwg _, .rwgCommit ports .. =>
    let facts := (← get).operands.capture ports
    let device ← if (← get).collecting then pure facts.device
      else liftM (facts.device.capture ports authorized)
    modify fun s => {s with operands := {facts with device}}
  | _, _ => pure ()

def sendFrame (dst tag w1 w0 : Operand) : SubM k Unit := emit (.sendFrame dst tag w1 w0)

def readScratch (addr : Operand) : SubM k VReg := do
  let v ← freshLocal
  emit (.readScratch v addr)
  return v

def writeRwgToneData (spec : RwgDynTone) : SubM (.rwg caps) Unit := do
  unless spec.valid caps do throw "invalid dynamic tone"
  emit (.writeRwgToneData spec)
  noteStage spec.sbg spec.fteBase spec.apeBase

def writeRspDacReg (ch : Fin 6) (val : Operand) : SubM .rsp Unit :=
  emit (.writeRspDacReg ch val)

def writeGpioReg (mask : Word) (src : VReg) : SubM k Unit := emit (.writeGpioReg mask (.value src))

def wait (cycles : Nat) : SubM k Unit := do
  let whole := cycles / 2^32
  if 3*whole > ichCapacity then throw "local wait exceeds instruction memory"
  for _ in [:whole] do emit (.waitTimer (2^32))
  let rest := cycles % 2^32
  if rest > 0 || whole == 0 then emit (Gap.statement rest)

def readGpioInput : SubM .master VReg := readOp .ttlRead

def popTimeTaggerEvent : SubM .master VReg := readOp .tevRead

def readCounter (i : Fin 32) : SubM .master VReg := readOp (.ctrRead i)

def ret (vs : List VReg) : SubM k Unit := do
  if (← get).result.isSome then throw "duplicate return"
  modify fun s => {s with result := some vs}

private def closeBlock (term : RTTerm) : SubM k Unit := do
  let s ← get
  if s.result.isSome then throw "return inside structured block"
  set {s with blocks := s.blocks.push ⟨s.params, s.body.toList, term⟩, body := #[]}

private def edge (n : Fin 9) (target : Nat) : BlockEdge :=
  ⟨target, ((List.finRange 8).filter (·.val < n.val)).map fun i => .value (.arg i)⟩

def branchResults (v : VReg) (yes : SubM k α) (no : SubM k β) : SubM k (α × β) := do
  let toBlock := edge (← get).params
  let head := (← get).blocks.size
  closeBlock (.goto (toBlock (head + 1)))
  let entry ← get
  let a ← yes
  let yesExit ← get
  let lastYes := (← get).blocks.size
  closeBlock (.goto (toBlock 0))
  modify fun s => {s with constants := entry.constants, operands := entry.operands, gpioSamples := entry.gpioSamples}
  let b ← no
  let noExit ← get
  -- A subsequent strobe must consume the same set of pending lanes on
  -- both arms. Otherwise it can retrigger an active lane on just one arm.
  let lanes (s : SubState k) := (s.operands.staged.map Prod.fst).mergeSort
  unless lanes yesExit == lanes noExit do throw "branch-dependent uncommitted RWG stage"
  let join := (← get).blocks.size + 1
  closeBlock (.goto (toBlock join))
  modify fun s => {s with
    gpioSamples := yesExit.gpioSamples.filter noExit.gpioSamples.contains
    operands := yesExit.operands.join noExit.operands
    constants := yesExit.constants.filter (fun pair => noExit.constants.contains pair)
    blocks := (s.blocks.modify head fun b =>
    {b with term := .branch v (toBlock (head + 1)) (toBlock (lastYes + 1))}).modify lastYes fun b =>
      {b with term := .goto (toBlock join)}}

  return (a,b)

def ifNonZero (v : VReg) (yes no : SubM k Unit) : SubM k Unit := discard (branchResults v yes no)

def countLoop (trips : Nat) (body : SubM k Unit) : SubM k Unit := do
  if trips ≥ 2 ^ 32 then throw "loop count exceeds word"
  if trips == 0 then return ()
  let initial := (← get).operands.device
  -- A raw counted block shares instructions across entries. A preheader
  -- value alone does not justify sparse first writes on the back edge.
  if trips > 1 then
    unless (← get).operands.staged.isEmpty do throw "pending stage at counted entry"
    modify fun s => {s with operands.active := {}}
  let counter ← constImm (BitVec.ofNat 32 trips)
  let toBlock := edge (← get).params
  let head := (← get).blocks.size + 1
  closeBlock (.goto (toBlock head))
  closeBlock (.goto (toBlock (head + 1)))
  body
  if trips > 1 then
    let finish := (← get).operands
    unless finish.staged.isEmpty do throw "pending stage at counted back edge"
    unless initial.reusable finish.device do throw "incompatible device state at counted back edge"
  closeBlock (.goto (toBlock ((← get).blocks.size + 1)))
  emit (.alu .sub counter (.value counter) (.literal 1))
  closeBlock (.goto (toBlock head))
  modify fun s => {s with blocks := s.blocks.modify head fun b =>
    {b with term := .branch counter (toBlock (head + 1)) (toBlock s.blocks.size)}}

def buildLocal (params : Fin 9) (body : SubM k Unit) (board : Option Nat := none)
    (operands : FunctionOperands := {}) :
    Except String (RTFunc k × FunctionOperands) := do
  let (_, s) ← body.run {params,board,operands}
  let some vs := s.result | throw "missing return"
  if h : vs.length < 5 then
    return (LeafSlots.compact ⟨s.locals, ⟨_, h⟩, s.blocks.push ⟨s.params, s.body.toList, .ret (vs.map Operand.value)⟩⟩,s.operands)
  throw "too many return values"

def build (params : Fin 9) (body : SubM k Unit) : Except String (RTFunc k) :=
  Prod.fst <$> buildLocal params body

def bodyCycles? (fn : RTFunc k) (entryStk callerWidth : Nat := 0) : Option Nat := do
  let lib ← compileRTFunc #[fn] 0 entryStk callerWidth
  (← lib.functions[0]?).constBodyCycles?

end SubM

end CatSeq
