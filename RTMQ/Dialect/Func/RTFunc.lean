import Scheduling.Dialect.Time
import RTMQ.Dialect.Board.Plan
import RTMQ.Contracts.Layout
import RTMQ.Contracts.RegisterWindow
import RTMQ.Dialect.Board.Operation

namespace RTMQ.IR
open RTMQ.Spec

/-- Block parameters occupy the argument bank. Locals live across block edges.
    Calls clobber the argument bank and fixed scratch. -/
inductive Value
  | arg (index : Fin 8)
  | localSlot (id : Nat)
  deriving DecidableEq

inductive Operand
  | value (slot : Value)
  | literal (n : BitVec 8)
  deriving DecidableEq

structure RwgDynTone where
  sbg : Fin 128
  (fteBase apeBase : Word := RwgControl.control 0)
  (freqScale ampScale pof : Option Operand := none)
  (ft ap : Vector (Option Operand) 4 := .replicate 4 none)
  (writeFte writeApe : Bool := true)

def RwgDynTone.valid (s : RwgDynTone) (caps : RwgCaps) :=
  s.sbg.val % 32 < caps.tonesPerPort && (!s.writeFte || validControl caps.maxRampOrder s.fteBase) &&
    (!s.writeApe || validControl caps.maxRampOrder s.apeBase) && (List.finRange 4).all fun i =>
      i ≤ caps.maxRampOrder || (s.ft[i].isNone && s.ap[i].isNone)

inductive ToneValue where
  | data (src : Operand)
  | control (base : Word) (scale : Option Operand)

def RwgDynTone.rows (s : RwgDynTone) : List (CsrAddr × ToneValue) := Id.run do
  let coeff (addr : CsrAddr) (v : Vector (Option Operand) 4) := (List.finRange 4).filterMap fun i =>
    v[i].map fun x => (addr + BitVec.ofNat 8 i.val,ToneValue.data x)
  let ctrl (on : Bool) a w sc := if on then [(a,ToneValue.control w sc)] else []
  return (s.pof.map fun x => (pofAddr,.data x)).toList ++ ctrl s.writeFte fteAddr s.fteBase s.freqScale ++
    coeff ft0Addr s.ft ++ ctrl s.writeApe apeAddr s.apeBase s.ampScale ++ coeff ap0Addr s.ap

inductive RTStmt (kind : BoardKind)
  | constant (dest : Value) (word : Word)
  | alu (op : AluOp) (dest : Value) (left right : Operand)
  | operands (left : Value) (right : Operand)
  | result (op : MulDivOp) (dest : Value)
  | peripheral (op : BoardOp kind) (readback : Value := .arg 0)
  | sendFrame (dst tag w1 w0 : Operand)
  | loadDch (dest : Value) (byteOffset : Nat)
  | storeDch (byteOffset : Nat) (src : Value)
  | readScratch (dest : Value) (addr : Operand)
  | peripheralPart (op : BoardOp kind) (readback : Value) (scratch : Reg) (part : PeripheralPart)
  | selectTone (lane : Fin 128)
  | stageRows (writes : List ToneRow)
  | writeRwgToneData (spec : RwgDynTone)
  | writeGpioReg (mask : Word) (value : Operand)
  | spi24 (lane : Fin 16) (control : BitVec 18) (frame : Value)
  | writeRspDacReg (ch : Fin 6) (val : Operand)
  | waitCycles (cycles : Nat)
  | waitTimer (cycles : Nat)

structure BlockEdge where
  target : Nat
  args : List Operand := []

inductive RTTerm
  | ret (results : List Operand)
  | countBack (count period : Nat)
  | goto (edge : BlockEdge)
  | branch (condition : Value) (yes no : BlockEdge)
  | call (callee : Nat) (args : List Operand) (continuation : Nat)

structure RTBlock (kind : BoardKind) where
  params : Fin 9
  body : List (RTStmt kind)
  term : RTTerm

structure RTFunc (kind : BoardKind) where
  locals : Nat
  returns : Fin 5
  blocks : Array (RTBlock kind)

def RTFunc.leaf (fn : RTFunc k) : Bool :=
  fn.locals ≤ CallABI.leafSlots && ((fn.blocks.size == 1 && (fn.blocks[0]?.any fun b => b.term matches .ret _)) ||
    (fn.blocks.size == 3 && (fn.blocks[1]?.any fun b => b.term matches .countBack ..)))

/-- Physical width above STK+32, including the saved link at local offset zero. -/
def RTFunc.frameWidth (fn : RTFunc k) := if fn.leaf then 0 else 1 + fn.locals

structure CallBoundary where
  servoWrites : List ServoWrite := []
  /-- Generators whose staged FTE may request another phase reset on
  the next port strobe. Untouched lanes are owned by the caller. -/
  phaseArmed : List (Fin 128) := []
  /-- Definite replacement of the staged reset bit with zero on every path.
  A strobe in the body still requires a safe entry. -/
  phaseCleared : List (Fin 128) := []
  (strobe tone : Vector Scheduling.ResourceWindow 4 := .replicate 4 {})
  finalPdm : Option Word := none
  /-- True when every write keeps this port on its SBG source. -/
  preservesOpen : Vector Bool 4 := .replicate 4 true

structure IsoContract where
  bodyCycles : Nat
  boundary : CallBoundary

/-- Call-site information shared by rigid islands and elastic kernels.
    K is supplied by lowering after allocation, padding and argument moves. -/
structure RTCallContract where
  inputs : Fin 9
  outputs : Fin 5
  leaf : Bool
  iso : Option IsoContract

def RTCallContract.constBodyCycles? (c : RTCallContract) := c.iso.map IsoContract.bodyCycles

def IsoContract.roundtrip (c : IsoContract) (leaf : Bool) := CallABI.overhead leaf + c.bodyCycles

def RTCallContract.isIsochronous (c : RTCallContract) := c.constBodyCycles?.isSome
def RTCallContract.roundtripCycles? (c : RTCallContract) :=
  c.iso.map (·.roundtrip c.leaf)

/-- The first four arguments keep their original addresses. Registers 6 and 7
    carry peripheral masks, so the upper four arguments occupy registers 12–15. -/
def argAddress (i : Nat) := if i < 4 then 2+i else 8+i

def argReg (i : Fin 8) := BitVec.ofNat 8 (argAddress i.val)

theorem arg_not_scratch : ∀ i : Fin 8, argReg i ≠ CallABI.temp ∧ argReg i ≠ CallABI.flag ∧
    (argReg i).toNat < CallABI.leafBase ∧
    ∀ r ∈ CallABI.maskPairs, argReg i ≠ r ∧ argReg i ≠ r+1 := by
  decide

def literalArgWords (args : List Word) :=
  args.zipIdx.flatMap fun (v,i) => loadWord (BitVec.ofNat 8 (argAddress i)) v

theorem literalArgWords_length (args : List Word) : (literalArgWords args).length = CallABI.literalCycles args.length := by
  simp [CallABI.literalCycles,CallABI.literalWidth,literalArgWords,List.length_flatMap,loadWord,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

def condReg : Reg := 0x1d
def latchReg : Reg := 0x1e
def retryReg : Reg := 0x1f

theorem CallABI.leaf_separation :
    CallABI.leafBase + CallABI.leafSlots ≤ RegisterWindow.reservedBase.toNat ∧
    ∀ j : Fin CallABI.leafSlots, let r := BitVec.ofNat 8 (CallABI.leafBase + j.val)
      r ≠ condReg ∧ r ≠ latchReg ∧ r ≠ retryReg := by decide +kernel

/-- Reference parallel assignment. All operands see the pre-edge environment. -/
def Operand.eval (env : Value → Word) : Operand → Word
  | .value v => env v
  | .literal i => i.signExtend 32

def BlockEdge.bindArgs (edge : BlockEdge) (env : Value → Word) (i : Fin 8) : Option Word :=
  (edge.args[i.val]?).map (Operand.eval env)

/-- Source semantics use virtual slots. Undefined locals, missing arguments
    and division by zero fail. The environment supplies the peripheral
    transition and any sampled input, including the selected counter or FIFO. -/
structure PeripheralSemantics (k : BoardKind) (P : Type) where
  step : BoardOp k → P → Option (P × Option Word)
  wait : Nat → P → Option P := fun _ p => some p

  sendFrame : Word → Word → Word → Word → P → Option P := fun _ _ _ _ _ => none
  loadDch : BitVec 20 → P → Option Word := fun _ _ => none
  storeDch : BitVec 20 → Word → P → Option P := fun _ _ _ => none
  readScratch : Fin 16384 → P → Option (P × Word) := fun _ _ => none
  toneWrite : Fin 128 → CsrAddr → Word → P → Option P := fun _ _ _ _ => none

structure VirtualFrame where
  args : Vector (Option Word) 8
  locals : Array (Option Word)

private def bindParams (args : List Word) : Vector (Option Word) 8 :=
  Vector.ofFn fun i => args[i.val]?

def VirtualFrame.read (f : VirtualFrame) : Value → Option Word
  | .arg i => f.args[i]
  | .localSlot i => f.locals[i]?.join

def VirtualFrame.write (f : VirtualFrame) (v : Value) (w : Word) : Option VirtualFrame :=
  match v with
  | .arg i => some {f with args := f.args.set i (some w)}
  | .localSlot i => do
    guard (i < f.locals.size)
    return {f with locals := f.locals.set! i (some w)}

def VirtualFrame.operand (f : VirtualFrame) : Operand → Option Word
  | .value v => f.read v
  | .literal i => some (i.signExtend 32)

structure ReferenceState (P : Type) where
  registers : VirtualFrame
  peripheral : P
  pipeline : Option (Word × Word) := none

private def referenceResult (op : MulDivOp) (a b : Word) : Option Word := do
  match op with
  | .plo => return a*b
  | .phi => return BitVec.ofNat 32 (a.toNat*b.toNat / 2^32)
  | .div => guard (b != 0); return a/b
  | .mod => guard (b != 0); return a%b

def gpioWordOp : (k : BoardKind) → Word → Word → Option (BoardOp k)
  | .master, m, v => some (.ttlWrite m v)
  | .rwg _, m, v => if m.toNat < 16 then some (.ttlWrite (m.truncate 4) (v.truncate 4)) else none
  | .rsp, m, v => some (.extDio m v)
  | _, _, _ => none

def referenceStmt (io : PeripheralSemantics k P) (s : ReferenceState P) :
    RTStmt k → Option (ReferenceState P)
  | .constant v w => do return {s with registers := ← s.registers.write v w}
  | .alu op dst a b => do
    let w := aluValue op (← s.registers.operand a) (← s.registers.operand b)
    return {s with registers := ← s.registers.write dst w}
  | .operands a b => do return {s with pipeline := some (← s.registers.read a,← s.registers.operand b)}
  | .result op dst => do
    let (a,b) ← s.pipeline
    return {s with registers := ← s.registers.write dst (← referenceResult op a b)}
  | .peripheral op dst => do
    let (p,result) ← io.step op s.peripheral
    let f ← result.elim (some s.registers) (s.registers.write dst)
    return {s with registers := f, peripheral := p}
  | .peripheralPart _ _ _ (.setup ..) => return s
  | .peripheralPart op dst _ .issue => do
    let (p,result) ← io.step op s.peripheral
    let f ← result.elim (some s.registers) (s.registers.write dst)
    return {s with registers := f, peripheral := p}
  | .sendFrame d t hi lo => do
    let get := s.registers.operand
    return {s with peripheral := ← io.sendFrame (← get d) (← get t) (← get hi) (← get lo) s.peripheral}
  | .loadDch dst a => do
    let w ← io.loadDch (← Storage.wordAddress k a) s.peripheral
    return {s with registers := ← s.registers.write dst w}
  | .storeDch a src => do
    return {s with peripheral := ← io.storeDch (← Storage.wordAddress k a) (← s.registers.read src) s.peripheral}
  | .readScratch dst addr => do
    let w ← s.registers.operand addr
    let (p,v) ← io.readScratch ⟨(w &&& 0x3fff).toNat,by
      exact Nat.lt_of_le_of_lt (Nat.and_le_right ..) (by decide : (0x3fff : Word).toNat < _)⟩ s.peripheral
    return {s with registers := ← s.registers.write dst v, peripheral := p}
  | .writeGpioReg m src => do
    let (p,_) ← io.step (← gpioWordOp k m (← s.registers.operand src)) s.peripheral
    return {s with peripheral := p}
  | .spi24 lane ctl frame => do
    match h : k with
    | .flex caps =>
      guard (caps == Flex.installed)
      let data ← s.registers.read frame
      let mut p := s.peripheral
      for op in RTMQ.Flex.spi24 lane ctl (.literal data) do
        let (next,_) ← io.step (h.symm ▸ op) p
        p := next
      return {s with peripheral := p}
    | _ => none
  | .writeRspDacReg ch val => do
    match h : k with
    | .rsp =>
      let op := RspOp.dacInp ch ((← s.registers.operand val).truncate 20)
      let (p,_) ← io.step (h.symm ▸ op) s.peripheral
      return {s with peripheral := p}
    | _ => none
  | .selectTone _ => return s
  | .stageRows rows => do
    let .rwg _ := k | none
    let p ← rows.foldlM (init := s.peripheral) fun prev w =>
      io.toneWrite w.lane (pofAddr + BitVec.ofNat 8 w.row.val) w.value prev
    return {s with peripheral := p}
  | .writeRwgToneData spec => do
    let .rwg caps := k | none
    guard (spec.valid caps)
    let p ← spec.rows.foldlM (init := s.peripheral) fun p (a,src) => do
      let w ← match src with
        | .data x => s.registers.operand x
        | .control w none => pure w
        | .control w (some x) => do pure <| (w &&& ~~~(0x00700000 : Word)) ||| (((← s.registers.operand x) &&& 7) <<< 20)
      io.toneWrite spec.sbg a (if a == pofAddr || a ≥ ap0Addr then w &&& 0xfffff else w) p
    return {s with peripheral := p}
  | .waitCycles d | .waitTimer d => do return {s with peripheral := ← io.wait d s.peripheral}

structure Continuation where
  fn : Nat
  block : Nat
  locals : Array (Option Word)

private def enter (fs : Array (RTFunc k)) (i : Nat) (args : List Word) : Option VirtualFrame := do
  let f ← fs[i]?
  guard ((← f.blocks[0]?).params.val == args.length)
  return ⟨bindParams args,Array.replicate f.locals none⟩

/-- Fuel counts source block visits, including bounded loop iterations.
    Block arguments are evaluated simultaneously before rebinding. -/
def referenceBlocks (fs : Array (RTFunc k)) (io : PeripheralSemantics k P) (fn block : Nat)
    (s : ReferenceState P) (stack : List Continuation) : Nat → Option (P × List Word)
  | 0 => none
  | fuel+1 => do
    let f ← fs[fn]?
    let b ← f.blocks[block]?
    let u ← b.body.foldlM (referenceStmt io) s
    let transfer (e : BlockEdge) := do
      let args ← e.args.mapM u.registers.operand
      guard ((← f.blocks[e.target]?).params.val == args.length)
      referenceBlocks fs io fn e.target {u with registers.args := bindParams args} stack fuel
    match b.term with
    | .countBack n _ => do
      guard (n > 0)
      let v ← (n-1).foldM (fun _ _ state => b.body.foldlM (referenceStmt io) state) u
      referenceBlocks fs io fn (block+1) v stack fuel
    | .goto e => transfer e
    | .branch cond yes no => transfer (if (← u.registers.read cond) != 0 then yes else no)
    | .call target args ret =>
      let input ← args.mapM u.registers.operand
      let frame ← enter fs target input
      referenceBlocks fs io target 0 {u with registers := frame} (⟨fn,ret,u.registers.locals⟩::stack) fuel
    | .ret values =>
      let output ← values.mapM u.registers.operand
      guard (output.length == f.returns.val)
      match stack with
      | [] => return (u.peripheral,output)
      | caller::rest =>
        let parent ← fs[caller.fn]?
        guard ((← parent.blocks[caller.block]?).params.val == output.length)
        let frame : VirtualFrame := ⟨bindParams output,caller.locals⟩
        referenceBlocks fs io caller.fn caller.block {u with registers := frame} rest fuel

def runReference (fs : Array (RTFunc k)) (io : PeripheralSemantics k P) (fn fuel : Nat)
    (args : List Word) (initial : P) : Option (P × List Word) := do
  let frame ← enter fs fn args
  referenceBlocks fs io fn 0 ⟨frame,initial,none⟩ [] fuel

end RTMQ.IR
