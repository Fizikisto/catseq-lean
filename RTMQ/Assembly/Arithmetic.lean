import RTMQ.Linking.Relocation
import RTMQ.Contracts.Storage
import RTMQ.Assembly.Builder
import RTMQ.Conversion.FuncToMachine.RTFuncCompiler

namespace RTMQ.Assembly
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

private def ArithmeticFunction.forBoard (kind : BoardKind) (f : ArithmeticFunction) :
    Except String (RTFunc kind) := do
  let fn := f.body
  let stmt : RTStmt .master → Except String (RTStmt kind)
    | .constant d w => pure (.constant d w)
    | .alu op d a b => pure (.alu op d a b)
    | .operands a b => pure (.operands a b)
    | .result op d => pure (.result op d)
    | _ => throw "non-arithmetic statement in shared function"
  let blocks ← fn.blocks.mapM fun b => do
    return (⟨b.params, ← b.body.mapM stmt, b.term⟩ : RTBlock kind)
  return ⟨fn.locals, fn.returns, blocks⟩

inductive RegisterTarget where
  | arithmetic (id : Nat)
  | group (id : Nat)

/-- One argument bank, return interlock and continuation for both kinds
of relocation. Only the table owning the destination differs. -/
def registerCall (target : RegisterTarget) (inputs outputs : List Reg) : Code Unit := do
  unless outputs.Nodup do throw "aliased result locals"
  for (r,i) in inputs.zipIdx do
    emit [.alu .bor (BitVec.ofNat 8 (argAddress i)) (.reg r) (.imm 0)]
  let site ← here
  let id ← match target with
    | .arithmetic id => do
      modify fun s => {s with arithmeticCalls := site :: s.arithmeticCalls}
      pure id
    | .group id => do
      modify fun s => {s with localCalls := (site,id,0) :: s.localCalls}
      pure id
  finish (.call id (site+1))
  for (r,i) in outputs.zipIdx do
    emit [.alu .bor r (.reg (BitVec.ofNat 8 (argAddress i))) (.imm 0)]
  emit [.nop .next]

structure Image where
  words : Array Word
  window : Nat
  peak : Nat
  symbols : List (String × Nat)

/-- Resolve call sites relative to this region before relocating the whole
    group. Nested groups retain their own internal edges. -/
private def linkLocals (s : Driver) (blocks : Array LinkBlock) (basePeak : Nat) :
    Except String (Array LinkBlock × Nat × Array (String × Nat)) := do
  let mut allBlocks := blocks
  let mut peak := basePeak
  let mut entries := #[]
  unless s.localGroups.isEmpty do
    for group in s.localGroups do
      let base := allBlocks.size
      entries := entries.push (group.name,base)
      peak := max peak group.peak
      allBlocks := allBlocks ++ group.blocks.map fun b => {b with term := b.term.relocate base}
    for (site,id,offset) in s.localCalls do
      let some (_,target) := entries[id]? | throw "missing local CALL"
      allBlocks := allBlocks.modify site (fun b => {b with term := .call (target+offset) (site+1)})
  return (allBlocks,peak,entries)

private def returnPrologue (shift : Reg) :=
  -- Returning driver functions can be the very first action. Establish
  -- TIM in an existing STK interlock slot, before the body origin.
  prologWords shift (.nop .next) ++ [runningRsm, .nop .next]

private def copyCycles := codeCycles (aluWords .bor 2 3 (.imm 0))

theorem copy_cost (d s : Reg) :
    codeCycles (aluWords .bor d s (.imm 0)) = copyCycles := rfl

/-- Entry overhead before the body starts, including argument copies. -/
def returnEntryCycles (arity : Nat) :=
  codeCycles (returnPrologue (BitVec.ofNat 8 RegisterWindow.driverWidth)) + copyCycles*arity

/-- Keep the link at window slot zero and copy inputs above it before
    nested calls can overwrite argument registers. The region reports its
    executed cycles, excluding the boundary emitted here. -/
def returningGroup (name : String) (arity : Nat)
    (body : Array Reg → Code (Array Reg × Nat × α)) : Except String (LocalGroup × Nat × α) := do
  unless arity ≤ 8 do throw "local argument window exceeded"
  let shift := BitVec.ofNat 8 RegisterWindow.driverWidth
  let pro := returnPrologue shift
  let ((cost,metadata),s) ← (do
    emit pro
    let mut args := #[]
    for j in [:arity] do
      let dst ← slot
      copy dst (BitVec.ofNat 8 (argAddress j))
      args := args.push dst
    let (results,cycles,info) ← body args
    unless results.size ≤ 4 do throw "local result window exceeded"
    for (src,j) in results.toList.zipIdx do
      copy (BitVec.ofNat 8 (argAddress j)) src
    -- Register 5 carries the fourth result. Use the periodic return scratch.
    let restore := [Instr.alu .bor CallABI.temp (.reg 32) (.imm 0),adjust (-shift)]
    emit restore
    finish (.retReg CallABI.temp)
    return (returnEntryCycles arity + cycles + copyCycles*results.size + codeCycles restore +
      termCycles (.retReg CallABI.temp) true,info) : Code (Nat × α)).run {width := 1}
  unless s.functions.isEmpty do throw "arithmetic driver calls require entry linkage"
  let (blocks,peak,_) ← linkLocals s s.blocks (fixedGprLimit + s.width)
  let total := RegisterWindow.driverWidth + peak
  unless total ≤ tcsCapacity do throw "returning region exceeds TCS"
  return (⟨name,blocks,total⟩,cost,metadata)

/-- Unlinked driver with local CALL targets expressed as block indices. -/
structure Object where
  blocks : Array LinkBlock
  window : Nat
  peak : Nat
  entries : List (String × Nat)

def prepareObject (kind : BoardKind) (driver : Code α) : Except String (α × Object) := do
  let (result,s) ← (do
    let result ← driver
    emit [lowRsm 0]
    finish .haltHold
    pure result : Code α).run {}
  unless s.width ≤ RegisterWindow.driverWidth do throw "driver window exceeds ABI"
  let fs ← s.functions.mapM (ArithmeticFunction.forBoard kind)
  let some lib := compileRTFunc fs s.blocks.size 0 s.width
    | throw s!"invalid arithmetic library: {fs.toList.map (·.locals)}"
  let blocks ← s.blocks.mapIdxM fun i b => do
    if !s.arithmeticCalls.contains i then return b
    if let .call id next := b.term then
      let some (entry,_) := lib.callTarget? id | throw "missing function"
      return {b with term := .call entry next}
    return b
  let (allBlocks,peak,entries) ← linkLocals s (blocks ++ lib.blocks) lib.stack.peakSpan
  let symbols := (s.functions.toList.zip lib.layouts.toList).map fun (f,l) => (f.name,l.entry)
  return (result,⟨allBlocks,s.width,peak,symbols ++ entries.toList⟩)

def Object.finish (obj : Object) (kind : BoardKind) (reserveRing : Bool)
    (sym : SymTab) (im : Array Word) : Except String Image := do
  if let .flex _ := kind then
    unless im.size ≤ Flex.ichLimit do throw "Flex image exceeds positive ICH"
  if reserveRing && im.size > Storage.driverTextLimit then
    throw s!"driver text {im.size} exceeds {Storage.driverTextLimit} positive-address words"
  let symbols := obj.entries.map fun (name,id) => (name,sym.entryPc[id]!)
  return ⟨im,obj.window,obj.peak,symbols⟩

def assemble (kind : BoardKind) (driver : Code α) (reserveRing := false) : Except String (α × Image) := do
  let (result,obj) ← prepareObject kind driver
  let some (sym,im) := linkProgram obj.blocks | throw "driver link failed"
  return (result,← obj.finish kind reserveRing sym im)

end RTMQ.Assembly
