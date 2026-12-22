import Scheduling.Serial
import RTMQ.Machine.Flex
import RTMQ.Conversion.FuncToMachine.DataCache
import RTMQ.Conversion.BoardToSchedule.Peripheral
import RTMQ.Dialect.Func.RTFunc
import RTMQ.Conversion.FuncToMachine.RegisterWrite

namespace RTMQ.Lowering
open RTMQ.Spec RTMQ.IR

def Gap.statement (n : Nat) : RTStmt k :=
  if useTimer .fixed n then .waitTimer n else .waitCycles n

/-- The leaf bank has eight physical slots. In a window, slot zero saves LNK. -/
def allocValue (fn : RTFunc k) : Value → Option Reg
  | .arg i => some (argReg i)
  | .localSlot i => do
    guard (i < fn.locals)
    let n := (if fn.leaf then CallABI.leafBase else 33) + i
    guard (n < (if fn.leaf then CallABI.leafBase + CallABI.leafSlots else 256))
    return BitVec.ofNat 8 n

theorem allocWindow_slot (fn : RTFunc k) (leaf : fn.leaf = false)
    (ok : allocValue fn (.localSlot i) = some r) :
    r.toNat = 33+i ∧ 32 ≤ r.toNat ∧ r.toNat < 32+fn.frameWidth := by
  simp [allocValue,leaf,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨valid,small,eq⟩ := ok
  subst r
  have sz : (33+i) % 2^8 = 33+i := Nat.mod_eq_of_lt small
  simp only [BitVec.toNat_ofNat,sz,RTFunc.frameWidth,leaf,Bool.false_eq_true,↓reduceIte]
  exact ⟨trivial,by omega,by omega⟩

def allocOperand (fn : RTFunc k) : Operand → Option RegOrImm8
  | .literal n => some (.imm n)
  | .value v => (allocValue fn v).map .reg

/-- The serial allocator owns peripheral and pipeline releases.
    Operand loads reserve their pipelines at OPL, so PLO may precede DIV. -/
structure AllocState where
  words : Array Instr := #[]
  cycles : Nat := 0
  operandEnd : Option Nat := none
  mulReady : Nat := 0
  divReady : Nat := 0
  selectedTone : Option (Fin 128) := none
  pdmKnown : Option Word := none
  staging : StagingBank := {}
  stageReady : Vector Nat 4 := .replicate 4 0
  strobeReady : Vector Nat 4 := .replicate 4 0
  csrReady : Vector Nat 256 := .replicate 256 0
  selectorReady : Vector Nat 256 := .replicate 256 0
  counterReady : Vector Nat 32 := .replicate 32 0
  readyBy : Nat := 0

def AllocState.emit (s : AllocState) (xs : List Instr) : AllocState :=
  {s with words := xs.foldl Array.push s.words, cycles := s.cycles + xs.length}

def AllocState.wait (s : AllocState) (d : Nat) : AllocState :=
  {s with words := (linearWait d).foldl Array.push s.words, cycles := s.cycles+d}

private def AllocState.readyAt (s : AllocState) : PeripheralResource → Nat
  | .csr a => s.csrReady[a.toFin]
  | .selector a => s.selectorReady[a.toFin]
  | .counter i => s.counterReady[i]
  | .tonePort i => s.stageReady[i]
  | .strobePort i => s.strobeReady[i]

private def AllocState.release (s : AllocState) (start : Nat) (e : AccessTime) : AllocState :=
  let t := max (s.readyAt e.resource) (start+e.cycle)
  let u := {s with readyBy := max s.readyBy t}
  match e.resource with
  | .csr a => {u with csrReady := u.csrReady.set a.toFin t}
  | .selector a => {u with selectorReady := u.selectorReady.set a.toFin t}
  | .counter i => {u with counterReady := u.counterReady.set i t}
  | .tonePort i => {u with stageReady := u.stageReady.set i t}
  | .strobePort i => {u with strobeReady := u.strobeReady.set i t}

private def AllocState.peripheral (s : AllocState) (k : BoardKind) (p : PeripheralPlan) : AllocState :=
  let timing := p.timing k
  let start := timing.needs.foldl (fun t e => max t (s.readyAt e.resource-e.cycle)) s.cycles
  let u := (s.wait (start-s.cycles)).emit p.words
  let u := timing.releases.foldl (fun a e => a.release start e) u
  match p.issue with
  | .csr .. => u.wait tcsGap
  | _ => u

private def AllocState.select (s : AllocState) (a : CsrAddr) (bank : Nat) :=
  (s.emit [.sfs a (.direct (BitVec.ofNat 8 bank))]).release (s.cycles+1) ⟨.selector a,subfileReadGap⟩

private def AllocState.put (s : AllocState) (a : CsrAddr) (xs : List Instr) :=
  let u := s.emit xs
  u.release u.cycles ⟨.csr a,subfileReadGap⟩

private def interlock (occupied : Nat) := linearWait (writeback occupied)

private def toneWords (fn : RTFunc k) (a : CsrAddr) : ToneValue → Option (List Instr)
  | .data x => do return [amkWriteSubfile a (← allocOperand fn x)]
  | .control w none => some (writeWord a w)
  | .control w (some x) => do
    let base := loadImm 18 (w &&& ~~~RwgControl.scaleMask)
    return [.alu .and_ 19 (← allocOperand fn x) (.imm (BitVec.ofNat 8 RwgControl.scaleMax))] ++
      base ++ interlock base.length ++
      [.alu .shl 19 (.reg 19) (.imm (BitVec.ofNat 8 RwgControl.scaleOffset))] ++
      interlock 0 ++ [.alu .bor 19 (.reg 19) (.reg 18)] ++ interlock 0 ++
      [amkWriteSubfile a (.reg 19)]

def knownLiteral (p : PeripheralPlan) (clear : Bool) :=
  match p.prepare, p.issue with
  | [.chi a 0], .clo b _ _ => if clear && a == b then {p with prepare := []} else p
  | _, _ => p

private def AllocState.cache (s : AllocState) (k : BoardKind) (a : Nat) (op : Dch.Transfer) :
    Option AllocState := do
  let xs ← Dch.words k a op
  let start := Scheduling.Serial.earliest s.cycles ([dcfAddr,dcaAddr,dcdAddr].map fun csr => s.csrReady[csr.toFin])
  let u := s.wait (start - s.cycles)
  let stop := start + codeCycles xs
  let v := {u with words := u.words ++ xs.toArray, cycles := stop}
  return [dcfAddr,dcaAddr,dcdAddr].foldl (fun t csr => t.release stop ⟨.csr csr,0⟩) v

/-- Start with a selector or a reserved temporary before accessing the address. -/
def scratchSetup (s : AllocState) (addr : RegOrImm8) : AllocState × Instr :=
  match addr with
  | .imm n => if !n.msb then (s.select scpAddr 0,Instr.clo scpAddr (n.zeroExtend 20) .pause) else maskAddr addr
  | .reg _ => maskAddr addr
where
  maskAddr x :=
    let u := (s.emit [.glo 18 0x3fff]).select scpAddr 0
    (u.emit (interlock 1 ++ [.alu .and_ 19 x (.reg 18)] ++ interlock 0),
    amkWriteSubfile scpAddr (.reg 19) .pause)

theorem scratch_first (s : AllocState) (a : RegOrImm8) :
    ((scratchSetup s a).1.words.toList.drop s.words.size).head? =
      some (if (match a with | .imm n => !n.msb | .reg _ => false) then
        .sfs scpAddr (.direct 0) else .glo 18 0x3fff) := by
  cases a with
  | imm n => cases h : n.msb <;>
      simp [h,scratchSetup,scratchSetup.maskAddr,AllocState.select,AllocState.release,AllocState.emit]
  | reg => simp [scratchSetup,scratchSetup.maskAddr,AllocState.select,AllocState.release,AllocState.emit]

def issueStmt (fn : RTFunc k) (overlap : Bool) (s : AllocState) : RTStmt k → Option AllocState
  | .constant dst w => do return s.emit ((RegisterWrite.constant (← allocValue fn dst) w).code overlap)
  | .alu op dst a b => do
    let w := RegisterWrite.alu op (← allocValue fn dst) (← allocOperand fn a) (← allocOperand fn b)
    return s.emit (w.code overlap)
  | .operands a b => do
    let u := s.emit [.opl (← allocValue fn a) (← allocOperand fn b)]
    return {u with operandEnd := some u.cycles, mulReady := u.cycles+mulGap, divReady := 0}
  | .result op dst => do
    -- An inherited operand pair may have been issued immediately before entry.
    -- Charge the long latency at its actual consumer, including across CFG edges.
    let atCycle := s.operandEnd.getD 0 + (if usesDivision op then divGap else mulGap)
    let u := if usesDivision op then {s with divReady := atCycle} else s
    let w := RegisterWrite.result op (← allocValue fn dst)
    return (u.wait (atCycle-u.cycles)).emit (w.code overlap)
  | .peripheral op v => do
    let dst ← allocValue fn v
    match k, op with
    | .rwg caps, .rwgStage idx tone =>
      let keep := tone.callWitness
      let known := (if keep.isEmpty then s.staging else s.staging.forget idx keep).known idx
      let u := s.peripheral (.rwg caps) (← RwgOp.lower caps (.rwgStage idx tone) dst known)
      return {u with selectedTone := some idx, staging := s.staging.record idx caps tone}
    | .rwg caps, .pdmWrite w =>
      let p ← RwgOp.lower caps (.pdmWrite w) dst
      return {(s.peripheral (.rwg caps) (knownLiteral p s.pdmKnown.isSome)) with pdmKnown := some w}
    | k, op => return s.peripheral k (← lowerBoardOp k op dst)
  | .peripheralPart op dst scratch part => do
    let p ← lowerBoardOp k op (← allocValue fn dst)
    guard (CallABI.maskPairs.contains scratch)
    let f ← part.plan (p.withScratch scratch)
    if part matches .setup .. then
      -- Only non-observable preparations may precede the declared source edge.
      guard (f.words.all fun i => match i with
        | .chi .. | .sfs .. | .glo .. | .ghi .. => true
        | .clo a .. => !p.servoAtoms.isEmpty && muaAddr ≤ a && a ≤ 0x3e
        | _ => i == .nop .next)
    return s.peripheral k f
  | .sendFrame d t hi lo => [(3,d),(2,t),(1,hi),(0,lo)].foldlM (init := s) fun u (b,x) => do
    return (u.select frmAddr b).put frmAddr [amkWriteSubfile frmAddr (← allocOperand fn x)]
  | .loadDch dst a => do s.cache k a (.load (← allocValue fn dst))
  | .storeDch a src => do s.cache k a (.store (← allocValue fn src))
  | .readScratch dst addr => do
    let (u,issue) := scratchSetup s (← allocOperand fn addr)
    let v := (u.emit [issue]).release (u.cycles+1) ⟨.csr scpAddr,scratchReadGap⟩
    let v := {v with cycles := v.cycles+pauseExtraCycles}
    return ((v.wait (max v.csrReady[scpAddr.toFin] v.selectorReady[scpAddr.toFin]-v.cycles)).emit
      [.csr (← allocValue fn dst) scpAddr]).wait (writeback overlap.toNat)
  | .writeGpioReg m x => do
    let op ← gpioWordOp k m 0
    let plan ← lowerBoardOp k op 19
    let .amk addr .. := plan.issue | none
    let src := match ← allocOperand fn x with
      | .reg r => AmkSrc.reg r | .imm n => AmkSrc.imm n
    return s.peripheral k (flagWrite addr m src CallABI.temp)
  | .spi24 lane ctl frame => do
    let .flex caps := k | none
    guard (caps == Flex.installed)
    let data ← allocValue fn frame
    let ops := RTMQ.Flex.spi24 lane ctl (.register data)
    let xs ← ops.mapM fun op => (op.instructions caps).toOption
    let addr := BitVec.ofNat 8 (0x28 + lane.val)
    let u := s.emit xs.flatten
    -- The final CNT write issues one cycle before the next instruction.
    let held ← Scheduling.Serial.reserve s.csrReady[addr.toFin] s.cycles u.cycles
      (RTMQ.Flex.spi24Cycles ctl) u.readyBy (by unfold RTMQ.Flex.spi24Cycles; omega)
    return {u with readyBy := held.drain, csrReady := u.csrReady.set addr.toFin held.due}
  | .writeRspDacReg ch x => do
    let .rsp := k | none
    let u := s.emit ([.alu .shl 19 (← allocOperand fn x) (.imm 12)] ++ interlock 0 ++
      [.alu .shr 19 (.reg 19) (.imm 12)])
    return ((u.select dacInpAddr ch).wait (writeback 1)).put dacInpAddr [amkWriteSubfile dacInpAddr (.reg 19)]
  | .selectTone lane => do
    let .rwg caps := k | none
    guard (lane.val % 32 < caps.tonesPerPort)
    return {s.select fteAddr lane.val with selectedTone := some lane}
  | .stageRows rows => do
    let .rwg caps := k | none
    rows.foldlM (init := s) fun s row => do
      guard (row.lane.val % 32 < caps.tonesPerPort && ToneSpec.rowWritable caps row.row)
      if row.row.val == 1 || row.row.val == 6 then guard (validControl caps.maxRampOrder.val row.value)
      if row.row.val == 0 || row.row.val ≥ 7 then guard (row.value.toNat < 2^20)
      guard (row.select || s.selectedTone == some row.lane)
      let p : PeripheralPlan := {
        prepare := row.words.dropLast,issue := ← row.words.getLast?
        stagePort := some ⟨row.lane.val/32,by omega⟩}
      let rows := (s.staging.known row.lane).set row.row (some row.value)
      return {s.peripheral (.rwg caps) p with
        selectedTone := some row.lane
        staging := s.staging.insert row.lane.val rows}
  | .writeRwgToneData spec => do
    let .rwg caps := k | none
    guard (spec.valid caps)
    let u := s.wait (s.stageReady.getD (spec.sbg.val/32) 0-s.cycles)
    let u := {u with selectedTone := some spec.sbg, staging := u.staging.forget spec.sbg (spec.rows.map Prod.fst)}
    spec.rows.foldlM (init := u.select fteAddr spec.sbg) fun v (a,src) => do
      if let .data (.literal 0) := src then
        let freq := ft1Addr ≤ a && a ≤ ft3Addr
        let amp := ap1Addr ≤ a && a ≤ ap3Addr
        let ctrl := if freq then spec.fteBase else spec.apeBase
        let base := if freq then ft0Addr else ap0Addr
        if (freq || amp) && derivativeOrder ctrl == 0 && ctrl.getLsbD (28+(a-base).toNat) then
          return v.put a (writeWord a 0)
      return v.put a (← toneWords fn a src)
  | .waitCycles d => do
    guard (s.words.size + d/7 + d%7 ≤ ichCapacity)
    return s.wait d
  | .waitTimer d => do
    guard (11 ≤ d && d ≤ 2^32)
    return {s with words := (timWait d).foldl Array.push s.words, cycles := s.cycles+d}

/-- Single-statement admission closes its result before returning. -/
abbrev allocStmt (fn : RTFunc k) := issueStmt fn false

theorem alloc_spi_release {fn : RTFunc (.flex caps)} {s u : AllocState}
    (issued : allocStmt fn s (.spi24 lane ctl frame) = some u) :
    let i := (BitVec.ofNat 8 (0x28 + lane.val)).toFin
    s.csrReady[i] ≤ s.cycles ∧ s.cycles < u.cycles ∧
    u.csrReady[i] = u.cycles - 1 + RTMQ.Flex.spi24Cycles ctl ∧
    u.readyBy = max s.readyBy u.csrReady[i] := by
  simp [allocStmt,issueStmt, bind, Option.bind_eq_some_iff] at issued
  obtain ⟨_,_,_,_,_,held,_,rfl⟩ := issued
  simp
  exact ⟨held.available,held.launch,held.completion,held.exit⟩

theorem alloc_operands_pipeline (issued : allocStmt fn s (.operands a b) = some u) :
    u.operandEnd = some u.cycles ∧ u.mulReady = u.cycles+mulGap ∧ u.divReady = 0 := by
  simp [allocStmt,issueStmt,Option.bind_eq_some_iff] at issued
  obtain ⟨_,_,_,_,rfl⟩ := issued
  exact ⟨rfl,rfl,rfl⟩

theorem alloc_result_latency (read : allocStmt fn s (.result op dst) = some u) :
    let ready := s.operandEnd.getD 0 + (if usesDivision op then divGap else mulGap)
    u.cycles = max s.cycles ready + 1 + tcsGap := by
  simp [allocStmt,issueStmt,Option.bind_eq_some_iff] at read
  obtain ⟨_,_,rfl⟩ := read
  cases usesDivision op <;> simp [AllocState.wait,AllocState.emit,RegisterWrite.code,RegisterWrite.words,
    Gap.emit,Gap.useTimer,linearWait,writeback,tcsGap,timMinLoad] <;> omega

/-- The accounting boundary is exactly the suffix emitted by one statement. -/
def AllocState.cost (s u : AllocState) := codeCycles (u.words.extract s.words.size).toList

private theorem nops (f : Flow) (xs : List Instr) (n : Nat) :
    codeCycles (List.replicate n (.nop f) ++ xs) =
      n * (if f == .pause then 7 else 1) + codeCycles xs := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step (tail : List Instr) : codeCycles (.nop f :: tail) =
        (if f == .pause then 7 else 1) + codeCycles tail := by
      simp [codeCycles,parseTimedWords,TimedWord.cycles,Instr.flow]
    rw [List.replicate_succ,List.cons_append,step,ih,Nat.succ_mul]
    omega

theorem wait_cost (d : Nat) (xs : List Instr) :
    codeCycles (linearWait d ++ xs) = d + codeCycles xs := by
  rw [linearWait,List.append_assoc,nops,nops]
  simp
  omega

theorem timer_cost (n : Nat) (lo : 11 ≤ n) (hi : n ≤ 2^32) : codeCycles (timWait n) = n := by
  let v := BitVec.ofNat 32 (n-1)
  change 1 + (v.extractLsb' 20 12 ++ v.extractLsb' 0 20).toNat = n
  have parts (w : Word) : w.extractLsb' 20 12 ++ w.extractLsb' 0 20 = w := by bv_decide
  rw [parts]
  simp only [v,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n-1 < 2^32)]
  omega

private theorem suffix (s : AllocState) (xs : List Instr) (h : u.words = s.words ++ xs.toArray) :
    s.cost u = codeCycles xs := by simp [AllocState.cost,h,Array.extract_append]

private theorem cache_cost {s u : AllocState} (ok : s.cache k a op = some u) :
    u.cycles = s.cycles + s.cost u := by
  simp [AllocState.cache,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,_,rfl⟩ := ok
  let start := Scheduling.Serial.earliest s.cycles ([dcfAddr,dcaAddr,dcdAddr].map fun csr => s.csrReady[csr.toFin])
  have le : s.cycles ≤ start := ((Scheduling.Serial.earliest_le _ start _).mp (Nat.le_refl start)).1
  change start + codeCycles xs = _
  rw [suffix s (linearWait (start-s.cycles) ++ xs) (by
    change (s.wait (start-s.cycles)).words ++ xs.toArray = _
    simp [AllocState.wait,Array.append_assoc]),wait_cost]
  omega

private theorem spi_cost {overlap} {caps : FlexCaps} {s u : AllocState} {fn : RTFunc (.flex caps)}
    (ok : issueStmt fn overlap s (.spi24 lane ctl frame) = some u) :
    u.cycles = s.cycles + s.cost u := by
  simp [issueStmt, bind, Option.bind_eq_some_iff,guard] at ok
  obtain ⟨inst,data,_,xs,h,held,_,rfl⟩ := ok
  subst caps
  rw [suffix s xs.flatten (by change xs.flatten.foldl Array.push s.words = _; simp)]
  change s.cycles + xs.flatten.length = _
  have a := RTMQ.Flex.spiAddr_valid Flex.installed lane.val (by exact lane.isLt) (by omega) (by decide)
  simp only [RTMQ.Flex.spi24,List.mapM_cons,RTMQ.Flex.Write.instructions,a] at h
  cases h
  simp [writeWord,codeCycles,parseTimedWords,TimedWord.cycles,Instr.flow,amkWriteSubfile]

def directCost : RTStmt k → Bool
  | .waitCycles .. | .waitTimer .. | .constant .. | .operands .. | .alu .. | .result ..
  | .loadDch .. | .storeDch .. | .spi24 .. => true
  | _ => false

theorem allocStmt_cost {overlap} {s u : AllocState} {fn : RTFunc k} {stmt : RTStmt k}
    (direct : directCost stmt) (ok : issueStmt fn overlap s stmt = some u) :
    u.cycles = s.cycles + s.cost u := by
  cases stmt <;> simp only [directCost] at direct <;> try contradiction
  case spi24 =>
    cases k <;> try exact spi_cost ok
    all_goals simp [issueStmt] at ok
  case loadDch | storeDch =>
    simp [issueStmt,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,done⟩ := ok
    exact cache_cost done
  case waitCycles n =>
    simp [issueStmt,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,rfl⟩ := ok
    rw [suffix s (linearWait n) (by simp [AllocState.wait])]
    have cost := wait_cost n []
    rw [List.append_nil] at cost
    rw [cost]
    rfl
  case waitTimer n =>
    simp [issueStmt,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨lo,hi⟩,rfl⟩ := ok
    rw [suffix s (timWait n) (by simp), timer_cost _ lo hi]
  all_goals simp [issueStmt,Option.bind_eq_some_iff] at ok
  case constant _ w =>
    obtain ⟨dst,_,rfl⟩ := ok
    rw [suffix s ((RegisterWrite.constant dst w).code overlap) (by simp [AllocState.emit]), (RegisterWrite.charged _ _).1]
    rfl
  case alu op _ _ _ =>
    obtain ⟨dst,_,a,_,b,_,rfl⟩ := ok
    rw [suffix s ((RegisterWrite.alu op dst a b).code overlap) (by simp [AllocState.emit]), (RegisterWrite.charged _ _).1]
    rfl
  case result op _ =>
    obtain ⟨dst,_,rfl⟩ := ok
    let delay := s.operandEnd.getD 0 + (if usesDivision op then divGap else mulGap) - s.cycles
    let w := RegisterWrite.result op dst
    cases h : usesDivision op <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [suffix s (linearWait delay ++ w.code overlap) (by
        simp [delay,h,w,AllocState.emit,AllocState.wait,Array.append_assoc]),
        wait_cost,(RegisterWrite.charged _ _).1] <;>
      simp [delay,h,w,AllocState.emit,AllocState.wait,Nat.add_assoc]
  case operands =>
    obtain ⟨a,_,b,_,rfl⟩ := ok
    rw [suffix s [.opl a b] (by simp [AllocState.emit])]
    rfl

/-- Parallel copies use distinct transient registers for sources before
    assigning the fixed argument registers, including swaps and fan-out. -/
def moveArgs (fn : RTFunc k) (args : List Operand) : Option (List Instr) := do
  guard (args.length ≤ 8)
  let temp (i : Nat) := BitVec.ofNat 8 (if i < 4 then 8+i else 12+i)
  if args.zipIdx.all (fun (a,i) => match a with
      | .value (.arg j) => j.val == i | _ => false) then return []
  let src ← args.zipIdx.mapM fun (a,i) => do
    return Instr.alu .bor (temp i) (← allocOperand fn a) (.imm 0)
  let dst := args.zipIdx.map fun (_,i) =>
    Instr.alu .bor (BitVec.ofNat 8 (argAddress i)) (.reg (temp i)) (.imm 0)
  return src ++ [.nop .next] ++ dst ++ [.nop .next]

end RTMQ.Lowering
