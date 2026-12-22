import RTMQ.Analysis.HeldLatch
import Scheduling
import RTMQ
import RTMQ.Machine.LinkClock
import RTMQ.Conversion.ScheduleToMachine.Preparation
import RTMQ.SpecAudit
import RTMQ.Conversion.ProgramToMachine.GpioExecution
import RTMQ.Conversion.ProgramToMachine.Feedback
import RTMQ.Conversion.ProgramToMachine.Broadcast
import RTMQ.Checker.Gate
import RTMQ.Checker.Update
import RTMQ.Checker.Pulse
import RTMQ.Checker.Nested
import RTMQ.Checker.FlexTimer
import RTMQ.Checker.CsrFrame
import RTMQ.Checker.Reentry
import RTMQ.Checker.Scan.Launch
import RTMQ.Audit.Policy

namespace RTMQ.Audit
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

theorem anchor_decode_encode (i : Instr) :
    decode (encode i) = some i :=
  decode_encode i

theorem anchor_link_cfg_sound {B : Type} [BoardIO B] [PcBlindBoard B]
    {blocks : Array LinkBlock} {sym : SymTab} {im : Array Word}
    {s u : NodeState (CohExt B)} {n : Nat}
    (linked : linkProgram blocks = some (sym, im))
    (run : SymbolicCfgRun blocks sym s u n) :
    runImage im n s = some u :=
  link_cfg_sound linked run

theorem anchor_execution_and_refinement {P : Type} {fuel callerF : Nat} {im : Array Word}
    {k : BoardKind} {id : Nat} {fs : Array (RTFunc k)}
    {io : PeripheralSemantics k P} {observe : CohExt k.State → P}
    {s : NodeState (CohExt k.State)}
    (run : ReferenceRun fs io observe id fuel callerF s im) :
    EmittedImage fs run.client s.stk.toNat callerF im ∧
      runImage im run.fetches s = some run.exit ∧
      run.exit.pc = s.pc + 1 ∧ run.exit.stk = s.stk ∧
      CallerFrame s.stk.toNat callerF s run.exit ∧
      kernelValues run.exit = kernelValues s ∧
      runReference fs io id fuel (returnValues run.inputCount s) (observe s.ext) =
        some (observe run.exit.ext, returnValues run.outputCount run.exit) :=
  run.execution_and_refinement

theorem anchor_checkReferenceRun_sound {P : Type} [DecidableEq P] {fuel callerF : Nat}
    {im : Array Word} {k : BoardKind} {id : Nat} {fs : Array (RTFunc k)}
    {client : Array LinkBlock} {io : PeripheralSemantics k P} {observe : CohExt k.State → P}
    {s : NodeState (CohExt k.State)} {path : List (Nat × Bool)}
    {run : ReferenceRun fs io observe id fuel callerF s im}
    (ok : checkReferenceRun fs client io observe id fuel callerF s path = some ⟨im, run⟩) :
    EmittedImage fs client s.stk.toNat callerF im ∧
      runImage im run.fetches s = some run.exit ∧
      runReference fs io id fuel (returnValues run.inputCount s) (observe s.ext) =
        some (observe run.exit.ext, returnValues run.outputCount run.exit) := by
  obtain ⟨emitted, _, fetch, _, _, _, _, refines⟩ := checkReferenceRun_sound ok
  exact ⟨emitted, fetch, refines⟩

theorem anchor_callIso_roundtrip {B : Type} [BoardIO B] [PcBlindBoard B]
    {k : BoardKind} {fn : BitVec 20} {callerF : Nat}
    {effects : CohExt B → List Word → Prop} {im : Array Word}
    (s : NodeState (CohExt B)) (b : IsoBody k)
    (cert : IsoExecution b s fn callerF effects)
    (q : Quiet s) (high : highForPtr s = 0) (target : fn.toNat < ichCapacity)
    (callWord : im[s.pc]? = some (encode (.clo ptrAddr fn .pause)))
    (code : EncodedAt im fn.toNat (b.prefixWords ++ [b.retWord]))
    (independent : ∀ i ∈ b.prefixWords, i.pcIndependent = true)
    (room : fn.toNat + b.prefixWords.length < ichCapacity) :
    runImage im (1 + (b.prefixWords.length + 1)) s = some cert.exit ∧
      cert.exit.pc = s.pc + 1 ∧ cert.exit.stk = s.stk ∧
      cert.exit.wallClock = s.wallClock + (b.overhead + b.cycles) ∧
      CallerFrame s.stk.toNat callerF s cert.exit ∧
      kernelValues cert.exit = kernelValues s ∧
      effects cert.exit.ext (returnValues b.returns cert.exit) :=
  callIso_roundtrip_sound s b cert q high target callWord code independent room

theorem anchor_compileRTProgram_succeeds {r : Rig} {d : ParamDomain}
    {k : RTProgram r d} {fab : BroadcastPlan r} {env : RTProgramCompiler.RigEnv r}
    {boards : BoardId r → ProgramCFG.ImageFamily d}
    (ok : checkRTProgram fab env k = .ok boards) (j : d.Index) :
    compileRTProgram fab env k j = .ok (fun i => ((boards i).sym, (boards i).image j)) ∧
      ∀ i, linkProgram (ProgramCFG.blocksAt (boards i).blocks j) =
        some ((boards i).sym, (boards i).image j) :=
  compileRTProgram_succeeds ok j

theorem anchor_compileRTProgram_sound {P : Type} {r : Rig} {d : ParamDomain}
    {k : RTProgram r d} {fab : BroadcastPlan r} {env : RTProgramCompiler.RigEnv r}
    {boards : BoardId r → ProgramCFG.ImageFamily d}
    {j : d.Index} {io : RTProgramInputs r P} {a : RTProgramState r P}
    {entries : BoardStates r}
    (ok : checkRTProgram fab env k = .ok boards)
    (exec : CertifiedShot fab env boards k j io a entries) :
    compileRTProgram fab env k j = .ok (fun i => ((boards i).sym, (boards i).image j)) ∧
      k.reference io j a = some exec.refExit ∧
      MachineRTProgramRun fab (fun i => (boards i).image j) entries exec.exits ∧
      ∀ i, (exec.exits i).holdAt.isSome = true ∧
        (exec.exits i).resumeMisaligned = false ∧
        (exec.exits i).stk = (entries i).stk ∧
        observeIsland r.boards[i].kind (exec.exits i).ext.board = exec.refExit.observation i :=
  compileRTProgram_sound ok exec

run_cmd checkProduction

end RTMQ.Audit
