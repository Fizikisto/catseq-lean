import Tests.MachineFixture
import Conversion.CatSeqToRTMQ.Indexed.Pulses
import Pipeline.RTMQ.Artifact

namespace Tests.DynamicIoV43
open RTMQ.Spec RTMQ.IR RTMQ.Lowering CatSeq RTProgramCompiler IslandChecker

private abbrev dom : ParamDomain := ⟨0,0⟩
private abbrev pair (k : BoardKind) : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨k,0,fun _ => 0⟩]⟩
private abbrev caps : RwgCaps := ⟨4,3⟩
private abbrev rig := pair (.rwg caps)
private abbrev Program := CompileM rig
private def channel (i : Fin 4) := (RfBank.lane (rig := rig) (n := 4)
  {board := 1, caps, kindEq := rfl, port := 0} i)
private def pause : Program Unit := CompileM.Core.wait (512·ns)
private def ftWord : Word := 0x89abcdef
private def apWord : Word := 0xabcde

private def multiTone : SubM (.rwg caps) Unit := do
  let ft ← SubM.readScratch (.literal 0)
  let ap ← SubM.readScratch (.literal 1)
  for i in ([0,1] : List (Fin 128)) do
    SubM.writeRwgToneData {
      sbg := i, freqScale := some (.literal 0xff), ampScale := some (.literal 10),
      ft := #v[some (.value ft),none,none,none], ap := #v[some (.value ap),none,none,none]}
  SubM.ret []

private def toneEffect (_ : Nat) (obs : IslandObservation) := {obs with rf := obs.rf.map fun (rf : ToneObservation) =>
  let staged := ([(1,0x11700000),(2,ftWord),(6,0x11200000),(7,apWord)] : List (Nat × Word)).foldl (init := rf.tones)
    fun (table : ToneTable) (row,w) => table.set! row ((table[row]!.set 0 w).set 1 w)
  {rf with tones := staged}}

private def tones (patch : Fin 4) : Program Unit := do
  let f ← Tests.MachineFixture.subroutine 1 0 multiTone
  for i in ([2,1,0] : List (Fin 4)) do
    Pulses.Rwg.setStaticTone (channel i) {freq := .mhz 1, amp := .permille 100, phaseReset := i == 0}
    pause
  CompileM.runIsoSubroutine f [] toneEffect
  pause
  CompileM.commitPort (channel 0)
  pause
  CompileM.updateTone (channel patch) {amp? := some (.permille 200)}
  pause

private def toneCheck : Option Bool := do
  let (_, .island m,env) ← (tones 2).runRTProgram.toOption | none
  let input : State (.rwg caps) := {ext := {
    board := {}, scratch := ((Vector.replicate 16384 0).set 0 ftWord).set 1 apWord}, rsm := 4}
  let plan ← IslandScheduler.prepare .loopFixed3Word m 1 (env 1).functions 0 0
  let ⟨_,cert⟩ ← IslandChecker.check plan 0 input
  let captured := cert.exit.ext.board.captured
  return ([0,1] : List (Fin 128)).all fun i => captured[i].any fun rows =>
    rows[2] == ftWord && rows[7] == apWord && rows[1] == 0x11700000 && rows[6] == 0x11200000

private def shadowGuard := match (tones 0).runRTProgram with
  | .error e => e == "RF tone shadow is unknown"
  | _ => false

private def checkedBody (fn : RTFunc k) (s : State k) := do
  let lib ← compileRTFunc #[fn] 0 0 0
  let body ← (← lib.functions[0]?).isoBody?
  return (body.words,← checkRegAlloc body.words s)

private def cooldown : Option Bool := do
  let fn ← (SubM.build 0 (do
    SubM.emitOp (k := .rwg caps) (.rwgCommit 1 0 0 0)
    SubM.writeRwgToneData {sbg := 0}
    SubM.ret [])).toOption
  let (words,_) ← checkedBody fn {ext := {board := {}}}
  let select ← words.findIdx? (· == .sfs fteAddr (.direct 0))
  let commit ← words.findIdx? (· == .amk sbgAddr (.xp 1 0) (.imm 1) .next)
  return linearBodyCycles (words.take select) == linearBodyCycles (words.take commit) + parUpdCycles

-- Compare direct and register levels on IO1 while IO0 remains high.
private def rspLevels : Option Bool := do
  let pin := TtlOut.rsp (r := pair .rsp) 1 rfl 1
  for (value, expected) in [(0, 0x2030), (2, 0x3030)] do
    for dynamic in [false,true] do
      let body : SubM .rsp Unit := do
        let level ← if dynamic then pure (.reg (← SubM.param 0)) else pure (.const value)
        pin.localRt.set level
        SubM.ret []
      let fn ← (SubM.build 1 body).toOption
      let s : State .rsp := {ext := {board := {extDio := 0x30}}}
      let (_, u) ← checkedBody fn {s with tcsMem := s.tcsMem.set 2 (BitVec.ofNat 32 value.toNat)}
      unless u.ext.board.extDio == expected do return false
  return true

private def dacBody : SubM .rsp Unit := do
  SubM.writeRspDacReg 1 (← SubM.param 0)
  SubM.ret []

private def dacCheck : Option Bool := do
  let dirty : Word := 0xabc12345
  let fn ← (SubM.build 1 dacBody).toOption
  let io : PeripheralSemantics .rsp Word := {step := fun op _ => match op with
    | .dacInp 1 x => some (x.zeroExtend 32,none)
    | _ => none}
  let ref ← runReference #[fn] io 0 1 [dirty] 0
  let s : State .rsp := {ext := {board := {}}}
  let (_,u) ← checkedBody fn {s with tcsMem := s.tcsMem.set 2 dirty}
  let reg : CompileM (pair .rsp) _ := Tests.MachineFixture.subroutine 1 1 dacBody
  let (f,_,_) ← reg.runRTProgram.toOption
  return ref == (0x12345,[]) && u.ext.board.dac == #v[0,0x12345] && f.clobbers == [.output 1 33]

private def scratchEncoding : Option Bool := do
  let fn : RTFunc .master := ⟨1,0,#[⟨1,[],.ret []⟩]⟩
  let dst := Value.localSlot 0
  let fast ← allocStmt fn {} (.readScratch dst (.literal 127))
  let dynamic ← allocStmt fn {} (.readScratch dst (.value (.arg 0)))
  let negative ← allocStmt fn {} (.readScratch dst (.literal 0xff))
  let masked (src : RegOrImm8) : List Instr := [.glo 18 0x3fff,.sfs scpAddr (.direct 0),.alu .and_ 19 src (.reg 18),
    .nop .next,.amk scpAddr (.reg 1) (.reg 19) .pause,.nop .next,.csr 20 scpAddr,.nop .next]
  let mem := (Vector.replicate 16384 (0 : Word)).set 16383 0xfedcba98
  let out ← checkRegAlloc negative.words.toList ({ext := {board := {}, scratch := mem}} : NodeState MasterExt)
  return fast.words == #[.sfs scpAddr (.direct 0),.clo scpAddr 127 .pause,.nop .next,.csr 20 scpAddr,.nop .next] &&
    dynamic.words.toList == masked (.reg 2) && negative.words.toList == masked (.imm 0xff) &&
    fast.cycles == 11 && dynamic.cycles == 14 && readTcs out.toCoreState 20 == some 0xfedcba98

private def toneGuards := Id.run do
  let stage (spec : RwgDynTone) := (SubM.build (k := .rwg .basic) 0 (SubM.writeRwgToneData spec *> SubM.ret [])).isOk
  return !stage {sbg := 1} && !stage {sbg := 0, ft := #v[none,some (.literal 0),none,none]} &&
    !stage {sbg := 0, apeBase := 0x06000000} && stage {sbg := 0, apeBase := 0x06000000, writeApe := false}

private def inherited : Option Bool := do
  let fn ← (SubM.build 1 dacBody).toOption
  let wrapper (callee : Nat) : RTFunc .rsp :=
    ⟨0,0,#[⟨1,[],.call callee [.value (.arg 0)] 1⟩,⟨0,[],.ret []⟩]⟩
  let registration : CompileM (pair .rsp) _ := do
    let _ ← CompileM.defSubroutine 1 fn [.output 1 33]
    let _ ← CompileM.defSubroutine 1 (wrapper 0)
    CompileM.defSubroutine 1 (wrapper 1)
  let (callee,_,_) ← registration.runRTProgram.toOption
  return callee.clobbers == [.output 1 33]

private def request : SubM .master Unit := do
  let dst ← SubM.constImm 0x1234
  let hi ← SubM.constImm 0xabcd1234
  SubM.sendFrame dst (.literal 9) hi (.literal 0xfe)
  SubM.ret [hi]

-- Keep the compiled client and function fixed. Only the proposed path,
-- fuel or observation varies across these translation-validation checks.
private def referenceChecks : Option Bool := do
  let fn ← (SubM.build 0 request).toOption
  let client : Array LinkBlock := #[⟨[],.call 2 1⟩, ⟨[],.haltHold⟩]
  let semantics : PeripheralSemantics .master Nat := {
    step := fun _ _ => none
    sendFrame := fun _ _ _ _ n => some (n+1) }
  let observe := fun (e : MasterExt) => e.sent.length
  let s : NodeState MasterExt := {ext := {board := {}}}
  let check := fun path fuel obs =>
    (checkReferenceRun #[fn] client semantics obs 0 fuel 0 s path).isSome
  let path := [(2,true)]
  return check path 1 observe && !check [(1,true)] 1 observe &&
    !check path 0 observe && !check path 1 (fun _ => 0)

private def response : SubM .master Unit := do
  let lo ← SubM.readScratch (.literal 11)
  let hi ← SubM.readScratch (← SubM.param 0)
  SubM.ret [← SubM.xor_ lo hi]

private abbrev mailRig := pair .rsp
private def fabric : BroadcastPlan mailRig := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,0xffff,7,16⟩
private def program : CompileM mailRig Unit := do
  let send ← Tests.MachineFixture.subroutine 0 0 request
  let read ← Tests.MachineFixture.subroutine 0 1 response
  CompileM.masterCall send.id
  CompileM.waitForCut (.message ⟨0,5⟩)
  CompileM.repeatUntil 2 (CompileM.masterCall read.id [0x400a])
  CompileM.setTtl (.master 0 rfl 3) false

private def result := Tests.MachineFixture.image fabric program
private def ofOk (x : Except String α) (h : x.isOk) : α := match x with | .ok v => v
private def artifact := ofOk result (by decide +kernel)
private abbrev code := shotCode artifact.fab artifact.env artifact.plans artifact.rtProgram 0
private def entries : BoardStates mailRig
  | ⟨0,_⟩ => {ext := {board := {ttl := 8}}}
  | ⟨1,_⟩ => {ext := {board := {}}}
private def initial : RTProgramState mailRig Nat := ⟨0,0,fun i => observeIsland _ (entries i).ext.board,0⟩
private def payloadHi : Word := 0xdeadbeef
private def payloadLo : Word := 0x89123456
private def io : RTProgramInputs mailRig Nat where
  islandStart := fun t _ => t
  finishIsland := Nat.add
  trigger := fun _ _ => none
  scpData := fun t s => if t == 5 then some {s with externalState := 200+3+1+31} else none
  -- Retry initialization, argument load, call/body/return, predicate, wake, decision, footer.
  call := fun fn _ s => if fn == 0 then some (0xabcd1234,s) else
    some (payloadHi ^^^ payloadLo,{s with externalState := s.externalState+3+2+10+30+10+2+31+41+13})
  barrier := fun _ _ s => some s

private def callEvidence (c : ShotCode mailRig dom) (fn : Nat) (s : NodeState MasterExt) : Option (CallEvidence c 0 fn s Nat) := do
  let blocks := ProgramCFG.blocksAt (c.boards 0).blocks c.j
  let first := (← blocks.findIdx? (fun b => b.term == .haltHold))+1
  let cfg := c.env 0
  let lib ← compileRTFunc cfg.functions first s.stk.toNat cfg.callerWidth
  let (entry,_) ← lib.callTarget? fn
  let semantics : PeripheralSemantics .master Nat := {
    step := fun _ _ => none
    sendFrame := fun dst tag hi lo n => do
      guard (dst == 0x1234 && tag == 9 && hi == 0xabcd1234 && lo == 0xfffffffe)
      pure (n+1)
    readScratch := fun idx n => do
      guard (idx == 10 || idx == 11)
      pure (n,if idx == 10 then payloadHi else payloadLo) }
  let observe := fun (e : MasterExt) => e.sent.length
  let ⟨im,cert⟩ ← checkReferenceRun cfg.functions (blocks.extract 0 first) semantics observe fn 1 cfg.callerWidth s [(entry,true)]
  if h : im = c.images 0 then return ⟨semantics,observe,1,h ▸ cert⟩ else none

private def inputs (c : ShotCode mailRig dom) : ShotInputs c Nat where
  trigger := fun _ _ _ => none
  scpData := fun tag _ _ => if tag == 5 then some (200,payloadHi,payloadLo,3) else none
  call
    | ⟨0,_⟩ => callEvidence c
    | ⟨1,_⟩ => fun _ _ => none

private def shot := certifyShot artifact.fab artifact.env artifact.plans artifact.rtProgram 0 io initial entries (inputs code)

private def requestFrame : Frame := #v[0xfffffffe,0xabcd1234,9,0x1234]

private abbrev MailCert := CertifiedShot artifact.fab artifact.env artifact.plans artifact.rtProgram 0 io initial entries
private abbrev facts (c : MailCert) : Prop :=
    (24,requestFrame) ∈ (c.exits 0).ext.sent ∧ (c.exits 0).ext.scratch[10] = payloadHi ∧
    (c.exits 0).ext.scratch[11] = payloadLo ∧ (c.exits 0).ext.board.ttl = 0 ∧ c.refExit.attempts = 1

private def completed : Option (Subtype facts) := do
  let cert ← shot
  if h : facts cert then return ⟨cert,h⟩ else none

private theorem accepted : completed.isSome := by decide +kernel

theorem certifiedMailbox :
    ∃ out : BoardStates mailRig, MachineRTProgramRun artifact.fab (artifact.imagesAt 0) entries out ∧
      (24,requestFrame) ∈ (out 0).ext.sent ∧ (out 0).ext.scratch[10] = payloadHi ∧
      (out 0).ext.scratch[11] = payloadLo ∧ (out 0).ext.board.ttl = 0 ∧
      ∃ ref, artifact.rtProgram.reference io 0 initial = some ref ∧ ref.attempts = 1 ∧
        ∀ i, (out i).holdAt.isSome ∧ (out i).resumeMisaligned = false ∧
          observeIsland _ (out i).ext.board = ref.observation i := by
  let cert := (completed.get accepted).val
  obtain ⟨sent,hi,lo,off,count⟩ := (completed.get accepted).property
  obtain ⟨_,ref,run,post⟩ := compileRTProgram_sound artifact.ok cert
  exact ⟨cert.exits,run,sent,hi,lo,off,cert.refExit,ref,count,fun i => ⟨(post i).1,(post i).2.1,(post i).2.2.2⟩⟩

theorem peripheralWrites : cooldown = some true ∧ dacCheck = some true := by decide +kernel

theorem allocationAndGuards : scratchEncoding = some true ∧ toneGuards ∧ inherited = some true := by decide +kernel

def check : IO Unit := do
  for (label,ok) in [("RSP level and direction",rspLevels == some true), ("reference call",referenceChecks == some true),
      ("mailbox",completed.isSome),("allocation",scratchEncoding == some true),
      ("capabilities",toneGuards),("transitive effects",inherited == some true),("tone capture",toneCheck == some true),
      ("tone shadow",shadowGuard),("port cooldown",cooldown == some true),("DAC",dacCheck == some true)] do
    unless ok do throw (IO.userError s!"dynamic I/O regression: {label}")

end Tests.DynamicIoV43
