import RTMQ.Spec.Boards
import Lean
namespace RTMQ.SpecAudit
open RTMQ.Spec
theorem roundtrip (i : Instr) : decode (encode i) = some i := decode_encode i
theorem sbgWord : encode (.amk sbgAddr (.reg 6) (.reg 6) .next) = 0x21D70606#32 := rfl
theorem nopWords : encode (.nop .next) = 0x00D00000#32 ∧ encode (.nop .hold) = 0x00E00000#32 ∧
    encode (.nop .pause) = 0x00F00000#32 := by decide
private def master : NodeState MasterExt := {ext := {board := {}}}
private def rwg : NodeState RwgExt := {ext := {board := {}}}
private def run [Peripherals E] (s : NodeState E) (xs : List Instr) := xs.foldlM stepInstr s
private def clocks (s : NodeState E) := (s.wallClock, s.fetchAt)
theorem resumeRunning : resumeAt master 0 = none := by decide +kernel
theorem resumeEarly : ((stepInstr master (.nop .hold)).bind (resumeAt · 1)) = none := by decide +kernel
private def overflow := {master with stk := 4064}
theorem windowReadOverflow : stepInstr overflow (.opl 32 (.imm 1)) = none := by decide +kernel
theorem windowWriteOverflow : stepInstr overflow (.glo 32 1) = none := by decide +kernel
private def moveStack := Instr.clo stkAddr 64 .next
private def decrementStack := Instr.amk stkAddr (.xp 3 0) (.imm (-16)) .next
theorem negativeStackThenClo :
    (stepInstr master decrementStack).map (·.stk) = some 0xFFFFFFF0 ∧
    (run master [decrementStack, .clo stkAddr 0 .next]).map (·.stk) = some 0xfff00000 := by decide +kernel
theorem chiDestination : (run master [.chi stkAddr 0xABC, .clo rsmAddr 2 .next, .clo stkAddr 0 .next]).map
    (fun s => (s.rsm, s.stk)) = some (2,0xABC00000) := by decide +kernel
theorem highDoesNotTrigger :
    (run master [.chi timAddr 1, .chi frmAddr 0x123]).map
      (fun s => (s.ext.tim, s.ext.deadline, s.ext.sent.isEmpty, s.ext.frm.getD 0 0)) =
      some (0x100000, none, true, 0x12300000) := by decide +kernel
theorem chiConsumed : (run master [.chi stkAddr 0xABC, .clo stkAddr 7 .next]).map
    (fun s => (s.stk, s.chiStaged)) = some (0xABC00007,none) := by decide +kernel
theorem chiInterrupted : [Instr.nop .next, decrementStack, .sfs frmAddr (.direct 2)].map
    (fun i => (run master [.chi stkAddr 0xABC, i, .clo stkAddr 0 .next]).map (·.stk)) =
    [some 0xABC00000, some 0xABB00000, some 0xABC00000] := by decide +kernel
theorem windowWriteEarly : run master [moveStack, .glo 32 1] = none := by decide +kernel
theorem windowReadEarly : run master [moveStack, .nop .next, .nop .next, .nop .next, .opl 32 (.reg 0)] = none := by decide +kernel
theorem fixedAfterStack : (run master [moveStack, .opl 2 (.imm 1), .glo 31 12]).isSome = true := by decide +kernel
theorem fixedWriteAfterStack : (run master [moveStack, .glo 2 7]).map (fun s => s.tcsMem.getD 2 0) =
    some 7 := by decide +kernel
theorem windowAtBoundary : (run master [moveStack, .nop .next, .glo 32 5, .nop .next, .nop .next,
    .opl 32 (.imm 1)]).map (·.op0) = some 5 := by decide +kernel
theorem zeroDiv : stepInstr master (.mulDiv .div 2) = none := by decide +kernel
theorem zeroMod : stepInstr master (.mulDiv .mod 2) = none := by decide +kernel
private def operands := Instr.opl 1 (.reg 1)
theorem earlyPlo : run master [operands, .mulDiv .plo 2] = none := by decide +kernel
theorem earlyPhi : run master [operands, .mulDiv .phi 2] = none := by decide +kernel
theorem earlyDiv : run master ([operands] ++ List.replicate 4 (.nop .pause) ++ [.mulDiv .div 2]) = none := by decide +kernel
theorem earlyMod : run master ([operands] ++ List.replicate 4 (.nop .pause) ++ [.mulDiv .mod 2]) = none := by decide +kernel
theorem immutableZero : stepInstr master (.glo 0 7) = none := by decide +kernel
theorem immutableOnes : stepInstr master (.glo 1 7) = none := by decide +kernel
theorem immutableLink : stepInstr master (.clo lnkAddr 7 .next) = none := by decide +kernel
theorem protectedRegs : [faiAddr,macAddr,bplAddr,excAddr].all
    (fun a => (stepInstr master (.amk a (.reg 1) (.imm 0) .pause)).isNone) = true := by decide +kernel
theorem excUnsupported : [Instr.chi excAddr 0, .clo excAddr 0 .next,
    .amk excAddr (.xp 1 0) (.reg 1) .next, .amk excAddr (.xp 2 0) (.reg 1) .hold,
    .clo ehnAddr 0 .next].all (fun i => (stepInstr master i).isNone) = true := by decide +kernel

theorem excHandlingSeparate :
    (run {master with excFlags := 6} [.amk excAddr (.xp 2 0) (.reg 1) .next, .nop .pause,
      .csr 16 excAddr, .csr 17 excAddr]).map
      (fun s => (s.excEnable,s.excFlags,s.tcsMem[16],s.tcsMem[17])) =
      some (2,0,6,0) := by decide +kernel

theorem jumpWithoutPause : stepInstr master (.clo ptrAddr 1 .next) = none := by decide +kernel
theorem untakenWithoutPause : stepInstr master (.amk ptrAddr (.reg 0) (.imm 0) .next) = none := by decide +kernel
theorem jumpOutside : stepInstr master (.clo ptrAddr 131072 .pause) = none := by decide +kernel
theorem jumpNegative : stepInstr master (.amk ptrAddr (.xp 3 0) (.imm 255) .pause) = none := by decide +kernel
theorem rwgCsm : stepInstr rwg (.clo csmAddr 1 .next) = none := by decide +kernel
theorem rwgCtr : stepInstr rwg (.csr 2 ctrAddr) = none := by decide +kernel
private def strobe := Instr.amk sbgAddr (.xp 1 0) (.xp 1 0) .next
private def afterStrobe (slots : Nat) (i : Instr) := run rwg ([strobe] ++ List.replicate slots (.nop .next) ++ [i])
theorem earlyStrobe : run rwg [strobe, strobe] = none := by decide +kernel
theorem strobeAt13 : afterStrobe 12 strobe = none := by decide +kernel
theorem strobeAt14 : (afterStrobe 13 strobe).map (fun s => s.ext.board.trace.map ObsEvent.cycle) =
    some [14,0] := by decide +kernel
theorem earlyTone : afterStrobe 12 (.clo ap0Addr 7 .next) = none := by decide +kernel
theorem legalTone : (afterStrobe 13 (.clo ap0Addr 7 .next)).map
    (fun s => (s.ext.board.tones.getD 7 (.replicate 128 0)).getD 0 0) = some 7 := by decide +kernel
theorem illegalFte : run rwg [.chi fteAddr 0x60, .clo fteAddr 0 .next] = none := by decide +kernel
theorem illegalApe : run rwg [.chi apeAddr 0xA0, .clo apeAddr 0 .next] = none := by decide +kernel

theorem timerWait : (run {master with rsm := 4} [.chi timAddr 0, .clo timAddr 10 .next, .nop .hold]).map clocks =
    some (11,11) := by decide +kernel
theorem timerMasked : (run master [.clo timAddr 10 .next, .nop .hold]).bind (·.holdAt) = some 3 := by decide +kernel
private def caller := {master with pc := 12}
private def call := Instr.clo ptrAddr 100 .pause
private def position (s : NodeState E) := (s.pc, s.lnk, clocks s)
theorem callLink : (stepInstr caller call).map position = some (100,13,(10,10)) := by decide +kernel
theorem leafReturn : (run caller [call, .amk ptrAddr (.xp 2 0) (.csr lnkAddr) .pause]).map position =
    some (13,101,(20,20)) := by decide +kernel
theorem untaken : (stepInstr caller (.amk ptrAddr (.reg 0) (.imm 1) .pause)).map position = some (13,0,(7,7)) := by decide +kernel
theorem multiply : (run master [operands, .nop .pause, .mulDiv .phi 2, .mulDiv .plo 3]).map
    (fun s => (s.tcsMem.getD 2 0, s.tcsMem.getD 3 0, clocks s)) = some (0xFFFFFFFE,1,(10,10)) := by decide +kernel
private def slave := run rwg [.clo rsmAddr 2 .next, .sfs scpAddr (.direct 2), .chi scpAddr 0x800,
  .clo scpAddr 7 .next, .nop .hold]
private def remote (t : Nat) (v : BitVec 20) := do
  let s ← injectRemoteInstr (← slave) t (.glo 2 42)
  let s ← injectRemoteInstr s (t+1) (.sfs scpAddr (.direct 3))
  injectRemoteInstr s (t+2) (.clo scpAddr v .next)
theorem frameStartsDuringArming : (remote 5 7).map clocks = some (7,7) := by decide +kernel
theorem remoteWake : (remote 6 7).map (fun s => (s.pc, clocks s, s.holdAt, s.tcsMem.getD 2 0)) =
    some (5,(8,8),none,42) := by decide +kernel
theorem remoteMismatch : (remote 6 8).bind (·.holdAt) = some 6 := by decide +kernel
-- Both SCP monitors enabled for value 7, with COD selected for the remote instruction.
private def monitored := {rwg with
  rsm := 2, cursor := rwg.cursor.set! scpAddr.toNat 3,
  ext.scp := #[0,0x80000007,0x80000007,0].toVector}
private def arming := stepLocal monitored (.nop .hold) false
private def codeAt (s : NodeState RwgExt) (t : Nat) := injectRemoteInstr s t (.clo scpAddr 7 .next) 3
private def dataAt (s : NodeState RwgExt) (t : Nat) := receiveData s t 7 23 42 3
private def faultFlags (s : NodeState RwgExt) := (s.pendingResume, s.resumeMisaligned, csrValue s excAddr true)
private def wakeState (s : NodeState RwgExt) := (s.pendingResume, s.resumeMisaligned, s.holdAt, clocks s)
theorem holdArmingWindow : arming.map (fun s => (s.wallClock,s.holdAt)) = some (1,some 2) := by decide +kernel
theorem frameArrivalWindow :
    codeAt monitored 1 = none ∧ dataAt monitored 1 = none ∧
    arming.bind (codeAt · 0) = none ∧ arming.bind (dataAt · 0) = none := by decide +kernel
theorem earlyCodeFault :
    (arming.bind (codeAt · 1)).map faultFlags = some (true,true,some 2) ∧
    (arming.bind (codeAt · 1)).bind (stepInstr · (.nop .next)) = none := by decide +kernel
theorem runningCodeFault :
    (codeAt monitored 0).map faultFlags = some (true,true,some 2) ∧
    (codeAt monitored 0).bind (stepInstr · (.nop .next)) = none := by decide +kernel
theorem earlyDataFault :
    (arming.bind (dataAt · 1)).map faultFlags = some (true,true,some 2) ∧
    (arming.bind (dataAt · 1)).bind (stepInstr · (.nop .next)) = none := by decide +kernel
theorem runningDataFault :
    (dataAt monitored 0).map faultFlags = some (true,true,some 2) ∧
    (dataAt monitored 0).bind (stepInstr · (.nop .next)) = none := by decide +kernel
theorem codeWakeAtReady : (arming.bind (codeAt · 2)).map wakeState =
    some (false,false,none,(5,5)) := by decide +kernel
theorem dataWakeAfterReady : (arming.bind (dataAt · 4)).map wakeState =
    some (false,false,none,(7,7)) := by decide +kernel
private def rewriteAfterFault := (codeAt monitored 0).bind (fun s => injectRemoteInstr s 0 (.clo rsmAddr 2 .next))
theorem rsmPreservesException : rewriteAfterFault.map faultFlags = some (true,true,some 2) ∧
    rewriteAfterFault.bind (stepInstr · (.nop .next)) = none := by decide +kernel
theorem gloSign : (stepInstr master (.glo 2 0x80001)).map (fun s => s.tcsMem.getD 2 0) = some 0xFFF80001 := by decide +kernel
theorem adjacentGhi : (run master [.glo 2 0x80001, .ghi 2 0x123]).map (fun s => s.tcsMem.getD 2 0) =
    some 0x12380001 := by decide +kernel
theorem earlyTcs : run master [.glo 2 1, .opl 2 (.reg 1)] = none := by decide +kernel
theorem counterEarly : run master [.clo csmAddr 1 .next, .csr 2 ctrAddr] = none := by decide +kernel
theorem counterReady : (run master [.clo csmAddr 1 .pause, .csr 2 ctrAddr]).isSome = true := by decide +kernel
theorem emptyFetch : fetchStep #[] master = none := by decide +kernel
theorem outsideFetch : fetchStep #[encode (.nop .next)] {master with pc := ichCapacity} = none := by decide +kernel

theorem fetchTimer : (runImage #[encode (.chi timAddr 0), encode (.clo timAddr 10 .next),
    encode (.nop .hold)] 3 {master with rsm := 4}).map clocks = some (11,11) := by decide +kernel
theorem divReady : (run master ([.opl 1 (.imm 2)] ++ List.replicate 5 (.nop .pause) ++
    [.mulDiv .div 2, .mulDiv .mod 3])).map (fun s => (s.tcsMem.getD 2 0,s.tcsMem.getD 3 0)) =
    some (0x7FFFFFFF,1) := by decide +kernel
theorem rsmNoImmediateDischarge : (stepInstr {master with pendingResume := true} (.clo rsmAddr 2 .next)).map
    (fun s => (s.pendingResume,s.rsm)) = some (true,2) := by decide +kernel
theorem timerMin : stepInstr master (.clo timAddr 9 .next) = none := by decide +kernel
private def expired := run {master with rsm := 4} [.clo timAddr 15 .next, .nop .pause, .nop .pause]
theorem timerWhileRunning : expired.map (fun s => (s.pendingResume,s.resumeMisaligned,s.ext.deadline)) =
    some (true,true,none) ∧ expired.bind (stepInstr · (.nop .next)) = none := by decide +kernel
/-- A missed timer leaves diagnostic state but cannot retire local code.
This also excludes a fused RSM/HOLD or a putative fixed NOP repair. -/
theorem missedTimerQuarantined [BoardIO B] (s : NodeState (CohExt B)) (d : Nat)
    (armed : s.ext.deadline = some d) (due : d ≤ s.wallClock)
    (on_ : s.rsm[2] = true) (free : s.holdAt = none) :
    ∃ u, timerEvent s = some u ∧ u.pendingResume ∧ u.resumeMisaligned ∧
      u.excFlags = s.excFlags ||| 2 ∧ u.ext.deadline = none ∧ ∀ i w, stepLocal u i w = none := by
  refine ⟨{s with ext.deadline := none, pendingResume := true, resumeMisaligned := true, excFlags := s.excFlags ||| 2},
    ?_, rfl, rfl, rfl, rfl, ?_⟩
  · simp [timerEvent, armed, due, on_, free]
  · intro i w
    simp [stepLocal,guard]

theorem unresolvedHold [Peripherals E] (s : NodeState E) (pending : s.pendingResume = true)
    (i : Instr) (flow : i.flow = .hold) (w) : stepLocal s i w = none := by
  simp [stepLocal,flow,pending,guard]

private def mixedHold := run {rwg with rsm := 6} [.clo timAddr 10 .next, .nop .hold]
theorem timerPrecedesLateRemote : (mixedHold.bind (fun s => injectRemoteInstr s 11 (.clo rsmAddr 0 .next))) = none := by decide +kernel
theorem mixedTimer : (mixedHold.bind timerEvent).map clocks = some (10,10) := by decide +kernel
private def tagSlave := run {rwg with rsm := 2} [.sfs scpAddr (.direct 1), .chi scpAddr 0x800,
  .clo scpAddr 17 .next, .nop .hold]
theorem dataFrameWake : (tagSlave.bind (fun s => receiveData s 5 17 23 42)).map
    (fun s => (s.holdAt,clocks s,s.ext.scratch.getD 34 0,s.ext.scratch.getD 35 0)) = some (none,(5,5),23,42) := by decide +kernel
private def sendFrame := run master [.sfs frmAddr (.direct 3), .clo frmAddr 2 .next, .sfs frmAddr (.direct 2),
  .chi frmAddr 4, .clo frmAddr 9 .next, .sfs frmAddr (.direct 1), .chi frmAddr 0, .clo frmAddr 5 .next,
  .sfs frmAddr (.direct 0), .clo frmAddr 7 .next]
theorem pl1Sends : sendFrame.map (fun s => s.ext.sent.map (fun (t,f) => (t,f.toArray))) =
    some [(9,#[7,5,0x400009,2])] := by decide +kernel
theorem csrReadTooSoon : run master [.clo ledAddr 1 .next, .nop .next, .nop .next, .csr 2 ledAddr] = none := by decide +kernel
theorem subfileReadTooSoon : run master ([.sfs frmAddr (.direct 1)] ++ List.replicate 4 (.nop .next) ++
    [.csr 2 frmAddr]) = none := by decide +kernel
private def photonSource : NodeState MasterExt :=
  {master with ext.board.counterTape := fun t i => if i.val == 3 then BitVec.ofNat 20 (0x80000+t) else 0}
theorem counterSnapshot : (run photonSource [.sfs ctrAddr (.direct 3), .clo csmAddr 8 .pause, .csr 2 ctrAddr]).map
    (fun s => s.tcsMem.getD 2 0) = some 0xFFF80001 := by decide +kernel
theorem maskedPreload : (run master [.clo ctrAddr 0x1F .next, .amk ctrAddr (.xp 3 0) (.imm 0) .next,
    .clo csmAddr 1 .pause, .csr 2 ctrAddr]).map (fun s => s.tcsMem.getD 2 0) = some 0x1C := by decide +kernel
private def inputs := run master [.sfs dioAddr (.direct 0), .clo dioAddr 255 .next]
-- Low byte is input. Invert bit 0 and preserve the output latch on pin 8.
theorem rejectInputRead :
    (run {master with ext.board.extTtlIn := fun t => BitVec.ofNat 32 t}
      [.clo ttlAddr 256 .next, .clo dioAddr 255 .next, .sfs dioAddr (.direct 1),
       .clo dioAddr 1 .next, .csr 2 ttlAddr]).map (fun s => s.tcsMem.getD 2 0) =
      some 0x105 := by decide +kernel
theorem preserveInputEnables : inputs.bind (stepInstr · (.clo ttlAddr 1 .next)) = none := by decide +kernel
theorem maskedOutputs : (inputs.bind (stepInstr · (.amk ttlAddr (.xp 1 4) (.xp 1 4) .next))).map
    (fun s => s.ext.board.trace) = some [⟨2,ttlAddr,256,256,none⟩] := by decide +kernel
theorem rwgCoCommit : (run rwg [.glo 6 0x10003, .nop .next, .amk sbgAddr (.reg 6) (.reg 6) .next]).map
    (fun s => (s.ext.board.trace, s.ext.board.marks)) = some ([⟨2,sbgAddr,0x10003,0x10003,none⟩],1) := by decide +kernel
theorem markOwnership : stepInstr rwg (.clo ttlAddr 1 .next) = none := by decide +kernel
theorem separateRfPorts : (run rwg [strobe, .sfs fteAddr (.direct 32), .clo ap0Addr 7 .next]).map
    (fun s => (s.ext.board.tones.getD 7 (.replicate 128 0)).getD 32 0) = some 7 := by decide +kernel

theorem captureRoutedTone : (run rwg [.clo ap0Addr 7 .next, strobe]).bind (fun s =>
    (s.ext.board.captured.getD 0 none).map (fun tone => tone.getD 7 0)) = some 7 := by decide +kernel

private def basic : NodeState (RwgExt .basic) := {ext := {board := {}}}

theorem basicToneSlots :
    run basic [.sfs fteAddr (.direct 1), .clo ft0Addr 9 .next] = none ∧
    (run basic [.sfs fteAddr (.direct 32), .clo ft0Addr 9 .next,
      .clo sbgAddr 16 .next]).map (fun s =>
        ((s.ext.board.captured.getD 32 none).map (·.getD 2 0),
          (s.ext.board.captured.getD 33 none).isSome)) = some (some 9,false) := by decide +kernel

theorem basicRampLimits :
    [ft1Addr,ap1Addr].all (fun a => (stepInstr basic (.clo a 0 .next)).isNone) ∧
    [fteAddr,apeAddr].all (fun a =>
      [0x020,0x040,0x080,0x200,0x400,0x800].all (fun hi =>
        (run basic [.chi a hi, .clo a 0 .next]).isNone) &&
      (run basic [.chi a 0x100, .clo a 0 .next]).isSome) := by decide +kernel

theorem staticRoutes (caps : RwgCaps) (s : CoreState) (e : RwgState caps) (m v : Word) :
    BoardIO.put s e cdsAddr m v = none := by rfl

private def toneAfterStrobe (slot : Reg) (delay : Nat) :=
  run {rwg with cursor := rwg.cursor.set! fteAddr.toNat slot}
    ([strobe] ++ List.replicate delay (.nop .next) ++ [.clo ap0Addr 7 .next])

theorem portCooldown :
    [0,1].all (fun slot => (toneAfterStrobe slot 12).isNone && (toneAfterStrobe slot 13).isSome) ∧
    (toneAfterStrobe 32 0).map (fun s => (s.wallClock,s.ext.board.tones[7][32])) =
      some (2,7) := by decide +kernel

private def rising (edge : Nat) : NodeState MasterExt :=
  {master with ext.board := {
    ttl := 1, dio := #[255,0,1,0].toVector, extTtlIn := fun t => if t ≥ edge then 1 else 0}}
private def waitEdge (edge arrival : Nat) := do
  let s ← run (rising edge) [.amk rsmAddr (.xp 2 3) (.xp 2 3) .next, .nop .hold]
  triggerGpioWakeup s arrival 0 2

theorem gpioResumeAtArm :
    (waitEdge 3 3).map (fun s => (s.rsm,s.holdAt,clocks s,s.ext.board.taggerFifo)) =
      some (0x80,none,(5,5),[(3,1)]) ∧
    (waitEdge 3 4).map (fun s => (s.holdAt,s.ext.board.taggerFifo)) =
      some (some 3,[]) := ⟨rfl,rfl⟩

private def gpioFault (s : NodeState MasterExt) := (s.pendingResume,s.resumeMisaligned,csrValue s excAddr true)
theorem gpioResumeFaults :
    (waitEdge 2 2).map gpioFault = some (true,true,some 2) ∧
    (triggerGpioWakeup {rising 0 with rsm := 0x80} 0).map gpioFault =
      some (true,true,some 2) := by decide +kernel

private def auxWake (mask : Word) (edges : BitVec 2) := do
  let s ← stepInstr {master with rsm := mask} (.nop .hold)
  triggerGpioWakeup s 2 edges
theorem auxiliaryWake :
    (auxWake 0x100 1).map (·.holdAt) = some none ∧
    (auxWake 0x200 2).map (·.holdAt) = some none ∧
    (auxWake 0x100 2).map (·.holdAt) = some (some 2) := by decide +kernel

private def records := do
  -- Preload at t=1. Record a rising edge on pin 0 at t=9 and a falling edge on pin 1 at t=10.
  let s : NodeState MasterExt := {master with ext.board := {
    ttl := 3, dio := #[255,2,1,2].toVector, extTtlIn := fun t => if t ≥ 10 then 3 else if t ≥ 9 then 1 else 0}}
  let s ← run s [.nop .next, .clo ttsAddr 40 .next, .nop .pause]
  let s ← triggerGpioWakeup s 9
  triggerGpioWakeup (← stepInstr s (.nop .next)) 10

theorem taggerEmpty :
    csrValue master ttsAddr true = some 0x80000000 ∧ stepInstr master (.csr 2 tevAddr) = none :=
  by decide +kernel
theorem taggerFifoOrder :
    records.map (·.ext.board.taggerFifo) = some [(48,1),(49,2)] ∧
    (records.bind (run · [.csr 2 ttsAddr, .csr 3 tevAddr, .csr 4 ttsAddr, .csr 5 tevAddr])).map
      (fun s => (s.tcsMem[2],s.tcsMem[3],s.tcsMem[4],s.tcsMem[5],csrValue s ttsAddr true)) =
        some (48,1,49,2,some 0x80000000) ∧
    (records.bind (stepInstr · (.amk tevAddr (.reg 1) (.imm 0) .next))).map
      (·.ext.board.taggerFifo) = some [] := by decide +kernel

-- A full buffer drops the record while the enabled GPIO still wakes the core.
theorem fullTaggerStillWakes (fifo : List (BitVec 31 × Word)) (full : fifo.length = 8192) :
    let s := {rising 3 with rsm := 0x80, holdAt := some 3, ext.board.taggerFifo := fifo}
    (triggerGpioWakeup s 3).map (fun u => (u.holdAt,u.wallClock,u.ext.board.taggerFifo)) =
      some (none,3,fifo) := by
  intro s
  let arrived := {s with wallClock := 3, fetchAt := 3}
  have ha : externalArrival s 3 = some arrived := rfl
  have ht : settleTimer arrived false = some arrived := rfl
  have hf : decide (arrived.ext.board.taggerFifo.length < 8192) = false := by
    change decide (fifo.length < 8192) = false
    rw [full]; decide
  simp only [triggerGpioWakeup,ha,ht,bind,Option.bind_some,hf,Bool.and_false,Bool.false_eq_true,ite_false]
  rw [ite_eq_left ?_]
  · rfl
  · simp only [show arrived.rsm = 0x80 from rfl, show arrived.ext.board.dio = #[255,0,1,0].toVector from rfl,
      show arrived.ext.board.ttl = 1 from rfl,
      show arrived.ext.board.extTtlIn = (fun t => if t ≥ 3 then 1 else 0) from rfl]
    decide +kernel

theorem rwgMixedInputAndMarks :
    let s : NodeState RwgExt := {rwg with ext.board := {
      markOwned := 1, marks := 1, ttl := 6, dio := #[2,2,0,0].toVector, extTtlIn := fun _ => 2}}
    csrValue s ttlAddr true = some 5 ∧ csrValue s ttlAddr false = some 6 := by decide +kernel

private def rsp : NodeState RspExt := {ext := {board := {extIoIn := fun _ => 2}}}
theorem rspDioTimer :
    (run {rsp with rsm := 4} [.clo extDioAddr 0x30 .pause, .csr 2 extDioAddr,
      .clo timAddr 10 .next, .nop .hold]).map
      (fun s => (s.tcsMem[2],s.ext.board.extDio,clocks s,s.ext.board.trace.map ObsEvent.cycle)) =
        some (0x1030,0x30,(18,18),[0]) := by decide +kernel

private def dacWrite (b : Reg) (t : Nat) (e : RspState) (v : Word) :=
  BoardIO.put {rsp.toCoreState with wallClock := t, cursor := rsp.cursor.set! dacInpAddr.toNat b}
    e dacInpAddr (-1) v
theorem rspDacBanks :
    ((dacWrite 0 0 rsp.ext.board 11).bind (fun e => dacWrite 1 1 e 12)).map
      (fun e => (e.dac.toArray,e.trace.map ObsEvent.bank)) = some (#[11,12],[some 1,some 0]) ∧
    ((dacWrite 0 0 rsp.ext.board 11).bind (fun e => dacWrite 1 0 e 12)).isNone ∧
    (dacWrite 6 0 rsp.ext.board 0).isNone ∧
    (dacWrite 0 0 rsp.ext.board 0xfff00015).map (fun s => s.dac[0]) = some 0x15 :=
  by decide +kernel

-- Write and read RSP DAC_INP (&1E) banks directly through decoded SFS/CLO/CSR instructions.
theorem rspDacRead :
    (run rsp [.clo dacInpAddr 11 .next, .sfs dacInpAddr (.direct 1),
      .clo dacInpAddr 12 .pause, .csr 2 dacInpAddr]).map
      (fun u => (u.ext.board.dac.toArray,u.tcsMem[2],u.ext.board.trace.map ObsEvent.bank)) =
      some (#[11,12],12,[some 1,some 0]) := by decide +kernel

theorem rspFlags :
    (run {rsp with ext.board.overflow := 7} [.clo ledAddr 15 .next, .clo ledSrcAddr 0x12345 .next,
      .csr 2 ovfAddr, .clo ovfAddr 3 .next]).map (fun s =>
        (s.ext.led,s.ext.board.ledSrc,s.tcsMem[2],s.ext.board.overflow,s.ext.board.overflowEnable)) =
      some (12,0x2345,7,0,3) ∧
    stepInstr rsp (.clo 0x20 0 .next) = none := by decide +kernel

theorem rspAllDacBanks :
    (List.range 6).all (fun b =>
      (run rsp [.sfs dacInpAddr (.direct (BitVec.ofNat 8 b)), .clo dacInpAddr 42 .pause,
        .csr 2 dacInpAddr]).map (fun s => (s.tcsMem[2],s.ext.board.dacValue b)) == some (42,some 42))
      = true := by decide +kernel

theorem rspGroupSelectors :
    [0x32,0x37,0x3a,0x3e].all (fun a => (stepInstr rsp (.sfs a (.direct 1))).isNone) ∧
    [(0x31,0x32),(0x36,0x37),(0x39,0x3a),(0x3c,0x3e)].all (fun (owner,a) =>
      (run rsp [.sfs owner (.direct 1), .clo a 1 .pause, .csr 2 a]).map
        (fun s => (s.ext.board.lanes[0].reg a,s.ext.board.lanes[1].reg a,s.tcsMem[2])) ==
        some (0,1,1)) := by decide +kernel

private def pushes := run rsp [.sfs cnvAddr (.direct 1), .clo 0x3b 8 .next,
  .clo 0x3a 0x20000 .next, .clo 0x3b 7 .next, .clo 0x3b 7 .next, .clo 0x3b 7 .pause]
theorem rspWriteOnlyKernel :
    pushes.map (fun s => (s.ext.board.lanes[0].kernel,s.ext.board.lanes[1].kernel)) =
      some (#[],#[7,7,7]) ∧ pushes.bind (stepInstr · (.csr 2 0x3b)) = none := by decide +kernel

theorem rspPreloadEdge :
    (run rsp [.sfs acuAddr (.direct 1), .clo 0x3e 0xab .next,
      .chi 0x3d 0xcde, .clo 0x3d 0x12345 .next, .clo 0x3e 0xef .next]).map
      (fun s => s.ext.board.lanes[1].preload) = some 0xabcde12345 := by decide +kernel

theorem rspGateRetrigger :
    (run {rsp with ext.board.lanes := .replicate 2 {digitalLatch := true}}
      [.clo dgtCfgAddr 1 .next,.clo dgtCfgAddr 1 .next]).map
      (fun s => (s.ext.board.lanes[0].digitalLatch,s.ext.board.trace.map ObsEvent.cycle)) =
      some (false,[1,0]) := by decide +kernel

theorem rspControlReadback :
    (run {rsp with ext.board.ddsErrors := fun _ => 3, ext.board.adcClocks := fun _ => 0xabcde}
      [.clo extDdsAddr 0x848 .next, .clo extDdsAddr 0x848 .next,
       .chi extAdcAddr 0xf40, .clo extAdcAddr 3 .pause, .csr 2 extAdcAddr, .csr 3 extDdsAddr]).map
      (fun s => (s.ext.board.extAdc,s.tcsMem[2],s.tcsMem[3],s.ext.board.trace.map ObsEvent.value)) =
      some (0xf4000003,0xf40abcde,0xc0000040,[0xf4000003,0x848,0x848]) := by decide +kernel

theorem rspParallelPort :
    (run rsp [.clo 0x34 0x80000 .next,.clo 0x35 0x7ffff .next,.clo 0x33 0x80000 .next,
      .clo muaAddr 0 .next,.sfs rfgInpAddr (.direct 1),.chi rfgInpAddr 0x18,
      .clo rfgInpAddr 0 .next]).map (fun s => (s.ext.board.lanes[0].muaHeld,
      s.ext.board.lanes[1].route,s.ext.board.lanes[1].parallelData)) =
      some (0x80000,0x01800000,0) := by decide +kernel

private def flexNode : NodeState Flex.Ext :=
  {ext := {node := {board := Flex.initial Flex.installed (fun _ => none) (fun _ _ _ _ => 0)}}}

theorem flexBounds : Flex.ichLimit = 65280 ∧ Flex.scratchWords = 512 ∧
    Flex.fetch #[] {flexNode with pc := 65280} = none ∧
    stepInstr flexNode (.clo scpAddr 512 .next) = none ∧
    (stepInstr flexNode (.clo scpAddr 511 .next)).isSome = true := by decide +kernel

theorem flexTakenJumpToRing :
    Flex.fetch #[encode (.clo ptrAddr 65280 .pause)] flexNode = none := by decide +kernel

theorem flexSpiBusy :
    run flexNode [.sfs 0x28 (.direct 5),.clo 0x28 0x6018 .next,.clo 0x28 0x6018 .next] =
      none := by decide +kernel

theorem flexDdsCursor : [0x1f,0x20,0x21,0x22,0x23].all
    (fun a => Flex.selector a == 0x1f) = true := by decide

open Lean in
run_cmd do
  let env ← getEnv
  let mut names := #[``RTMQ.Spec.decode_encode]
  for (name, info) in env.constants.toList do
    if `RTMQ.SpecAudit |>.isPrefixOf name then
      if info.isTheorem then names := names.push name
  for name in names do
    for dep in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{name} depends on {dep}"
end RTMQ.SpecAudit
