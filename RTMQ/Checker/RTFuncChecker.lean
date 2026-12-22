import RTMQ.Checker.RegAllocChecker
import RTMQ.Conversion.FuncToMachine.RTFuncCompiler

namespace RTMQ.Lowering
open RTMQ.Spec RTMQ.IR

/-- A path records only source block identities and branch outcomes. The
    checker derives fetch counts and replays each linear body at zero. -/
structure CheckedPath [BoardIO B] (blocks : Array LinkBlock) (sym : SymTab) (s : NodeState (CohExt B)) where
  exit : NodeState (CohExt B)
  fetches : Nat
  sound : SymbolicCfgRun blocks sym s exit fetches

private def checkStep [BoardIO B] (sym : SymTab) (id : Nat) (b : LinkBlock)
    (s : NodeState (CohExt B)) (taken : Bool) :
    Option (Σ' u n, SymbolicBlockStep sym b id s u n) := do
  if he : sym.entryPc[id]? = some s.pc then
    let e := {s with pc := 0}
    let pc := s.pc+b.body.length
    let some tail := resolveTerm sym pc b.term | none
    match hx : checkRegAlloc b.body e with
    | none => none
    | some x =>
      let mid := placedExit s.pc s.lastIchPc b.body x
      let n := termFetchCount b.term taken
      match hu : runTermWords pc mid (tail.take n) with
      | none => none
      | some u =>
        if h : resolveTerm sym pc b.term = some tail ∧ b.term.holding = false ∧
            b.term.edge sym pc mid u taken = true ∧ n ≤ tail.length ∧
            u.wallClock = mid.wallClock + termCycles b.term taken then
          let cert := (checkRegAlloc_block_sound hx).1
          return ⟨u,b.body.length+n,.mk ⟨s.pc,tail,e,x⟩ s.lastIchPc n he h.1 cert
            ⟨h.2.1,taken,h.2.2.1,rfl,h.2.2.2.1,hu,h.2.2.2.2⟩⟩
        else none
  else none

def checkPath [BoardIO B] (blocks : Array LinkBlock) (sym : SymTab)
    (s : NodeState (CohExt B)) (stopAt : Option Nat := none) : List (Nat × Bool) → Option (CheckedPath blocks sym s)
  | [] => some ⟨s,0,.done s⟩
  | (id,taken)::rest => do
    guard (stopAt != some s.pc)
    match hb : blocks[id]? with
    | none => none
    | some b =>
      let ⟨u,n,step⟩ ← checkStep sym id b s taken
      let tail ← checkPath blocks sym u stopAt rest
      return ⟨tail.exit,n+tail.fetches,.next hb step tail.sound⟩

theorem linkedPath_sound [BoardIO B] [PcBlindBoard B] (lib : RTLibrary k entryStk)
    (linked : linkProgram (client ++ lib.blocks) = some (sym,im))
    (path : CheckedPath (client ++ lib.blocks) sym (s : NodeState (CohExt B))) :
    runImage im path.fetches s = some path.exit ∧ entryStk + lib.stack.peakSpan ≤ tcsCapacity :=
  ⟨link_cfg_sound linked path.sound,lib.stack.capacity⟩

/-- Price both retained calling conventions against the emitted instructions
and the linked transfer terms. The prologue slot here is the actual NOP. -/
theorem window_prices (f : BitVec 8) (target ret : Nat) :
    CallABI.entry false = termCycles (.call target ret) true +
      codeCycles (prologWords f (.nop .next)) ∧
    CallABI.leave false = codeCycles [copyLink,adjust (-f)] +
      termCycles (.retReg CallABI.savedReturn) true ∧
    epilogWords f = [copyLink,adjust (-f), .amk ptrAddr numericAssign (.reg CallABI.savedReturn) .pause] :=
  ⟨rfl,rfl,rfl⟩

theorem leaf_prices (target ret : Nat) :
    CallABI.entry true = termCycles (.call target ret) true ∧
    CallABI.leave true = termCycles .retLnk true := ⟨rfl,rfl⟩

def IsoBody.prefixWords (b : IsoBody k) : List Instr :=
  match b.frame with
  | none => b.words
  | some f => prologWords f (.nop .next) ++ b.words ++ [copyLink,adjust (-f)]

def IsoBody.retWord (b : IsoBody k) : Instr :=
  if b.frame.isSome then returnReg else .amk ptrAddr numericAssign (.csr lnkAddr) .pause

private theorem runAppend [Peripherals E] (s : NodeState E) (xs ys : List Instr) :
    runBody s (xs ++ ys) = (runBody s xs).bind (runBody · ys) := by
  simp [runBody,List.foldlM_append]

/-- Contract at the callee body boundary. A peripheral specification can
    inspect the complete board, including captured tones and cycle-stamped
    events. A windowed return exposes a0..a2 after the link shuttle. -/
def returnValues (n : Fin limit) (s : NodeState E) : List Word :=
  (List.range n.val).map (fun i => s.tcsMem.getD (argAddress i) 0)

structure IsoExecution [BoardIO B] (b : IsoBody k) (s : NodeState (CohExt B))
    (fn : BitVec 20) (callerF : Nat) (effects : CohExt B → List Word → Prop) where
  exit : NodeState (CohExt B)
  exec : (stepInstr s (.clo ptrAddr fn .pause)).bind
    (runBody · (b.prefixWords ++ [b.retWord])) = some exit
  pc : exit.pc = s.pc+1
  stack : exit.stk = s.stk
  clock : exit.wallClock = s.wallClock + (b.overhead + b.cycles)
  frame : CallerFrame s.stk.toNat callerF s exit
  kernel : kernelValues exit = kernelValues s
  result : effects exit.ext (returnValues b.returns exit)

private instance [BoardIO B] (s : NodeState (CohExt B)) : Decidable (Quiet s) :=
  decidable_of_iff (s.holdAt = none ∧ s.resumeMisaligned = false ∧ s.wallClock = s.fetchAt ∧
    s.pc < ichCapacity ∧ s.ext.deadline = none) ⟨fun ⟨a,b,c,d,e⟩ => ⟨⟨a,b,c,d⟩,e⟩,
    fun h => ⟨h.free,h.aligned,h.clock,h.bound,h.idle⟩⟩

private instance [BoardIO B] (s : NodeState (CohExt B)) : Decidable (linkReadable s) :=
  inferInstanceAs (Decidable (_ ≤ _))

private theorem postCall [BoardIO B] (s : NodeState (CohExt B)) (fn : BitVec 20)
    (q : Quiet s) (target : fn.toNat < ichCapacity) : Quiet (jumpState s fn.toNat) :=
  ⟨⟨rfl,q.aligned,rfl,target⟩,q.idle⟩

private theorem leafTiming [BoardIO B] (s u : NodeState (CohExt B)) (fn : BitVec 20)
    (b : IsoBody k) (leaf : b.frame = none) (q : Quiet s) (high : highForPtr s = 0)
    (target : fn.toNat < ichCapacity) (ret : s.pc+1 < ichCapacity)
    (body : runBody (jumpState s fn.toNat) b.words = some u) (uq : Quiet u)
    (link : linkReadable u) (lnk : u.lnk = (jumpState s fn.toNat).lnk)
    (stk : u.stk = s.stk) (time : u.wallClock = (jumpState s fn.toNat).wallClock + b.cycles) :
    ∃ out, (stepInstr s (.clo ptrAddr fn .pause)).bind
      (runBody · (b.prefixWords ++ [b.retWord])) = some out ∧ out.pc = s.pc+1 ∧
      out.stk = s.stk ∧ out.wallClock = s.wallClock+(b.overhead+b.cycles) := by
  obtain ⟨out,exec,h⟩ := leaf_call_ret_sound s fn (runBody · b.words) b.cycles q high target ret
    u body uq link lnk stk time
  refine ⟨out,?_,by simpa [IsoBody.overhead,leaf] using h⟩
  rw [call_step s fn q high target] at exec ⊢
  simpa [IsoBody.prefixWords,IsoBody.retWord,leaf,runAppend,body,runBody] using exec

private theorem windowTiming [BoardIO B] (s u : NodeState (CohExt B)) (fn : BitVec 20)
    (b : IsoBody k) (f : BitVec 8) (window : b.frame = some f) (q : Quiet s)
    (high : highForPtr s = 0) (target : fn.toNat < ichCapacity) (ret : s.pc+1 < ichCapacity)
    (positive : 0 < f.toNat) (small : f.toNat ≤ 127)
    (room : s.stk.toNat+f.toNat+32 < 4096)
    (slot : PrologSlot (jumpState s fn.toNat) f (.nop .next) slotEnd)
    (spec : let saved := stored slotEnd (s.stk.toNat+f.toNat+32) (BitVec.ofNat 32 (s.pc+1))
      runBody saved b.words = some u ∧ u.wallClock = saved.wallClock+b.cycles ∧
      u.stk = saved.stk ∧ u.tcsMem.getD (s.stk.toNat+f.toNat+32) 0 =
        saved.tcsMem.getD (s.stk.toNat+f.toNat+32) 0 ∧ CallerFrame s.stk.toNat f.toNat saved u)
    (uq : Quiet u) (code : u.pc+2 < ichCapacity)
    (ready : u.stkReadReadyAt ≤ u.wallClock)
    (data : u.tcsReady.getD (s.stk.toNat+f.toNat+32) 0 ≤ u.wallClock) :
    ∃ out, (stepInstr s (.clo ptrAddr fn .pause)).bind
      (runBody · (b.prefixWords ++ [b.retWord])) = some out ∧ out.pc = s.pc+1 ∧
      out.stk = s.stk ∧ out.wallClock = s.wallClock+(b.overhead+b.cycles) := by
  obtain ⟨out,exec,hp,hs,ht,_⟩ := windowed_prolog_epilog_sound s fn f _ slotEnd u
    (runBody · b.words) b.cycles q high target ret positive small room slot spec uq code ready data
  refine ⟨out,?_,hp,hs,by simpa [IsoBody.overhead,window] using ht⟩
  simp only [IsoBody.prefixWords,IsoBody.retWord,window,Option.isSome_some,↓reduceIte]
  rw [List.append_assoc (prologWords .. ++ _),List.append_assoc]
  have ep (x : NodeState (CohExt B)) : runBody x (epilogWords f) = (runBody x [copyLink, adjust (-f)]).bind (runBody · [returnReg]) := runAppend x [copyLink,adjust (-f)] [returnReg]
  simpa only [runAppend,Option.bind_assoc, ep] using exec

private def isoRun [BoardIO B] (s : NodeState (CohExt B)) (fn : BitVec 20) (b : IsoBody k) :=
  (stepInstr s (.clo ptrAddr fn .pause)).bind (runBody · (b.prefixWords ++ [b.retWord]))

private def Timed [BoardIO B] (s : NodeState (CohExt B)) (fn : BitVec 20) (b : IsoBody k)
    (out : NodeState (CohExt B)) :=
  isoRun s fn b = some out ∧ out.pc = s.pc+1 ∧ out.stk = s.stk ∧
    out.wallClock = s.wallClock+(b.overhead+b.cycles)

private def certifyTiming [BoardIO B] [PcBlindBoard B] (s : NodeState (CohExt B))
    (fn : BitVec 20) (b : IsoBody k) (callerF : Nat) : Option {out // Timed s fn b out} := do
  if common : Quiet s ∧ highForPtr s = 0 ∧ fn.toNat < ichCapacity ∧ s.pc+1 < ichCapacity then
    let q := common.1
    let start := jumpState s fn.toNat
    match window : b.frame with
    | none =>
      let ⟨u,exec⟩ ← checkPlacedBody start b.words ⟨s.stk.toNat,callerF⟩
      let ⟨time⟩ ← checkBodyClock start u b.words exec
      if h : Quiet u ∧ linkReadable u ∧ u.lnk = start.lnk ∧ u.stk = s.stk then
        let some last := (runBody u [b.retWord]).attach | none
        return ⟨last.val,by
          obtain ⟨out,run,props⟩ := leafTiming s u fn b window q common.2.1 common.2.2.1 common.2.2.2
            exec h.1 h.2.1 h.2.2.1 h.2.2.2 (b.cost ▸ time)
          have same : isoRun s fn b = some last.val := by
            unfold isoRun
            rw [call_step s fn q common.2.1 common.2.2.1,Option.bind_some,IsoBody.prefixWords,
              window,runAppend,exec,Option.bind_some]
            exact last.property
          cases same.symm.trans run
          exact ⟨same,props⟩⟩
      else none
    | some f =>
      let slotEnd := afterNop (adjusted start f)
      let idx := s.stk.toNat+f.toNat+32
      if pre : 0 < f.toNat ∧ callerF ≤ f.toNat ∧ f.toNat ≤ 127 ∧ idx < 4096 ∧
          start.pc+2 < ichCapacity ∧ linkReadable slotEnd then
        let slot := PrologSlot.nop start f (postCall s fn q common.2.2.1) pre.2.2.2.2.1 pre.2.2.2.2.2
        let saved := stored slotEnd idx (BitVec.ofNat 32 (s.pc+1))
        let ⟨u,exec⟩ ← checkPlacedBody saved b.words ⟨s.stk.toNat,f.toNat⟩
        let ⟨time⟩ ← checkBodyClock saved u b.words exec
        if body : u.stk = saved.stk ∧
            u.tcsMem.getD idx 0 = saved.tcsMem.getD idx 0 ∧ frameOK start u f.toNat ∧
            Quiet u ∧ u.pc+2 < ichCapacity ∧ u.stkReadReadyAt ≤ u.wallClock ∧
            u.tcsReady.getD idx 0 ≤ u.wallClock then
          have fr := frameChecked start u f.toNat body.2.2.1
          have prolog := (prolog_sound start slotEnd f _ (postCall s fn q common.2.2.1)
              slot pre.2.2.1 pre.2.2.2.1)
          have savedFrame := prolog.2.2.2.2.2.2.2
          have sameFrame : CallerFrame s.stk.toNat f.toNat saved u := by
            intro j lo hi
            have a := savedFrame j lo hi
            have e := fr j lo hi
            exact ⟨e.1.trans a.1.symm,e.2.trans a.2.symm⟩
          let some last := (runBody u ([copyLink,adjust (-f)] ++ [b.retWord])).attach | none
          return ⟨last.val,by
            obtain ⟨stk,mem,_,uq,code,ready,data⟩ := body
            obtain ⟨out,run,props⟩ := windowTiming s u fn b f window q common.2.1 common.2.2.1 common.2.2.2
              pre.1 pre.2.2.1 pre.2.2.2.1 slot ⟨exec,b.cost ▸ time,stk,mem,sameFrame⟩ uq code ready data
            have savedRun : runBody start (prologWords f (.nop .next)) = some saved := prolog.1
            have same : isoRun s fn b = some last.val := by
              unfold isoRun
              rw [call_step s fn q common.2.1 common.2.2.1,Option.bind_some,IsoBody.prefixWords,window]
              change runBody start ((prologWords f (.nop .next) ++ b.words ++ _) ++ _) = _
              rw [List.append_assoc,runAppend,runAppend,savedRun,Option.bind_some,exec,Option.bind_some]
              exact last.property
            cases same.symm.trans run
            exact ⟨same,props⟩⟩
        else none
      else none
  else none

/-- Certify a subroutine against the caller's expected peripheral observation
    and returned values. Timing and control transfer follow from the ABI
    lemmas applied to the PC-zero body certificate. -/
def checkIsoCall [BoardIO B] [PcBlindBoard B] (s : NodeState (CohExt B)) (fn : BitVec 20)
    (b : IsoBody k) (callerF : Nat) (effects : CohExt B → List Word → Bool) :
    Option (IsoExecution b s fn callerF (fun e args => effects e args = true)) := do
  guard (s.stk.toNat + 32 + callerF ≤ tcsCapacity)
  let ⟨u,hr,pc,stack,clock⟩ ← certifyTiming s fn b callerF
  if checks : frameOK s u callerF ∧ kernelValues u = kernelValues s ∧
      effects u.ext (returnValues b.returns u) = true then
    return ⟨u,hr,pc,stack,clock,frameChecked _ _ _ checks.1,checks.2.1,checks.2.2⟩
  else none

theorem fetchOne [Peripherals E] (s u : NodeState E) (i : Instr)
    (word : im[s.pc]? = some (encode i)) (bound : s.pc < ichCapacity)
    (step : stepInstr s i = some u) : runImage im 1 s = some u := by
  rw [runImage_eq_iter]
  simp [Iter,fetchStep,word,bound,guard,decode_encode,step]

theorem callIso_roundtrip_sound [BoardIO B] [PcBlindBoard B]
    (s : NodeState (CohExt B)) (b : IsoBody k) (cert : IsoExecution b s fn callerF effects)
    (q : Quiet s) (high : highForPtr s = 0) (target : fn.toNat < ichCapacity)
    (callWord : im[s.pc]? = some (encode (.clo ptrAddr fn .pause)))
    (code : EncodedAt im fn.toNat (b.prefixWords ++ [b.retWord]))
    (independent : ∀ i ∈ b.prefixWords, i.pcIndependent = true)
    (room : fn.toNat + b.prefixWords.length < ichCapacity) :
    runImage im (1 + (b.prefixWords.length+1)) s = some cert.exit ∧
      cert.exit.pc = s.pc+1 ∧ cert.exit.stk = s.stk ∧
      cert.exit.wallClock = s.wallClock+(b.overhead+b.cycles) ∧
      CallerFrame s.stk.toNat callerF s cert.exit ∧ kernelValues cert.exit = kernelValues s ∧
      effects cert.exit.ext (returnValues b.returns cert.exit) := by
  refine ⟨?_,cert.pc,cert.stack,cert.clock,cert.frame,cert.kernel,cert.result⟩
  let start := jumpState s fn.toNat
  have call := call_step s fn q high target
  have hr := cert.exec
  rw [call,Option.bind_some,runAppend] at hr
  obtain ⟨u,exec,finish⟩ := Option.bind_eq_some_iff.mp hr
  have pref : EncodedAt im start.pc b.prefixWords := by
    intro j hj
    have h := code j (by simp; omega)
    rw [List.getElem_append_left hj] at h
    exact h
  have run := runBody_fetch _ im start u pref independent (by change fn.toNat+_ ≤ _; omega) exec
  have pc := (runBody_shift_pc _ start u 0 independent (by change 0+fn.toNat+_ ≤ _; omega) exec).2
  have last : im[u.pc]? = some (encode b.retWord) := by
    rw [pc]
    simpa [start,jumpState,List.getElem_append_right] using code b.prefixWords.length (by simp)
  have one : stepInstr u b.retWord = some cert.exit := by simpa [runBody] using finish
  rw [runImage_add,fetchOne s start _ callWord q.bound call,Option.bind_some,runImage_add,run,
    Option.bind_some,fetchOne u cert.exit _ last (by rw [pc]; exact room) one]

/-- Concrete interpretation of the scheduling summary in the frozen board state. -/
def CallBoundaryOK (c : CallBoundary) (issue : Nat) :
    (k : BoardKind) → k.State → k.State → Bool
  | .rwg _, entry, out =>
    let ok (w : Scheduling.ResourceWindow) (before after : Nat) :=
      w.firstNeed.all (fun n => before ≤ issue+n) && after == w.exitReady issue before
    out.pdm == c.finalPdm.getD entry.pdm && (List.finRange 4).all fun p =>
      ok c.strobe[p] entry.strobeReady[p] out.strobeReady[p] &&
      ok c.tone[p] entry.portReady[p] out.portReady[p]
  | .rsp, entry, out => rspRunWrites entry out == some c.servoWrites && rspSafeRun entry out
  | _, _, _ => true

structure LinkedCall {k : BoardKind} (im : Array Word) (entryPc : Nat) (s : NodeState (CohExt k.State))
    (b : IsoBody k) (callerF : Nat) (effects : CohExt k.State → List Word → Bool) where
  exit : NodeState (CohExt k.State)
  encoded : EncodedAt im entryPc (b.prefixWords ++ [b.retWord])
  boundary : CallBoundaryOK b.summary.toCallBoundary s.wallClock k s.ext.board exit.ext.board
  instruction : im[s.pc]? = some (encode (.clo ptrAddr (BitVec.ofNat 20 entryPc) .pause))
  fetch : runImage im (1+(b.prefixWords.length+1)) s = some exit
  pc : exit.pc = s.pc+1
  stack : exit.stk = s.stk
  clock : exit.wallClock = s.wallClock+(b.overhead+b.cycles)
  frame : CallerFrame s.stk.toNat callerF s exit
  kernel : kernelValues exit = kernelValues s
  result : effects exit.ext (returnValues b.returns exit)

theorem LinkedCall.rwg_boundary_sound {s : NodeState (RwgExt caps)} {b : IsoBody (.rwg caps)}
    (call : LinkedCall (k := .rwg caps) im addr s b width effects) (p : Fin 4) :
    runImage im (1+(b.prefixWords.length+1)) s = some call.exit ∧
    (∀ n ∈ b.summary.strobe[p].firstNeed, s.ext.board.strobeReady[p] ≤ s.wallClock+n) ∧
    (∀ n ∈ b.summary.tone[p].firstNeed, s.ext.board.portReady[p] ≤ s.wallClock+n) ∧
    call.exit.ext.board.strobeReady[p] = b.summary.strobe[p].exitReady s.wallClock s.ext.board.strobeReady[p] ∧
    call.exit.ext.board.portReady[p] = b.summary.tone[p].exitReady s.wallClock s.ext.board.portReady[p] ∧
    call.exit.ext.board.pdm = b.summary.finalPdm.getD s.ext.board.pdm := by
  obtain ⟨pdm,ports⟩ := Bool.and_eq_true_iff.mp call.boundary
  obtain ⟨strobe,tone⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ports p (List.mem_finRange p))
  obtain ⟨a,b'⟩ := Bool.and_eq_true_iff.mp strobe
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp tone
  refine ⟨call.fetch,?_,?_,eq_of_beq b',eq_of_beq d,eq_of_beq pdm⟩
  · intro n hn
    change b.summary.strobe[p].firstNeed = some n at hn
    change b.summary.strobe[p].firstNeed.all (fun t => decide (s.ext.board.strobeReady[p] ≤ s.wallClock+t)) = true at a
    rw [hn] at a
    exact of_decide_eq_true a
  · intro n hn
    change b.summary.tone[p].firstNeed = some n at hn
    change b.summary.tone[p].firstNeed.all (fun t => decide (s.ext.board.portReady[p] ≤ s.wallClock+t)) = true at c
    rw [hn] at c
    exact of_decide_eq_true c

private def codeAt (im : Array Word) (pc : Nat) (xs : List Instr) :=
  (List.range xs.length).all fun j => im[pc+j]? == xs[j]?.map encode

private theorem codeAt_sound (h : codeAt im pc xs) : EncodedAt im pc xs := by
  intro j hj
  have e := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simpa [List.getElem?_eq_getElem hj] using e

/-- Island entry point after layout. Both the caller instruction and the
    contiguous callee slice are checked against the linked instruction image. -/
def checkLinkedCall (im : Array Word) (entryPc : Nat)
    (b : IsoBody k) (s : NodeState (CohExt k.State)) (callerF : Nat) (effects : CohExt k.State → List Word → Bool) :
    Option (LinkedCall im entryPc s b callerF effects) := do
  let fn := BitVec.ofNat 20 entryPc
  if h : fn.toNat = entryPc ∧ Quiet s ∧ highForPtr s = 0 ∧ fn.toNat < ichCapacity ∧
      im[s.pc]? = some (encode (.clo ptrAddr fn .pause)) ∧
      codeAt im fn.toNat (b.prefixWords ++ [b.retWord]) ∧ b.prefixWords.all Instr.pcIndependent ∧
      fn.toNat+b.prefixWords.length < ichCapacity then
    let cert ← checkIsoCall s fn b callerF effects
    if hb : CallBoundaryOK b.summary.toCallBoundary s.wallClock k s.ext.board cert.exit.ext.board then
      return ⟨cert.exit,by rw [← h.1]; exact codeAt_sound h.2.2.2.2.2.1,hb,h.2.2.2.2.1,by
        obtain ⟨_,q,high,bound,call,body,ind,room⟩ := h
        exact (callIso_roundtrip_sound s b cert q high bound call (codeAt_sound body)
          (List.all_eq_true.mp ind) room).1,cert.pc,cert.stack,cert.clock,cert.frame,cert.kernel,cert.result⟩
    else none
  else none

/-- The timed PDM writes retained for lockstep come from the linked body, or
    from the arm selected by the fetched conditional PTR instruction. -/
inductive CallTrace {k : BoardKind} (im : Array Word) (addr : Nat) (s : NodeState (CohExt k.State)) :
    List Instr → BodySummary → Nat → Prop
  | straight (b : IsoBody k) : CallTrace im addr s (b.prefixWords ++ [b.retWord]) b.summary
      (1+(b.prefixWords.length+1))
  | counted (c : PeriodicCode k) (placed : c.imageAt addr = some words)
      (audit : c.summary c.count = some summary) : CallTrace im addr s words summary c.fetches
  | branch (d : DiamondCode k) (placed : d.imageAt addr = some (words,yesPc,noPc))
      (head : runImage im d.headFetches s = some mid) (edge : mid.pc = yesPc ∨ mid.pc = noPc) :
      CallTrace im addr s words (if mid.pc == yesPc then d.yes else d.no).summary
        (if mid.pc == yesPc then d.yes else d.no).fetches

/-- After linking, retain the selected arm's exact port deadlines and PDM edges.
    The scheduler consumes the conservative join before argument values are known. -/
structure CheckedCall {k : BoardKind} (im : Array Word) (addr : Nat) (s : NodeState (CohExt k.State))
    (width cost : Nat) (effects : CohExt k.State → List Word → Bool) where
  exit : NodeState (CohExt k.State)
  words : List Instr
  summary : BodySummary
  fetches : Nat
  traced : CallTrace im addr s words summary fetches
  encoded : EncodedAt im addr words
  boundary : CallBoundaryOK summary.toCallBoundary s.wallClock k s.ext.board exit.ext.board
  instruction : im[s.pc]? = some (encode (.clo ptrAddr (BitVec.ofNat 20 addr) .pause))
  fetch : runImage im fetches s = some exit
  pc : exit.pc = s.pc+1
  stack : exit.stk = s.stk
  clock : exit.wallClock = s.wallClock+cost
  frame : CallerFrame s.stk.toNat width s exit
  kernel : kernelValues exit = kernelValues s
  returns : Fin 5
  result : effects exit.ext (returnValues returns exit)

private def checkFunctionPath (im : Array Word) (addr : Nat) (f : FuncCode k)
    (s : NodeState (CohExt k.State)) (width : Nat) (effects : CohExt k.State → List Word → Bool) :
    Option (CheckedCall im addr s width (f.roundtripCycles?.getD 0) effects) := do
  let cost ← f.roundtripCycles?
  if let some b := f.isoBody? then
    let c ← checkLinkedCall im addr b s width effects
    if h : b.overhead+b.cycles = f.roundtripCycles?.getD 0 then
      return ⟨c.exit,_,b.summary,_,.straight b,c.encoded,c.boundary,c.instruction,c.fetch,c.pc,c.stack,
        h ▸ c.clock,c.frame,c.kernel,b.returns,c.result⟩
    else none
  else if let some c := f.periodic? then
    let ⟨words,placed⟩ ← (c.imageAt addr).attach
    let ⟨summary,audit⟩ ← (c.summary c.count).attach
    if image : codeAt im addr words ∧ im[s.pc]? = some (encode (.clo ptrAddr (BitVec.ofNat 20 addr) .pause)) then
      match hr : runImage im c.fetches s with
      | none => none
      | some u =>
        if post : u.pc = s.pc+1 ∧ u.stk = s.stk ∧ u.wallClock = s.wallClock+f.roundtripCycles?.getD 0 ∧
            frameOK s u width ∧ kernelValues u = kernelValues s ∧
            CallBoundaryOK summary.toCallBoundary s.wallClock k s.ext.board u.ext.board ∧
            effects u.ext (returnValues f.signature.outputs u) = true then
          return ⟨u,words,summary,_,.counted c placed audit,codeAt_sound image.1,post.2.2.2.2.2.1,image.2,hr,
            post.1,post.2.1,post.2.2.1,frameChecked _ _ _ post.2.2.2.1,post.2.2.2.2.1,_,post.2.2.2.2.2.2⟩
        else none
    else none
  else
    let d ← f.diamond?
    let ⟨(words,target,fall),hplace⟩ ← (d.imageAt addr).attach
    if image : codeAt im addr words ∧
        im[s.pc]? = some (encode (.clo ptrAddr (BitVec.ofNat 20 addr) .pause)) then
      let ⟨mid,hmid⟩ ← (runImage im d.headFetches s).attach
      if edge : mid.pc = target ∨ mid.pc = fall then
        let arm := if mid.pc == target then d.yes else d.no
        guard (arm.cycles == cost)
        match hr : runImage im arm.fetches s with
        | none => none
        | some u =>
          if post : u.pc = s.pc+1 ∧ u.stk = s.stk ∧ u.wallClock = s.wallClock+f.roundtripCycles?.getD 0 ∧
              frameOK s u width ∧ kernelValues u = kernelValues s ∧
              CallBoundaryOK arm.summary.toCallBoundary s.wallClock k s.ext.board u.ext.board ∧
              effects u.ext (returnValues f.signature.outputs u) = true then
            return ⟨u,words,arm.summary,_,.branch d hplace hmid edge,codeAt_sound image.1,post.2.2.2.2.2.1,image.2,hr,
              post.1,post.2.1,post.2.2.1,frameChecked _ _ _ post.2.2.2.1,post.2.2.2.2.1,_,post.2.2.2.2.2.2⟩
          else none
      else none
    else none

/-- The common entry requirement holds on either branch. On exit a path may
    release a port earlier than the statically booked worst-case deadline. -/
def BoundaryWithin (c : CallBoundary) (issue : Nat) : (k : BoardKind) → k.State → k.State → Bool
  | .rwg _, entry, out =>
    let ok (w : Scheduling.ResourceWindow) (before after : Nat) :=
      w.firstNeed.all (fun n => before ≤ issue+n) && after ≤ w.exitReady issue before
    out.pdm == c.finalPdm.getD entry.pdm && (List.finRange 4).all fun p =>
      ok c.strobe[p] entry.strobeReady[p] out.strobeReady[p] &&
      ok c.tone[p] entry.portReady[p] out.portReady[p]
  | .rsp, entry, out => rspRunWrites entry out == some c.servoWrites && rspSafeRun entry out
  | _, _, _ => true

structure CertifiedFunctionCall {k : BoardKind} (im : Array Word) (addr : Nat) (code : FuncCode k)
    (s : NodeState (CohExt k.State)) (width : Nat) (effects : CohExt k.State → List Word → Bool)
    extends CheckedCall im addr s width (code.roundtripCycles?.getD 0) effects where
  entered : runImage im 1 s = some (jumpState s addr)
  contract : IsoContract
  scheduled : code.signature.iso = some contract
  bounds : BoundaryWithin contract.boundary s.wallClock k s.ext.board exit.ext.board

def checkFunctionCall (im : Array Word) (addr : Nat) (f : FuncCode k)
    (s : NodeState (CohExt k.State)) (width : Nat) (effects : CohExt k.State → List Word → Bool) :
    Option (CertifiedFunctionCall im addr f s width effects) := do
  match hc : f.signature.iso with
  | none => none
  | some contract =>
    let c ← checkFunctionPath im addr f s width effects
    let fn := BitVec.ofNat 20 addr
    if pre : fn.toNat = addr ∧ Quiet s ∧ highForPtr s = 0 ∧ fn.toNat < ichCapacity ∧
        s.pc+1 < ichCapacity ∧ s.stk.toNat+32+width ≤ tcsCapacity then
      if h : BoundaryWithin contract.boundary s.wallClock k s.ext.board c.exit.ext.board then
        have step := call_step s fn pre.2.1 pre.2.2.1 pre.2.2.2.1
        have entered := fetchOne s _ _ c.instruction pre.2.1.bound step
        return ⟨c,pre.1 ▸ entered,contract,hc,h⟩
      else none
    else none

theorem CertifiedFunctionCall.rwg_boundary_sound {s : NodeState (RwgExt caps)}
    (c : CertifiedFunctionCall (k := .rwg caps) im addr f s width effects) (p : Fin 4) :
    runImage im c.fetches s = some c.exit ∧ c.exit.wallClock = s.wallClock + f.roundtripCycles?.getD 0 ∧
    (∀ n ∈ c.contract.boundary.strobe[p].firstNeed, s.ext.board.strobeReady[p] ≤ s.wallClock+n) ∧
    (∀ n ∈ c.contract.boundary.tone[p].firstNeed, s.ext.board.portReady[p] ≤ s.wallClock+n) ∧
    c.exit.ext.board.strobeReady[p] ≤ c.contract.boundary.strobe[p].exitReady s.wallClock s.ext.board.strobeReady[p] ∧
    c.exit.ext.board.portReady[p] ≤ c.contract.boundary.tone[p].exitReady s.wallClock s.ext.board.portReady[p] ∧
    c.exit.ext.board.pdm = c.contract.boundary.finalPdm.getD s.ext.board.pdm := by
  obtain ⟨pdm,ports⟩ := Bool.and_eq_true_iff.mp c.bounds
  obtain ⟨strobes,tones⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ports p (List.mem_finRange p))
  obtain ⟨sNeed,sExit⟩ := Bool.and_eq_true_iff.mp strobes
  obtain ⟨tNeed,tExit⟩ := Bool.and_eq_true_iff.mp tones
  refine ⟨c.fetch,c.clock,?_,?_,of_decide_eq_true sExit,of_decide_eq_true tExit,eq_of_beq pdm⟩
  · intro n hn
    change c.contract.boundary.strobe[p].firstNeed = some n at hn
    change c.contract.boundary.strobe[p].firstNeed.all (fun t => decide (s.ext.board.strobeReady[p] ≤ s.wallClock+t)) = true at sNeed
    rw [hn] at sNeed
    exact of_decide_eq_true sNeed
  · intro n hn
    change c.contract.boundary.tone[p].firstNeed = some n at hn
    change c.contract.boundary.tone[p].firstNeed.all (fun t => decide (s.ext.board.portReady[p] ≤ s.wallClock+t)) = true at tNeed
    rw [hn] at tNeed
    exact of_decide_eq_true tNeed

def EmittedImage (fs : Array (RTFunc k)) (client : Array LinkBlock) (entryStk callerF : Nat)
    (im : Array Word) : Prop :=
  ∃ lib sym, compileRTFunc fs client.size entryStk callerF = some lib ∧
    linkProgram (client ++ lib.blocks) = some (sym,im)

/-- Reference refinement for a path, including calls and loops. Both sides
    start with the same argument bank and board observation. The path supplies
    branch choices for translation validation and has no assumed semantics. -/
structure ReferenceRun (fs : Array (RTFunc k)) (io : PeripheralSemantics k P)
    (observe : CohExt k.State → P) (id fuel callerF : Nat) (s : NodeState (CohExt k.State)) (im : Array Word) where
  client : Array LinkBlock
  emitted : EmittedImage fs client s.stk.toNat callerF im
  exit : NodeState (CohExt k.State)
  fetches : Nat
  inputCount : Fin 9
  outputCount : Fin 5
  signature : fs[id]?.bind (fun f => f.blocks[0]?.map (fun b => (b.params,f.returns))) =
    some (inputCount,outputCount)
  fetch : runImage im fetches s = some exit
  pc : exit.pc = s.pc+1
  stack : exit.stk = s.stk
  frame : CallerFrame s.stk.toNat callerF s exit
  kernel : kernelValues exit = kernelValues s
  refinement : runReference fs io id fuel (returnValues inputCount s) (observe s.ext) =
    some (observe exit.ext,returnValues outputCount exit)

private def validateReference [DecidableEq P]
    (fs : Array (RTFunc k)) (io : PeripheralSemantics k P) (observe : CohExt k.State → P)
    (id fuel callerF : Nat) (s v : NodeState (CohExt k.State)) (im : Array Word) (n : Nat)
    (client : Array LinkBlock) (emitted : EmittedImage fs client s.stk.toNat callerF im)
    (exec : runImage im n s = some v) : Option (ReferenceRun fs io observe id fuel callerF s im) := do
  match sig : fs[id]?.bind (fun f => f.blocks[0]?.map (fun b => (b.params,f.returns))) with
  | none => none
  | some (args,rets) =>
    if post : v.pc = s.pc+1 ∧ v.stk = s.stk ∧ frameOK s v callerF ∧ kernelValues v = kernelValues s then
      if refines : runReference fs io id fuel (returnValues args s) (observe s.ext) =
          some (observe v.ext,returnValues rets v) then
        return ⟨client,emitted,v,n,args,rets,sig,exec,post.1,post.2.1,
          frameChecked s v callerF post.2.2.1,post.2.2.2,refines⟩
      else none
    else none

/-- Check one concrete call. The caller supplies the initial state, client,
    function id, candidate block/branch path, reference fuel, IO semantics,
    observation and caller frame width. Check compilation and linking, a quiet
    entry with the encoded CALL to the linked target, then checkPath up to
    the return PC. Machine fetch count includes CALL and is independent of
    the fuel consumed by the reference interpreter.

    Success also checks signature arities, return PC, stack, caller TCS
    contents and readiness, kernel values, and agreement on the supplied
    observation and return words. No other paths or observations are covered. -/
def checkReferenceRun [DecidableEq P]
    (fs : Array (RTFunc k)) (client : Array LinkBlock) (io : PeripheralSemantics k P)
    (observe : CohExt k.State → P) (id fuel callerF : Nat) (s : NodeState (CohExt k.State))
    (path : List (Nat × Bool)) :
    Option (Σ' im, ReferenceRun fs io observe id fuel callerF s im) := do
  match hc : compileRTFunc fs client.size s.stk.toNat callerF with
  | none => none
  | some lib => do
    let blocks := client ++ lib.blocks
    match hl : linkProgram blocks with
    | none => none
    | some (sym,im) =>
      let layout ← lib.layouts[id]?
      let addr ← sym.entryPc[layout.entry]?
      let fn := BitVec.ofNat 20 addr
      if h : Quiet s ∧ highForPtr s = 0 ∧ fn.toNat = addr ∧ fn.toNat < ichCapacity ∧
          im[s.pc]? = some (encode (.clo ptrAddr fn .pause)) then
        let u := jumpState s fn.toNat
        let result ← checkPath blocks sym u (some (s.pc+1)) path
        have call := call_step s fn h.1 h.2.1 h.2.2.2.1
        have exec : runImage im (1+result.fetches) s = some result.exit := by
          rw [runImage_add,fetchOne s u _ h.2.2.2.2 h.1.bound call,Option.bind_some]
          exact link_cfg_sound hl result.sound
        let cert ← validateReference fs io observe id fuel callerF s result.exit im _ client ⟨lib,sym,hc,hl⟩ exec
        return ⟨im,cert⟩
      else none

/-- Eliminate the evidence carried by a concrete call certificate.
    Compilation alone supplies neither a machine run nor refinement. -/
theorem ReferenceRun.execution_and_refinement {k : BoardKind} {id : Nat} {fs : Array (RTFunc k)}
    {io : PeripheralSemantics k P} {observe : CohExt k.State → P} {s : NodeState (CohExt k.State)}
    (run : ReferenceRun fs io observe id fuel callerF s im) :
    EmittedImage fs run.client s.stk.toNat callerF im ∧
      runImage im run.fetches s = some run.exit ∧ run.exit.pc = s.pc+1 ∧
      run.exit.stk = s.stk ∧ CallerFrame s.stk.toNat callerF s run.exit ∧
      kernelValues run.exit = kernelValues s ∧
      runReference fs io id fuel (returnValues run.inputCount s) (observe s.ext) =
        some (observe run.exit.ext,returnValues run.outputCount run.exit) :=
  ⟨run.emitted,run.fetch,run.pc,run.stack,run.frame,run.kernel,run.refinement⟩

private theorem checkReferenceRun_client [DecidableEq P] {id : Nat}
    {fs : Array (RTFunc k)} {client : Array LinkBlock} {io : PeripheralSemantics k P}
    {observe : CohExt k.State → P} {s : NodeState (CohExt k.State)}
    {path : List (Nat × Bool)} {run : ReferenceRun fs io observe id fuel callerF s im}
    (ok : checkReferenceRun fs client io observe id fuel callerF s path = some ⟨im, run⟩) :
    run.client = client := by
  unfold checkReferenceRun at ok
  split at ok
  · contradiction
  dsimp only at ok
  split at ok
  · contradiction
  simp only [Bind.bind, Option.bind_eq_some_iff] at ok
  obtain ⟨layout, _, addr, _, h⟩ := ok
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨result, _, cert, hc, eq⟩ := h
    cases eq
    unfold validateReference at hc
    split at hc
    · contradiction
    split at hc
    · split at hc
      · cases hc; rfl
      · contradiction
    · contradiction
  · contradiction

/-- A successful check relates the actual client passed to the checker to
    the returned image, execution, signature and chosen reference observation. -/
theorem checkReferenceRun_sound [DecidableEq P] {id : Nat}
    {fs : Array (RTFunc k)} {client : Array LinkBlock} {io : PeripheralSemantics k P}
    {observe : CohExt k.State → P} {s : NodeState (CohExt k.State)}
    {path : List (Nat × Bool)} {run : ReferenceRun fs io observe id fuel callerF s im}
    (ok : checkReferenceRun fs client io observe id fuel callerF s path = some ⟨im, run⟩) :
    EmittedImage fs client s.stk.toNat callerF im ∧
      fs[id]?.bind (fun f => f.blocks[0]?.map (fun b => (b.params,f.returns))) =
        some (run.inputCount,run.outputCount) ∧
      runImage im run.fetches s = some run.exit ∧ run.exit.pc = s.pc+1 ∧
      run.exit.stk = s.stk ∧ CallerFrame s.stk.toNat callerF s run.exit ∧
      kernelValues run.exit = kernelValues s ∧
      runReference fs io id fuel (returnValues run.inputCount s) (observe s.ext) =
        some (observe run.exit.ext,returnValues run.outputCount run.exit) := by
  obtain ⟨emitted, facts⟩ := run.execution_and_refinement
  rw [checkReferenceRun_client ok] at emitted
  exact ⟨emitted, run.signature, facts⟩

end RTMQ.Lowering
