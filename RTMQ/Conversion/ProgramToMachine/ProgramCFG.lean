import RTMQ.Dialect.Program.RTProgram
import RTMQ.Checker.IslandChecker
import RTMQ.Conversion.ScheduleToMachine.Preparation

namespace RTMQ.Lowering.ProgramCFG
open RTMQ.Spec RTMQ.IR IslandScheduler

/-- One linker body per piece. Falling through between pieces costs zero words. -/
structure Body (d : ParamDomain) where
  words : d.Index → List Instr
  size : Nat
  length_eq : ∀ j, (words j).length = size
  allowed : ∀ j, bodyAllowed (words j)
  independent : ∀ j, (words j).all Instr.pcIndependent

/-- Keep construction here even when the caller already proved legality. -/
def fixedOfAllowed (xs : List Instr) (h : bodyAllowed xs) : Body d :=
  ⟨fun _ => xs, xs.length, fun _ => rfl, fun _ => h, fun _ => body_independent h⟩

def fixed (xs : List Instr) : Option (Body d) :=
  if h : bodyAllowed xs then some (fixedOfAllowed xs h) else none

def linear (n : Nat) : Body d :=
  fixedOfAllowed _ (linearWait_allowed n)

theorem timerAllowed (n : Nat) (lo : 11 ≤ n) (hi : n ≤ 2^32) :
    bodyAllowed (timWait n) := by
  let v := BitVec.ofNat 32 (n-1)
  have parts (w : Word) : w.extractLsb' 20 12 ++ w.extractLsb' 0 20 = w := by bv_decide
  have load : timMinLoad ≤ (v.extractLsb' 20 12 ++ v.extractLsb' 0 20).toNat := by
    rw [parts]
    simp only [v,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n-1 < 2^32)]
    exact (by change 10 ≤ n-1; omega)
  simpa only [timWait,List.append_nil,bodyAllowed.eq_3] using
    timerWords_allowed _ _ load []

def checkSymbolic (d : ParamDomain) : Piece .loopFixed3Word d.span → Option (Body d)
  | .words xs => fixed xs
  | .linear n => some (linear n)
  | .compact _ _ h => nomatch h
  | .timer x y h =>
    some ⟨fun j => timWait (y.eval j-x.eval j),3,fun _ => rfl,fun j =>
      let bounds := IslandChecker.symbolicTimerBounds h j
      timerAllowed _ bounds.1 bounds.2,fun _ => rfl⟩

structure Block (d : ParamDomain) where
  body : Body d
  term : RelocTerm

def Block.atIndex (b : Block d) (j : d.Index) : LinkBlock := ⟨b.body.words j,b.term⟩

def blocksAt (blocks : List (Block d)) (j : d.Index) := (blocks.map (·.atIndex j)).toArray

theorem layout_eq (bs : List (Block d)) (i j : d.Index) :
    buildSymTab (blocksAt bs i) = buildSymTab (blocksAt bs j) := by
  apply buildSymTab_congr
  simp only [blocksAt,List.toList_toArray,List.map_map]
  apply List.map_congr_left
  intro b _
  simp [Block.atIndex,LinkBlock.wordCount,b.body.length_eq]

/-- Resolve once at the invariant instruction addresses. -/
def assemble (sym : SymTab) (pc : Nat) : List (Block d) → Option (d.Index → List Word)
  | [] => some (fun _ => [])
  | b::bs => do
    let tail ← resolveTerm sym (pc+b.body.size) b.term
    let rest ← assemble sym (pc+b.body.size+b.term.wordCount) bs
    return fun j => ((b.body.words j ++ tail).map encode) ++ rest j

private theorem assemble_emit (bs : List (Block d)) (j : d.Index)
    (h : assemble sym pc bs = some f) :
    linkerEmit sym pc (bs.map (·.atIndex j)) = some (f j) := by
  induction bs generalizing pc f with
  | nil => cases h; rfl
  | cons b bs ih =>
    unfold assemble at h
    obtain ⟨tail,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have emitted := ih hr
    simp only [Nat.add_assoc,Block.atIndex] at emitted
    simp [linkerEmit,Block.atIndex,b.body.allowed,b.body.length_eq,ht,
      LinkBlock.wordCount,guard,emitted]

structure ImageFamily (d : ParamDomain) where
  blocks : List (Block d)
  sym : SymTab
  image : d.Index → Array Word
  linked : ∀ j, linkProgram (blocksAt blocks j) = some (sym,image j)

def link (bs : List (Block d)) : Option (ImageFamily d) := do
  let sym := buildSymTab (blocksAt bs 0)
  if cap : 0 < sym.totalWords && sym.totalWords ≤ ichCapacity then
    match he : assemble sym 0 bs with
    | none => none
    | some f =>
      return ⟨bs,sym,fun j => (f j).toArray,by
        intro j
        unfold linkProgram
        rw [layout_eq bs j 0]
        change (do
          guard (0 < sym.totalWords && sym.totalWords ≤ ichCapacity)
          return (sym,(← linkerEmit sym 0 (blocksAt bs j).toList).toArray)) = _
        simp [cap,guard,blocksAt,assemble_emit bs j he]⟩
  else none

end RTMQ.Lowering.ProgramCFG

namespace RTMQ.Lowering.ProgramCFG
open RTMQ.Spec RTMQ.IR

open Lean in
run_cmd
  modifyEnv fun e => addAlias e `RTMQ.Lowering.ProgramCFG.matchesMonitor
    (mkPrivateNameCore `RTMQ.Spec.CohNode `RTMQ.Spec.matchesMonitor)

/-- Engagement of the tag monitor is independent of the decision payload. -/
theorem receiveData_armed (s : NodeState (CohExt B)) (tag : Fin 8192)
    (hi lo : Word) (arrival release arm : Nat)
    (held : s.holdAt = some arm) (aligned : s.resumeMisaligned = false)
    (clear : s.ext.deadline = none) (clock : s.wallClock ≤ arrival) (armed : arm ≤ arrival)
    (enabled : s.rsm.getLsbD 1 = true)
    (monitor : s.ext.scp.getD 1 0 = 0x80000000 ||| BitVec.ofNat 32 tag.val) :
    let mem := (s.ext.scratch.set! (2*tag.val) hi).set! (2*tag.val+1) lo
    receiveData s arrival (BitVec.ofNat 20 tag.val) hi lo release =
      some {s with
        ext.scratch := mem, holdAt := none, pendingResume := false,
        wallClock := arrival+release, fetchAt := arrival+release} := by
  have bound := tag.isLt
  have val : (BitVec.ofNat 20 tag.val).toNat = tag.val :=
    Nat.mod_eq_of_lt (by omega)
  have matched (t : BitVec 20) :
      matchesMonitor (0x80000000 ||| t.zeroExtend 32) (t.zeroExtend 32) = true := by
    unfold matchesMonitor
    simp +ground [BitVec.msb_or,BitVec.extractLsb'_or]
  have tagEq : (BitVec.ofNat 20 tag.val).zeroExtend 32 = BitVec.ofNat 32 tag.val := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (by omega : tag.val < 2^20),Nat.mod_eq_of_lt (by omega : tag.val < 2^32)]
  have matchTag := matched (BitVec.ofNat 20 tag.val)
  rw [tagEq] at matchTag
  simp [receiveData,val,bound,externalArrival,clock,held,guard,settleTimer,clear,Id.run,pure,
    CoreDefs.codedEvent,enabled,resumeAt,aligned,armed,tagEq]
  exact monitor.symm ▸ matchTag

end RTMQ.Lowering.ProgramCFG

namespace RTMQ.Lowering.ProgramCFG
open RTMQ.Spec RTMQ.IR IslandScheduler

/-- Execute a symbolic timer directly from the final image, using the
    shared layout to discharge the capacity and instruction-fetch bounds. -/
theorem linkedTimerWords_sound [BoardIO B] (family : ImageFamily d) (j : d.Index)
    (s : NodeState (CohExt B)) {id : Nat} {b : Block d} {x y : CycleExpr}
    (found : family.blocks[id]? = some b)
    (bounds : timerBounds d.span x y) (eq : timWait (y.eval j-x.eval j) = b.body.words j)
    (entry : family.sym.entryPc[id]? = some s.pc)
    (q : Quiet s) (clear : s.pendingResume = false) :
    ∃ u, runImage (family.image j) 3 s = some u ∧
      u.pc = s.pc+3 ∧ u.wallClock = s.wallClock+(y.eval j-x.eval j) ∧
      u.holdAt = none ∧ u.fetchAt = u.wallClock ∧ u.ext.deadline = none ∧ waitView u = waitView s := by
  have block : (blocksAt family.blocks j)[id]? = some (b.atIndex j) := by
    simp [blocksAt,found]
  obtain ⟨place⟩ := linkProgram_slice (family.linked j) block
  have address := Option.some.inj (entry.symm.trans place.entry)
  have room := place.bound
  change place.pc + ((b.body.words j).length + _) ≤ ichCapacity at room
  rw [← eq,timWait_length,← address] at room
  obtain ⟨u,exec,pc,clock,free,fetch,idle,view,_⟩ :=
    IslandChecker.symbolicTimer_sound s bounds j q (by omega) clear
  refine ⟨u,?_,pc,clock,free,fetch,idle,view⟩
  have code : EncodedAt (family.image j) s.pc (b.body.words j) := by
    rw [address]
    intro i hi
    have hw := place.encoded i (by change i < ((b.body.words j) ++ _).length; simp; omega)
    simp only [Block.atIndex] at hw
    rw [List.getElem_append_left hi] at hw
    exact hw
  rw [← eq] at code
  apply runBody_fetch _ _ _ _ code _ (by change s.pc+3 ≤ _; omega) exec
  intro i hi
  have h := b.body.independent j
  rw [← eq] at h
  exact List.all_eq_true.mp h i hi

theorem linkedTimer_sound [BoardIO B] (family : ImageFamily d) (j : d.Index)
    (s : NodeState (CohExt B)) {id : Nat} {b : Block d} {x y : CycleExpr}
    (found : family.blocks[id]? = some b)
    (bounds : timerBounds d.span x y) (piece : checkSymbolic d (.timer x y bounds) = some b.body)
    (entry : family.sym.entryPc[id]? = some s.pc)
    (q : Quiet s) (clear : s.pendingResume = false) :
    ∃ u, runImage (family.image j) 3 s = some u ∧
      u.pc = s.pc+3 ∧ u.wallClock = s.wallClock+(y.eval j-x.eval j) ∧
      u.holdAt = none ∧ u.fetchAt = u.wallClock ∧ u.ext.deadline = none ∧ waitView u = waitView s := by
  simp only [checkSymbolic] at piece
  exact linkedTimerWords_sound family j s found bounds
    (congrArg (fun body : Body d => body.words j) (Option.some.inj piece)) entry q clear

end RTMQ.Lowering.ProgramCFG

namespace RTMQ.Lowering.ProgramCFG
open RTMQ.Spec RTMQ.IR

/-- A transport consumes a sender log entry and delivers its two payloads
    to the receiver's tag monitor in FRM order (PL0, PL1). -/
def deliverFrame (tag : Fin 8192) (destination : Word) (route : BarrierRoute)
    (dispatch : Nat × Frame) (s : NodeState (CohExt B)) : Option (NodeState (CohExt B)) :=
  let (t,frm) := dispatch
  if route.link == SyncLink.rtlink && frm[3] == destination && frm[2] == 0x100000 + BitVec.ofNat 32 tag.val then
    receiveData s (t+route.transit) (frm[2].extractLsb' 0 20) frm[1] frm[0] route.release
  else none

/-- Physical input levels and input-enable bits jointly determine a valid
    GPIO event at the receiver, including its configured edge sensitivity. -/
def gpioEvents (b : MasterState) (t : Nat) : Word :=
  let inv := b.dio.getD 1 0
  let pos := b.dio.getD 2 0
  let neg := b.dio.getD 3 0
  let prev := (if t == 0 then 0 else b.extTtlIn (t-1)) ^^^ inv
  let cur := b.extTtlIn t ^^^ inv
  b.dio.getD 0 0 &&& b.ttl &&&
    ((~~~pos &&& ~~~neg &&& cur) ||| (pos &&& ~~~prev &&& cur) ||| (neg &&& prev &&& ~~~cur))

theorem gpioWake_armed (s : NodeState MasterExt) (arrival release arm : Nat)
    (held : s.holdAt = some arm) (aligned : s.resumeMisaligned = false)
    (idle : s.ext.deadline = none) (clock : s.wallClock ≤ arrival) (armed : arm ≤ arrival)
    (enabled : s.rsm.getLsbD 7 = true) (event : gpioEvents s.ext.board arrival ≠ 0) :
    ∃ u, triggerGpioWakeup s arrival 0 release = some u ∧ u.holdAt = none ∧
      u.pendingResume = false ∧ u.resumeMisaligned = false ∧
      u.wallClock = arrival+release ∧ u.fetchAt = u.wallClock ∧ u.pc = s.pc := by
  simp [gpioEvents] at event
  by_cases space : s.ext.board.taggerFifo.length < 8192 <;>
    simp [triggerGpioWakeup,externalArrival,clock,held,settleTimer,idle,Id.run,pure,guard,
      event,space,enabled,resumeAt,aligned,armed]

end RTMQ.Lowering.ProgramCFG

namespace RTMQ.Lowering
open RTMQ.Spec RTMQ.IR

abbrev BoardStates (r : Rig) := (i : BoardId r) → IslandChecker.State r.boards[i].kind

def asMaster {k : BoardKind} (h : k = .master) (s : IslandChecker.State k) : NodeState MasterExt :=
  by subst k; exact s

/-- Newest first. Both writes belong to the pulse and address the selected output pin. -/
def EmittedPulse (pin : Fin 32) (t : Nat) (trace : List ObsEvent) : Prop :=
  ∃ hi lo rest, trace = lo :: hi :: rest ∧ hi.cycle = t ∧ lo.cycle = t+1 ∧
    hi.addr = ttlAddr ∧ lo.addr = ttlAddr ∧ hi.mask.getLsbD pin ∧ lo.mask.getLsbD pin ∧
    hi.value.getLsbD pin ∧ lo.value.getLsbD pin = false

inductive FabricDelivery (fab : BroadcastPlan r) (s : BoardStates r) (i : BoardId r) :
    IslandChecker.State r.boards[i].kind → Prop where
  | sender (h : i = fab.master) : FabricDelivery fab s i (s i)
  | frame (h : i ≠ fab.master) (dispatch : Nat × Frame)
      (sent : dispatch ∈ (s fab.master).ext.sent)
      (recv : ProgramCFG.deliverFrame fab.tag fab.destination (fab.route i h) dispatch (s i) = some u) :
      FabricDelivery fab s i u
  | pulse (h : i ≠ fab.master) (gpio : r.boards[i].kind = .master)
      (ttl : (fab.route i h).link = .ttlTrigger)
      (edge : EmittedPulse fab.pulsePin t (asMaster fab.masterKind (s fab.master)).ext.board.trace)
      (wake : triggerGpioWakeup (asMaster gpio (s i)) (t+(fab.route i h).transit) 0
        (fab.route i h).release = some (asMaster gpio u)) : FabricDelivery fab s i u

/-- Shot-level machine semantics. Local clocks may advance by different amounts. -/
inductive MachinePath (fab : BroadcastPlan r) (im : BoardId r → Array Word) :
    BoardStates r → BoardStates r → Type where
  | localRun (n : BoardId r → Nat) (run : ∀ i, runImage (im i) (n i) (s i) = some (u i)) :
      MachinePath fab im s u
  | external (t : Nat) (aux : BitVec 2) (release : Nat)
      (wake : triggerGpioWakeup (asMaster fab.masterKind (s fab.master)) t aux release =
        some (asMaster fab.masterKind (u fab.master)))
      (others : ∀ i, i ≠ fab.master → u i = s i) : MachinePath fab im s u
  | scpExternal (t : Nat) (tag : BitVec 20) (hi lo : Word) (release : Nat)
      (wake : receiveData (s fab.master) t tag hi lo release = some (u fab.master))
      (others : ∀ i, i ≠ fab.master → u i = s i) : MachinePath fab im s u
  | broadcast (recv : ∀ i, FabricDelivery fab s i (u i)) : MachinePath fab im s u
  | trans (left : MachinePath fab im s u) (right : MachinePath fab im u v) :
      MachinePath fab im s v

/-- Forget the exact segmentation when only reachability is needed. -/
abbrev MachineRTProgramRun (fab : BroadcastPlan r) (im : BoardId r → Array Word)
    (s u : BoardStates r) := Nonempty (MachinePath fab im s u)

namespace ProgramCFG

/-- Use the already assembled shot image. The timer bound and the layout
    proof hold across the domain, including points between its endpoints. -/
def timerExit [BoardIO B] (f : ImageFamily d) (j : d.Index) (im : Array Word) (image : im = f.image j)
    (s : NodeState (CohExt B)) (id : Nat) (b : Block d) (found : f.blocks[id]? = some b)
    (x y : CycleExpr) (ht : IslandScheduler.timerBounds d.span x y) :
    Option (IslandChecker.Execution im s) := do
  if hw : b.body.words j = timWait (y.eval j-x.eval j) then
    if pre : f.sym.entryPc[id]? = some s.pc ∧ Quiet s ∧ (s.rsm = 0 ∨ s.rsm = 4) ∧ s.pendingResume = false then
      let out := runImage im 3 s
      have ok : out.isSome := by
        obtain ⟨_,run,_⟩ := linkedTimerWords_sound f j s found ht hw.symm pre.1 pre.2.1 pre.2.2.2
        simp only [out,image,run,Option.isSome_some]
      return ⟨out.get ok,3,(Option.some_get ok).symm⟩
    else none
  else none

end ProgramCFG
end RTMQ.Lowering

namespace RTMQ.Lowering.ProgramCFG
open RTMQ.Spec RTMQ.IR IslandChecker

def fromFetch [Peripherals E] (im : Array Word) (s : NodeState E) (n : Nat) :
    Option (Execution im s) := do
  match h : runImage im n s with
  | some u => return ⟨u,n,h⟩
  | none => none

/-- Fetch the specified straight-line client block, including its terminator. -/
def blockExec [BoardIO B] (f : ImageFamily d) (j : d.Index) (id : Nat)
    (term : RelocTerm) (s : NodeState (CohExt B)) : Option (Execution (f.image j) s) := do
  let b ← f.blocks[id]?
  guard (b.term == term && f.sym.entryPc[id]? == some s.pc)
  fromFetch _ s (b.body.size + term.wordCount)

private theorem branchFetch [BoardIO B] [PcBlindBoard B] (f : ImageFamily d) (j : d.Index) {id yes no : Nat}
    {b : Block d} (hb : f.blocks[id]? = some b) (s : NodeState (CohExt B))
    (term : b.term = .constBranch condReg yes no) (empty : b.body.size = 0)
    (entry : f.sym.entryPc[id]? = some s.pc) (ready : IssueReady s) (idle : s.ext.deadline = none)
    (taken : Bool) (read : readTcs s.toCoreState condReg = some (if taken then -1 else 0)) :
    ∃ u, runImage (f.image j) (if taken then 1 else 4) s = some u ∧
      u.wallClock = s.wallClock+10 ∧ f.sym.entryPc[if taken then yes else no]? = some u.pc := by
  have atId : (blocksAt f.blocks j)[id]? = some (b.atIndex j) := by simp [blocksAt,hb]
  obtain ⟨p⟩ := linkProgram_slice (f.linked j) atId
  have addr := Option.some.inj (entry.symm.trans p.entry)
  have nil : b.body.words j = [] := List.length_eq_zero_iff.mp ((b.body.length_eq j).trans empty)
  have res := p.resolved
  simp only [Block.atIndex,nil,List.length_nil,Nat.add_zero,term,← addr] at res
  obtain ⟨u,step,clock,target⟩ := constBranch_sound s f.sym condReg yes no _ taken _ res ready idle
    read (by cases taken <;> decide)
  let e := {s with pc := 0}
  let w : BlockWitness (CohExt B) := ⟨s.pc,p.tail,e,e⟩
  have block : (blocksAt f.blocks j)[id]? = some (⟨[],.constBranch condReg yes no⟩ : LinkBlock) := by
    simpa only [Block.atIndex,nil,term] using atId
  refine ⟨u,link_block_sound (f.linked j) block ?_,clock,target⟩
  have h := SymbolicBlockStep.mk (b := ⟨[],.constBranch condReg yes no⟩) w s.lastIchPc _ entry res ⟨rfl,rfl⟩ step
  have back : rebase w.pc (fun _ => s.lastIchPc) w.entry = s := by cases s; rfl
  simpa only [List.length_nil,Nat.zero_add,back] using h

open Straight Preparation in
/-- Both coherent branches test a fixed flag after the displacement load.
    The caller owns GPR 28. The interlock makes the loaded value readable. -/
theorem wideFetch [BoardIO B] (s : NodeState (CohExt B)) (q : Quiet s)
    {sym : SymTab} {im : Array Word} {reg : Reg} {yes no : Nat} {bal taken : Bool}
    (flag : reg = condReg ∨ reg = latchReg)
    (read : readTcs s.toCoreState reg = some (if taken then -1 else 0))
    (res : resolveTerm sym s.pc (.wideBranch reg yes no bal) = some tail)
    (code : EncodedAt im s.pc tail) :
    let t := RelocTerm.wideBranch reg yes no bal
    ∃ u, runImage im (termFetchCount t taken) s = some u ∧
      u.wallClock = s.wallClock + termCycles t taken ∧
      sym.entryPc[if taken then yes else no]? = some u.pc := by
  unfold resolveTerm resolveSized at res
  obtain ⟨_,h,eq⟩ := Option.map_eq_some_iff.mp res
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨off,hoff,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨dest,target,bound,_,jump⟩ := wideOffset_sound hoff
  obtain ⟨fall,room⟩ := adjacent_sound ha
  have seq : tail = [.glo 28 off,.nop .next,wideTest reg] ++
      (if bal then [.nop .next,.nop .next,.nop .next] else []) := by
    rw [← eq]
    cases bal <;> cases h <;> rfl
  rw [seq] at code
  let x := finish s (scratchSet s 28 (off.signExtend 32) (some 28)) (.glo 28 off) false
  let y := afterNop x
  have room3 : s.pc+3 < ichCapacity := by split at room <;> omega
  have qx : Quiet x := ⟨⟨rfl,q.aligned,rfl,by change s.pc+1 < _;omega⟩,q.idle⟩
  have qy : Quiet y := ⟨⟨rfl,q.aligned,rfl,by change s.pc+2 < _;omega⟩,q.idle⟩
  have operand : readTcs y.toCoreState 28 = some (off.signExtend 32) := by
    apply Cell.fixed _ (by decide) (by decide)
    exact ⟨getD_written _ 28 (by decide) _ _,Nat.le_of_eq (getD_written _ 28 (by decide) _ _)⟩
  have test : readTcs y.toCoreState reg = some (if taken then -1 else 0) := by
    have lo : 2 ≤ reg.toNat := by rcases flag with rfl|rfl <;> decide
    have hi : reg.toNat < fixedGprLimit := by rcases flag with rfl|rfl <;> decide
    have ne : 28 ≠ reg.toNat := by rcases flag with rfl|rfl <;> decide
    rw [fixed_read _ lo hi] at read
    simp [guard,Option.bind_eq_some_iff] at read
    apply Cell.fixed _ lo hi
    have later : y.wallClock = s.wallClock+2 := rfl
    refine ⟨?_,?_⟩
    · simpa [y,x,afterNop,finish,scratchSet,Vector.getD,Vector.set!,ne] using read.2
    · rw [later]
      simpa [y,x,afterNop,finish,scratchSet,Vector.getD,Vector.set!,ne] using
        Nat.le_trans read.1 (Nat.le_add_right s.wallClock 2)
  have step := predicate_step y reg (.reg 28) _ operand _ taken dest qy.toIssueReady
    qy.idle test (by cases taken <;> decide) jump bound
  have start : runImage im 3 s = some (afterBranch y dest taken) := by
    have a := fetchOne s x (.glo 28 off) (im := im) (code 0 (by simp)) q.bound
      (glo_step s q 28 off (by decide) (by decide))
    have b := fetchOne x y (.nop .next) (im := im) (code 1 (by simp)) qx.bound
      (nop_next_step x qx.toIssueReady qx.idle)
    have c := fetchOne y _ (wideTest reg) (im := im) (code 2 (by simp)) qy.bound step
    rw [show 3 = 1+(1+1) from rfl,runImage_add,a,Option.bind_some,runImage_add,b,Option.bind_some,c]
  cases taken with
  | true => cases bal <;> exact ⟨_,start,rfl,target⟩
  | false =>
    cases bal with
    | false => exact ⟨_,start,rfl,fall⟩
    | true =>
      let u := afterBranch y dest false
      let v := afterNop u
      let w := afterNop v
      change s.pc+6 < _ at room
      have uq : IssueReady u := ⟨rfl,q.aligned,rfl,room3⟩
      have vq : IssueReady v := ⟨rfl,q.aligned,rfl,by change s.pc+4 < _;omega⟩
      have wq : IssueReady w := ⟨rfl,q.aligned,rfl,by change s.pc+5 < _;omega⟩
      have a := fetchOne u v (.nop .next) (im := im) (code 3 (by simp)) uq.bound
        (nop_next_step u uq q.idle)
      have b := fetchOne v w (.nop .next) (im := im) (code 4 (by simp)) vq.bound
        (nop_next_step v vq q.idle)
      have c := fetchOne w _ (.nop .next) (im := im) (code 5 (by simp)) wq.bound
        (nop_next_step w wq q.idle)
      refine ⟨afterNop w,?_,rfl,fall⟩
      change runImage im (3+(1+(1+1))) s = _
      rw [runImage_add,start,Option.bind_some]
      change runImage im (1+(1+1)) u = _
      rw [runImage_add,a,Option.bind_some,runImage_add,b,Option.bind_some,c]

/-- Use the linked slice at the end of the decision block, including
the predicate computed by a retry footer when present. -/
def wideExec [BoardIO B] (f : ImageFamily d) (j : d.Index) (id yes no : Nat)
    (bal taken : Bool) (s : NodeState (CohExt B)) : Option (Execution (f.image j) s) := do
  let reg := if bal then condReg else latchReg
  let term := RelocTerm.wideBranch reg yes no bal
  match hb : f.blocks[id]? with
  | none => none
  | some b =>
    if h : b.term = term ∧ (f.sym.entryPc[id]?).map (· + b.body.size) = some s.pc ∧
        Quiet s ∧ readTcs s.toCoreState reg = some (if taken then -1 else 0) then
      let out := runImage (f.image j) (termFetchCount term taken) s
      have ok : out.isSome := by
        have atId : (blocksAt f.blocks j)[id]? = some (b.atIndex j) := by simp [blocksAt,hb]
        obtain ⟨p⟩ := linkProgram_slice (f.linked j) atId
        have start : p.pc+(b.body.words j).length = s.pc := by
          simpa [p.entry,b.body.length_eq] using h.2.1
        have res := p.resolved
        simp only [Block.atIndex,h.1,start] at res
        have code : EncodedAt (f.image j) s.pc p.tail := by
          intro k hk
          have hit := p.encoded ((b.body.words j).length+k) (by simp [Block.atIndex,hk])
          simpa only [Block.atIndex,← Nat.add_assoc,start,
            List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] using hit
        obtain ⟨u,run,_⟩ := wideFetch s h.2.2.1 (reg := reg) (by unfold reg;split <;> simp)
          (taken := taken) h.2.2.2 res code
        exact Option.isSome_of_eq_some run
      return ⟨out.get ok,_,(Option.some_get ok).symm⟩
    else none

def branchExec [BoardIO B] [PcBlindBoard B] (f : ImageFamily d) (j : d.Index) (id yes no : Nat)
    (taken : Bool) (s : NodeState (CohExt B)) : Option (Execution (f.image j) s) := do
  match hb : f.blocks[id]? with
  | none => none
  | some b =>
    if h : b.term = .constBranch condReg yes no ∧ b.body.size = 0 ∧
        f.sym.entryPc[id]? = some s.pc ∧ Quiet s ∧
        readTcs s.toCoreState condReg = some (if taken then -1 else 0) then
      have q := h.2.2.2.1
      have ex := branchFetch f j hb s h.1 h.2.1 h.2.2.1 q.toIssueReady q.idle taken h.2.2.2.2
      let out := runImage (f.image j) (if taken then 1 else 4) s
      have ok : out.isSome := by obtain ⟨_,run,_⟩ := ex; simp [out,run]
      return ⟨out.get ok,_,(Option.some_get ok).symm⟩
    else if b.body.size == 0 then wideExec f j id yes no true taken s
    else none

end RTMQ.Lowering.ProgramCFG
