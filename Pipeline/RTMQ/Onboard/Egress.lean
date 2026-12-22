import Pipeline.RTMQ.Onboard.Execution

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Preparation Straight CoreDefs
variable {s : Schema} {k : BoardKind} {p : Plan s} {b : Binding s} {args : List Reg}
variable {B : Type} [BoardIO B] {u : State B}

open ImageReplay CommitLog Host.Coherent
variable [Logged B] [Observer B]
variable {im : Image s} {sym : SymTab} {blocks : Array LinkBlock}

variable {r : Rig} {fab : SyncFabric r} {i : BoardId r} {send : List Instr}
variable {barrier calls lib : Array LinkBlock}

variable {v : State B} {xs : List Word} {back : Word} {words : Array Word}


variable {base j : Nat} {g : FetchGap s} {z : LinkBlock}

omit [Logged B] [Observer B] in
private theorem ret_saved (q : Quiet u)
    (h : Preparation.Cell u.toCoreState 30 back u.wallClock)
    (target : back.toNat < ichCapacity) :
    stepInstr u (.amk ptrAddr (.xp 2 0) (.reg RTMQ.RegisterWindow.savedLink) .pause) =
      some (jumpState u back.toNat) := by
  let raw := {u with
    pc := back.toNat, lnk := BitVec.ofNat 32 (u.pc+1), chiStaged := none, gloStaged := none,
    csrReady := u.csrReady.set! ptrAddr.toNat (u.wallClock+1+csrGap)}
  have read : readTcs u.toCoreState RTMQ.RegisterWindow.savedLink = some back :=
    h.read (by decide) (by simp +ground [tcsIndex,RTMQ.RegisterWindow.savedLink,fixedGprLimit])
  have hi : issue u (.amk ptrAddr (.xp 2 0) (.reg RTMQ.RegisterWindow.savedLink) .pause) =
      some (raw,true) := by
    change back.toNat < 131072 at target
    simp only [issue,show (Instr.amk ptrAddr (.xp 2 0) (.reg RTMQ.RegisterWindow.savedLink) .pause ==
      Instr.nop .pause) = false by decide, Bool.false_eq_true, ↓reduceIte, read]
    simp +ground [xpVal,writeCsr,csrClass,commit,guard,target,raw,csrGap]
  rw [step_of_issue q.toIssueReady hi]
  simpa +ground [finish,raw,jumpState,Instr.flow] using
    settle_idle (finish u raw (.amk ptrAddr (.xp 2 0) (.reg RTMQ.RegisterWindow.savedLink) .pause) true)
      q.idle true

theorem entry_zero (ok : linkProgram blocks = some (sym,words))
    {z} (first : blocks[0]? = some z) : sym.entryPc[0]? = some 0 := by
  unfold linkProgram at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  unfold buildSymTab
  rw [← Array.getElem?_toList] at first
  cases h : blocks.toList with
  | nil => rw [h] at first; contradiction
  | cons => rfl

theorem Linked.epilogue (h : Linked fab i p send im barrier calls lib sym) :
    ∃ next, Window im.words im.finish leave ∧ im.finish+6 < ichCapacity ∧
    im.words[im.finish+6]? =
      some (encode (.amk ptrAddr (.xp 2 0) (.reg RTMQ.RegisterWindow.savedLink) .pause)) ∧
    sym.entryPc[3]? = some next ∧ im.words[next]? = some (encode (.clo ptrAddr 0 .pause)) ∧
    Window im.words 0 shutdown := by
  have post : (assembled p send calls barrier lib)[6+p.timers.size+barrier.size+p.blocks.size]? =
      some ⟨leave,.retReg RTMQ.RegisterWindow.savedLink⟩ := by
    have sz : (prologue p.inputs.size send).size = 5 := rfl
    unfold assembled
    dsimp only
    have count := h.count
    rw [Array.getElem?_append_left,Array.getElem?_append_left,Array.getElem?_push,ite_eq_left] <;>
      simp only [relocate,Array.size_push,Array.size_append,sz,Array.size_map] <;> omega
  obtain ⟨pos⟩ := linkProgram_slice h.image post
  have e := pos.entry
  rw [h.finish] at e
  have last : pos.tail = [.amk ptrAddr (.xp 2 0) (.reg RTMQ.RegisterWindow.savedLink) .pause] :=
    (Option.some.inj pos.resolved).symm
  have atEnd := pos.encoded
  rw [last,← Option.some.inj e] at atEnd
  have cap : im.finish+6 < ichCapacity := by rw [Option.some.inj e]; exact pos.bound
  have first : (assembled p send calls barrier lib)[0]? =
      some ⟨[.clo rsmAddr 0 .next],.barrierHold 1⟩ := prologue_at (by decide)
  have zero := entry_zero h.image first
  obtain ⟨entry,_,room⟩ := placed_hold h.image first zero
  have third : (assembled p send calls barrier lib)[3]? =
      some ⟨[],.jumpAbs 0⟩ := prologue_at (by decide)
  obtain ⟨exit⟩ := linkProgram_slice h.image third
  have jump : exit.tail = [.clo ptrAddr 0 .pause] := by
    have ok := exit.resolved
    unfold resolveTerm at ok
    obtain ⟨_,res,tail⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨_,jmp,eq⟩ := Option.bind_eq_some_iff.mp res
    obtain ⟨_,pc,jmp⟩ := Option.bind_eq_some_iff.mp jmp
    obtain ⟨dest,entry,rest⟩ := Option.bind_eq_some_iff.mp pc
    rw [zero] at entry
    cases entry
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    cases jmp
    cases eq
    exact tail.symm
  have enc := exit.encoded
  rw [jump] at enc
  refine ⟨_,⟨(splitEncoded atEnd).1,by change _+6 ≤ _;omega,pos.independent⟩,cap,
    firstWord (splitEncoded atEnd).2,exit.entry,firstWord enc,entry,by decide,rfl⟩


/-- The first loading HOLD is fetched from the installed image, including
at reset with RSM disabled. Transport starts only after these words. -/
theorem Linked.boot (h : Linked fab i p send im barrier calls lib sym)
    (x : B) (clear : Logged.log x = []) :
    let start : State B := {ext.board := x}
    ∃ v, Silent im.words start v ∧ Stopped v ∧ v.pc = 2 ∧ v.wallClock = 2 ∧
      v.ext.board = x ∧ v.stk = 0 ∧ Frame start v := by
  let s : State B := {ext.board := x}
  have q : Quiet s := ⟨⟨rfl,rfl,rfl,by change 0 < ichCapacity;decide⟩,rfl⟩
  have fresh : Fresh s := by
    change ImageReplay.Earlier (Logged.log x) 0
    simp [clear,ImageReplay.Earlier]
  obtain ⟨_,_,_,_,_,_,code⟩ := h.epilogue
  obtain ⟨v,ops,done,pc,clock,bd,_,_,_,frame⟩ :=
    Straight.stop s q rfl rfl (by change (0#32).extractLsb' 20 12 = 0;decide) (by change 0+1 < ichCapacity;decide)
  have last := Window.quiet (s := s) code ops pc fresh bd (by
    intro i hi pre
    simp [Straight.shutdown] at hi
    rcases hi with rfl|rfl <;> rfl)
  exact ⟨v,⟨⟨_,last.run,last.observed⟩,last.fresh⟩,done,pc,clock,bd,frame.stack,frame⟩

private theorem restored (start : Running u xs back) (fit : u.pc+6 < ichCapacity)
    (w : Window words u.pc leave) :
    let v := stackDone u 0
    Silent words u v ∧ Ready v ∧ Preparation.Cell v.toCoreState 30 back v.wallClock := by
  have run : runBody u leave = some (stackDone u 0) := stack_run start.ready.toQuiet fit 0
  have obs := w.quiet run rfl start.fresh rfl (by
    intro i hi pre
    simp [leave,writeWord,stkReadGap,List.replicate] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  refine ⟨⟨⟨_,obs.run,obs.observed⟩,obs.fresh⟩,
    ⟨(stack_ready start.ready.toQuiet fit 0).1,start.ready.enabled,start.ready.clear,rfl⟩,
    start.saved.1,?_⟩
  change u.tcsReady.getD 30 0 ≤ u.wallClock+6
  exact Nat.le_trans start.saved.2 (Nat.le_add_right ..)

/-- The slot RET returns through the caller's GPR, then jumps to the
original park. Its 28 cycles are outside the timed payload. -/
theorem Linked.park (h : Linked fab i p send im barrier calls lib sym) {retPc}
    (target : sym.entryPc[3]? = some retPc) (cap : retPc < ichCapacity)
    (addr : u.pc = im.finish) (start : Running u xs (BitVec.ofNat 32 retPc)) :
    ∃ v, Silent im.words u v ∧ Stopped v ∧ v.pc = 2 ∧ v.wallClock = u.wallClock+28 ∧
      v.ext.board = u.ext.board ∧ v.ext.sent = u.ext.sent ∧ bankReady v.toCoreState 0 ∧
      v.tcsReady.getD 1 0 ≤ v.wallClock := by
  obtain ⟨pc,w,room,atRet,next,jmp,stopCode⟩ := h.epilogue
  rw [target] at next
  cases next
  rw [← addr] at w room atRet
  let a := stackDone u 0
  obtain ⟨run,q,cell⟩ := restored start room w
  have num : (BitVec.ofNat 32 retPc).toNat = retPc := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    change retPc < 131072 at cap
    omega
  have retStep := ret_saved q.toQuiet cell (by rw [num];exact cap)
  rw [num] at retStep
  have first := Silent.one run.fresh atRet q.toQuiet retStep rfl rfl
  let c := jumpState a retPc
  have qc : Quiet c := jump_quiet q.toQuiet cap
  have second := Silent.one first.fresh jmp qc (call_step c 0 qc rfl (by decide)) rfl rfl
  let d := jumpState c 0
  have qd : Ready d := ⟨jump_quiet qc (by decide),q.enabled,q.clear,rfl⟩
  obtain ⟨v,ops,done,pc,clock,bd,sent,sw,raw,frame⟩ := Straight.stop d qd.toQuiet qd.clean qd.clear (by rw [qd.enabled]; rfl) (by change 0+1 < _;decide)
  have last := Window.quiet (s := d) stopCode ops pc second.fresh bd (by
    intro i hi pre
    simp [Straight.shutdown] at hi
    rcases hi with rfl|rfl <;> rfl)
  refine ⟨v,((run.trans first).trans second).trans ⟨⟨_,last.run,last.observed⟩,last.fresh⟩,done,
    pc,clock,bd,sent,⟨frame.stack,?_,?_⟩,?_⟩
  · rw [frame.switched,clock]
    change u.wallClock+6 ≤ u.wallClock+28
    omega
  · rw [sw,clock]
    change u.wallClock+3 ≤ u.wallClock+28
    omega
  · rw [raw,clock]
    exact Nat.le_trans start.ones (Nat.le_add_right u.wallClock 28)

end Pipeline.RTMQ.Onboard
