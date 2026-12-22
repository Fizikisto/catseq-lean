import Pipeline.RTMQ.Onboard.Moves
import Pipeline.RTMQ.Host.CoherentExecution

namespace Pipeline.RTMQ.Onboard
open RTMQ.Spec RTMQ.IR RTMQ.Lowering
open RTMQ.Controller.Onboard Preparation Straight ImageReplay CommitLog Host.Coherent
variable {B : Type} [BoardIO B] [Logged B] [Observer B]
variable {u v z : State B} {im : Array Word}

/-- Count actual instruction fetches, even for a backwards return PC. -/
structure Silent (im : Array Word) (u v : State B) : Prop where
  trace : ∃ n, runImage im n u = some v ∧ fetchTrace im n u = some (v,[])
  fresh : Fresh v

theorem Silent.trans (a : Silent im u v) (b : Silent im v z) : Silent im u z := by
  obtain ⟨m,run,h⟩ := a.trace
  obtain ⟨n,next,t⟩ := b.trace
  refine ⟨⟨m+n,?_,fetch_append h t⟩,b.fresh⟩
  rw [runImage_add,run];exact next

theorem Silent.one {i : Instr} (past : Fresh u) (atPc : im[u.pc]? = some (encode i))
    (ready : Quiet u) (step : stepInstr u i = some v) (same : v.ext.board = u.ext.board)
    (quiet : writesPdm u.toCoreState i = false) : Silent im u v := by
  have fetch : fetchStep im u = some v := by
    simpa [fetchStep,ready.bound,guard,atPc,decode_encode] using step
  have obs := Observer.quiet _ _ _ v.ext.board (show Earlier _ _ from
    by rw [same]; exact past) quiet
  refine ⟨⟨1,?_,?_⟩,past.after same (Nat.le_of_lt (step_log step).1)⟩
  · rw [runImage_eq_iter]; simp [Iter,fetch]
  · simp [fetchTrace,atPc,decode_encode,fetch,obs,Except.toOption]

theorem prep_silent {xs w} (a : Exec u v xs w) (past : Fresh u)
    (code : EncodedAt im u.pc xs) : Silent im u v := by
  have ok : ∀ i ∈ xs, i.pcIndependent = true ∧ ∀ pre, writesPdm pre i = false := by
    intro i hi
    have only := a.localCode i hi
    cases i <;> simp [registerOnly] at only <;> try exact ⟨rfl,fun _ => rfl⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := only; exact ⟨rfl,fun _ => rfl⟩
  have window : Window im u.pc xs := ⟨code,by rw [← a.pc];exact Nat.le_of_lt a.ready.bound,
    List.all_eq_true.mpr (fun i h => (ok i h).1)⟩
  have run := window.quiet a.steps a.pc past (congrArg CohExt.board a.ext) (fun i h => (ok i h).2)
  exact ⟨⟨_,run.run,run.observed⟩,run.fresh⟩


open CatSeq.Template
variable {s : Schema} {k : BoardKind} {p : Plan s} {b : Binding s}
variable {t : Timer s} {args : List Reg}

structure Leaf (k : BoardKind) (p : Plan s) (t : Timer s) (args : List Reg)
    (code : List Instr) : Prop where
  origin : ∃ f block final returns xs,
    arithmetic k p t = .ok (f,args) ∧ f.blocks[0]? = some block ∧
    LocalTiming.allocate f {} block.body = some final ∧ block.term = .ret returns ∧
    moveArgs f returns = some xs ∧ code = (final.emit xs).words.toList

/-- Invariant at the next pending timer copy. -/
structure Caller (u : State B) (xs : List Word) : Prop where
  quiet : Quiet u
  fresh : Fresh u
  link : linkReadable u
  clean : u.chiStaged = none
  slots : Live u.toCoreState xs
  sw : u.stkWriteReadyAt ≤ u.wallClock
  upper : u.rsm.extractLsb' 20 12 = 0
  clear : u.pendingResume = false

omit [Observer B] in
theorem Caller.jump {xs dest} (q : Caller u xs) (room : dest < ichCapacity) :
    Caller (jumpState u dest) xs :=
  ⟨jump_quiet q.quiet room,q.fresh.after rfl (Nat.le_add_right ..),
    jump_link q.link,rfl,jump_live q.slots,Nat.le_trans q.sw (Nat.le_add_right ..),q.upper,q.clear⟩

omit [Observer B] in
theorem Caller.advance {xs code w} (q : Caller u xs) (step : Exec u v code w)
    (small : ∀ i, w i → i < 32) : Caller v xs :=
  ⟨step.ready,q.fresh.after (congrArg CohExt.board step.ext) (by rw [step.clock];omega),
    exec_link step q.link,step.clean q.clean,preserve_live q.slots step small,
    by rw [step.write,step.clock];exact Nat.le_trans q.sw (Nat.le_add_right ..),by rw [step.mask];exact q.upper,
    step.pending.trans q.clear⟩

omit [Observer B] [Logged B] [BoardIO B] in
theorem Live.prefix {xs ys} (h : Live u.toCoreState (xs ++ ys)) : Live u.toCoreState xs := by
  refine ⟨Nat.le_trans (by simp) h.room,h.base,h.switched,?_⟩
  intro i w hw
  exact h.cells _ _ (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hw).choose];exact hw)

def ret : Instr := .amk ptrAddr (.xp 2 0) (.csr lnkAddr) .pause


structure Protected (u v : State B) : Prop where
  link : v.tcsMem.getD 30 0 = u.tcsMem.getD 30 0
  ready : v.tcsReady.getD 30 0 = u.tcsReady.getD 30 0
  ext : v.ext = u.ext
  mask : v.rsm = u.rsm
  pending : v.pendingResume = u.pendingResume
  cursor : v.cursor = u.cursor
  one : v.tcsReady.getD 1 0 = u.tcsReady.getD 1 0

omit [Observer B] [Logged B] [BoardIO B] in
theorem Protected.trans (a : Protected u v) (b : Protected v z) : Protected u z :=
  ⟨b.link.trans a.link,b.ready.trans a.ready,b.ext.trans a.ext,b.mask.trans a.mask,
    b.pending.trans a.pending,b.cursor.trans a.cursor,b.one.trans a.one⟩

omit [Observer B] [Logged B] [BoardIO B] in
theorem Protected.jump (u : State B) (d : Nat) : Protected u (jumpState u d) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

omit [Observer B] [Logged B] in
theorem Protected.straight {code w} (step : Exec u v code w) (link : ¬w 30) (one : ¬w 1) :
    Protected u v :=
  ⟨(step.keep _ link).1,(step.keep _ link).2,step.ext,step.mask,step.pending,step.cursor,
    (step.keep _ one).2⟩

theorem Leaf.execute {code done} (leaf : Leaf k p t args code)
    (q : Caller u (p.payload b))
    (width : (p.payload b ++ done).length ≤ RTMQ.RegisterWindow.driverWidth)
    (pendingValues : Filled u.toCoreState (p.payload b ++ done) (u.wallClock+1)) (entry : BitVec 20)
    (start : entry.toNat+code.length < ichCapacity) (back : u.pc+args.length+1 < ichCapacity)
    (placed : EncodedAt im u.pc (moves 0 args))
    (callWord : im[u.pc+args.length]? = some (encode (.clo ptrAddr entry .pause)))
    (body : EncodedAt im entry.toNat code)
    (returnWord : im[entry.toNat+code.length]? = some (encode ret)) :
    ∃ v, Silent im u v ∧ Caller v (p.payload b ++ done) ∧ Protected u v ∧
      v.pc = u.pc+args.length+1 ∧ v.wallClock = u.wallClock+args.length+10+code.length+10 ∧
      readTcs v.toCoreState (argReg 0) = some (t.result b) := by
  obtain ⟨f,block,final,returns,xs,ok,ent,allocated,ending,moved,rfl⟩ := leaf.origin
  let ws := (final.emit xs).words.toList
  obtain ⟨a,passed,inputs⟩ := pass_args (dest := entry.toNat) ok b q.quiet (by omega) q.slots
  have pc : a.pc = u.pc + args.length := by simpa [moves] using passed.pc
  have qa := q.advance passed (fun _ h => Nat.lt_trans h.2 (by decide))
  have safepc : entry.toNat < ichCapacity := by omega
  have jump := call_step a entry qa.quiet (by simp [highForPtr,qa.clean]) safepc
  rw [← pc] at callWord
  have first := Silent.one qa.fresh callWord qa.quiet jump rfl rfl
  have live : Live (jumpState a entry.toNat).toCoreState (p.payload b ++ done) := by
    have ha := (qa.jump safepc).slots
    refine ⟨width,ha.base,ha.switched,?_⟩
    intro i v h
    have step := passed.preserve (pendingValues i v h)
      (by simp [bankFrom,slotAddr,slotBase];omega) (d := a.wallClock+10) (by rw [passed.clock];omega)
    exact step
  have qb : Caller (jumpState a entry.toNat) (p.payload b ++ done) :=
    {qa.jump safepc with slots := live}
  obtain ⟨c,ran,out⟩ := timer_run ok b ent allocated ending moved qb.quiet
    (by simpa [jumpState] using start) inputs
  have qc := qb.advance ran (by intro i h; unfold results at h;omega)
  have lastPc : c.pc = entry.toNat+ws.length := ran.pc
  have target : c.lnk.toNat = u.pc+args.length+1 := by
    rw [ran.link]
    change (BitVec.ofNat 32 (a.pc+1)).toNat = _
    rw [pc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans back (by decide))]
  have okBack : c.lnk.toNat < ichCapacity := target.symm ▸ back
  have retStep := ret_link_step c qc.quiet qc.link okBack
  have last := Silent.one (i := ret) qc.fresh (by rw [lastPc];exact returnWord) qc.quiet retStep rfl rfl
  have silent := ((prep_silent passed q.fresh placed).trans first).trans
    ((prep_silent ran qb.fresh body).trans last)
  refine ⟨_,silent,qc.jump okBack,?_,target,?_,jump_result out⟩
  · exact ((Protected.straight passed (by unfold bankFrom;decide) (by unfold bankFrom;decide)).trans (.jump _ _)).trans
      ((Protected.straight ran (by unfold results;decide) (by unfold results;decide)).trans (.jump _ _))
  · have clock := passed.clock
    simp [moves] at clock
    change c.wallClock + 10 = _
    rw [ran.clock]
    simp only [jumpState,clock]

end Pipeline.RTMQ.Onboard
