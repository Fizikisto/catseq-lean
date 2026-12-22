import RTMQ.Conversion.ScheduleToMachine.Master
import RTMQ.Checker.RTFuncChecker

namespace RTMQ.Lowering.Call
open RTMQ.Spec RTMQ.IR CoreDefs
variable {B : Type} [BoardIO B] {u s v : Straight.State B} {im : Array Word}

/-- RET consumes LNK. Issuing a jump does not reset the outstanding RAW
deadline of LNK or its selector. -/
structure Ready (s : Straight.State B) : Prop extends Straight.Ready s where
  link : linkReadable s

/-- A closed leaf has no TCS footprint, including outstanding writes. -/
structure Untouched (s v : Straight.State B) : Prop where
  stack : v.stk = s.stk
  read : v.stkReadReadyAt = s.stkReadReadyAt
  write : v.stkWriteReadyAt = s.stkWriteReadyAt
  values : v.tcsMem = s.tcsMem
  ready : v.tcsReady = s.tcsReady
  cursor : v.cursor = s.cursor
  sent : v.ext.sent = s.ext.sent

omit [BoardIO B] in
theorem Untouched.refl (s : Straight.State B) : Untouched s s :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

omit [BoardIO B] in
theorem Untouched.trans (a : Untouched s u) (b : Untouched u v) : Untouched s v :=
  ⟨b.stack.trans a.stack,b.read.trans a.read,b.write.trans a.write,b.values.trans a.values,
    b.ready.trans a.ready,b.cursor.trans a.cursor,b.sent.trans a.sent⟩

omit [BoardIO B] in
theorem Untouched.frame (h : Untouched s v) (width : Nat) :
    CallerFrame s.stk.toNat width s v ∧ kernelValues v = kernelValues s := by
  constructor
  · intro j _ _
    rw [h.values,h.ready]
    exact ⟨rfl,rfl⟩
  · unfold kernelValues
    rw [h.values,h.ready]

theorem Ready.jump {dest : Nat} (q : Ready s) (safe : dest < ichCapacity) :
    Ready (jumpState s dest) := by
  refine ⟨⟨⟨⟨rfl,q.aligned,rfl,safe⟩,q.idle⟩,q.enabled,q.clear,rfl⟩,?_⟩
  have h := q.link
  unfold linkReadable at h ⊢
  simp +ground [jumpState,Vector.getD,Vector.set!] at h ⊢
  omega



/-- A caller can carry every outstanding CSR deadline through a leaf.
The horizon includes the latest possible RAW hazard created by the leaf. -/
structure Deadlines (s v : Straight.State B) (horizon : Nat) : Prop where
  selector : v.selectorReady = s.selectorReady
  csr : ∀ a : Nat, v.csrReady.getD a 0 ≤ max (s.csrReady.getD a 0) horizon

omit [BoardIO B] in
theorem Deadlines.write {x : Nat} {addr : CsrAddr} {t}
    (sel : v.selectorReady = s.selectorReady)
    (wr : v.csrReady = s.csrReady.set! addr.toNat t) (fit : t ≤ x) : Deadlines s v x := by
  refine ⟨sel,fun a => ?_⟩
  rw [wr]
  have bound := addr.isLt
  change addr.toNat < 256 at bound
  simp [Vector.getD,Vector.set!,Array.setIfInBounds,bound,Array.getElem?_set]
  split <;> try simp
  all_goals omega

omit [BoardIO B] in
theorem Deadlines.trans {x y} (a : Deadlines s u x) (b : Deadlines u v y) (later : x ≤ y) :
    Deadlines s v y := by
  refine ⟨b.selector.trans a.selector,fun i => ?_⟩
  have := a.csr i
  have := b.csr i
  omega

omit [BoardIO B] in
theorem Deadlines.jump (s : Straight.State B) (a : Nat) :
    Deadlines s (jumpState s a) (s.wallClock+10) :=
  .write (addr := ptrAddr) rfl rfl (by unfold csrGap;omega)

omit [BoardIO B] in
theorem Deadlines.ret {dest : Nat} (d : Deadlines (jumpState s dest) u (u.wallClock+csrGap))
    (later : s.wallClock+10 ≤ u.wallClock) :
    Deadlines s (jumpState u u.lnk.toNat) (u.wallClock+10) :=
  ((jump s dest).trans d (by omega)).trans (jump u _) (by unfold csrGap;omega)

structure Delay (s v : Straight.State B) (code : List Instr) (n : Nat) : Prop where
  run : runBody s code = some v
  next : Ready v
  pc : v.pc = s.pc + code.length
  time : v.wallClock = s.wallClock+n
  link : v.lnk = s.lnk
  held : Untouched s v
  deadlines : Deadlines s v (v.wallClock+csrGap)
  board : v.ext.board = s.ext.board

theorem Ready.linear (h : Ready s) (n : Nat)
    (room : s.pc + (linearWait n).length < ichCapacity) :
    ∃ v, Delay s v (linearWait n) n := by
  obtain ⟨_,v,run,q,pc,clock,f⟩ := wait_linear_sound s n h.toQuiet room
  refine ⟨v,run,⟨⟨q,f.mask.trans h.enabled,f.clear h.clear,f.high h.clean⟩,?_⟩,pc,clock,
    f.link,⟨f.stack,f.switched,f.stackWrite,f.memory,f.ready,f.cursor,by rw [f.peripheral]⟩,
    ⟨f.selector,fun _ => by rw [f.csr];exact Nat.le_max_left ..⟩,by rw [f.peripheral]⟩
  have l := h.link
  unfold linkReadable at l ⊢
  rw [f.selector,f.csr,f.peripheral,clock]
  exact Nat.le_trans l (Nat.le_add_right ..)


private theorem Ready.delayed (h : Ready s) {n : Nat} {code : List Instr}
    (ready : Straight.Ready v) (exec : runBody s code = some v)
    (pc : v.pc = s.pc+code.length) (clock : v.wallClock = s.wallClock+n)
    {t : Nat} (view : callWaitView v = callWaitView s ∧
      v.csrReady = (s.csrReady.set! timAddr.toNat (t+csrGap)).set! rsmAddr.toNat (t+1+csrGap))
    (safe : t+1 ≤ v.wallClock) : Delay s v code n := by
  obtain ⟨view,deadline⟩ := view
  simp only [callWaitView,waitView,Prod.mk.injEq] at view
  obtain ⟨⟨mem,raw,stk,lnk,cur,read,ext⟩,sel,link,wr⟩ := view
  have sent := congrArg CohExt.sent ext
  have board := congrArg CohExt.board ext
  change v.ext.board = s.ext.board at board
  let mid := {s with csrReady := s.csrReady.set! timAddr.toNat (t+csrGap)}
  have tim : Deadlines s mid (t+csrGap) := .write (addr := timAddr) rfl rfl (Nat.le_refl _)
  have rsm : Deadlines mid v (v.wallClock+csrGap) :=
    .write (addr := rsmAddr) sel deadline (by omega)
  refine ⟨exec,⟨ready,?_⟩,pc,clock,lnk,⟨stk,read,wr,mem,raw,cur,sent⟩,
    tim.trans rsm (by omega),board⟩
  have l := h.link
  unfold linkReadable at l ⊢
  rw [sel,link]
  have eq : Peripherals.selector v.ext lnkAddr = Peripherals.selector s.ext lnkAddr := by
    simp [Peripherals.selector,board]
  rw [eq];omega

theorem Ready.timer (h : Ready s) {hi lo} (valid : timMinLoad ≤ (hi ++ lo).toNat)
    (room : s.pc + (timerWords hi lo).length < ichCapacity) :
    ∃ v, Delay s v (timerWords hi lo) (1+(hi ++ lo).toNat) := by
  change s.pc+3 < _ at room
  obtain ⟨v,run,pc,free,clock,fetch,idle,align,clear,on,clean⟩ :=
    timer_wait_sound s hi lo h.toIssueReady (by omega) h.idle h.clear valid
  exact ⟨v,h.delayed ⟨⟨⟨free,align,fetch.symm,by omega⟩,idle⟩,on,clear,clean⟩ run
    pc (by omega) (timerView _ _ _ _ run) (by unfold timMinLoad at valid;omega)⟩

theorem Ready.fixed (h : Ready s) (n : Nat) (fit : n ≤ 2^32)
    (room : s.pc + (Gap.emit .fixed n).length < ichCapacity) :
    ∃ v, Delay s v (Gap.emit .fixed n) n := by
  unfold Gap.emit at room ⊢
  split at room
  · rename_i yes
    have lo := Gap.legal yes
    have eq := timParts n fit
    dsimp only at eq
    obtain ⟨v,d⟩ := h.timer (hi := _) (lo := _) (by rw [eq];unfold timMinLoad;omega) room
    rw [eq, show 1+(n-1) = n by omega] at d
    rw [ite_eq_left yes]
    exact ⟨v,d⟩
  · rename_i no
    rw [ite_eq_right no];exact h.linear _ room

theorem Ready.dynamic (h : Ready s) {n : Nat} {r : Reg} (ready : Straight.Ready v)
    (exec : runBody s [timerLoadReg r,timerHold] = some v)
    (valid : timMinLoad ≤ n) (pc : v.pc = s.pc+2) (clock : v.wallClock = s.wallClock+n) :
    Delay s v [timerLoadReg r,timerHold] n := by
  exact h.delayed ready exec pc clock (registerView _ _ _ exec) (by unfold timMinLoad at valid; omega)

/-- A closed callee may change devices, while keeping the caller's window
and the incoming link available until the final return. -/
structure Body (s u : Straight.State B) (words : List Instr) (cycles : Nat) : Prop where
  run : runBody s words = some u
  next : Ready u
  pc : u.pc = s.pc + words.length
  clock : u.wallClock = s.wallClock + cycles
  link : u.lnk = s.lnk
  held : Untouched s u
  deadlines : Deadlines s u (u.wallClock+csrGap)

theorem Delay.body {code n} (d : Delay s u code n) : Body s u code n :=
  ⟨d.run,d.next,d.pc,d.time,d.link,d.held,d.deadlines⟩

theorem Body.thenDo {before after n m} (a : Body s u before n) (b : Body u v after m) :
    Body s v (before++after) (n+m) := by
  refine ⟨?_,b.next,by rw [b.pc,a.pc,List.length_append,Nat.add_assoc],
    by rw [b.clock,a.clock,Nat.add_assoc],b.link.trans a.link,a.held.trans b.held,
    a.deadlines.trans b.deadlines (by rw [b.clock];omega)⟩
  change List.foldlM _ _ _ = _
  rw [List.foldlM_append]
  exact (show (runBody s before).bind (fun q => runBody q after) = some v by rw [a.run];exact b.run)

theorem Body.nil (h : Ready s) : Body s s [] 0 := ⟨rfl,h,rfl,rfl,rfl,.refl s,
    ⟨rfl,fun _ => Nat.le_max_left ..⟩⟩

theorem Body.edge {x : Master.State} (h : Ready x) {mask value : Word}
    (direction : x.ext.board.dio.getD 0 0 &&& mask = 0)
    (past : ∀ e ∈ x.ext.board.trace.head?, e.cycle < x.wallClock)
    (room : x.pc+1 < ichCapacity) (nz : mask ≠ 0)
    {a b} (m : Straight.maskValue x a = some mask) (v : Straight.sourceValue x b = some value) :
    ∃ y, Body x y [.amk ttlAddr a b .next] 1 ∧
      y.ext.board = (Master.write x mask value).ext.board := by
  let i := Instr.amk ttlAddr a b .next
  let y := finish x (Master.write x mask value) i false
  refine ⟨y,⟨?_,⟨⟨⟨⟨rfl,h.aligned,rfl,room⟩,h.idle⟩,h.enabled,?_,rfl⟩,?_⟩,
    rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    .write (addr := ttlAddr) rfl rfl (Nat.le_refl _)⟩,rfl⟩
  · change (stepInstr x i).bind some = _
    rw [Master.amk_masked_step x h.toQuiet direction past nz m v]
    rfl
  · simp [y,finish,Master.write,h.clear]
  · have l := h.link
    unfold linkReadable at l ⊢
    simp +ground [y,finish,Master.write,i,Vector.getD,Vector.set!,Peripherals.selector,BoardIO.selector] at l ⊢
    omega


/-- Public machine obligation. It is deliberately independent of the
implementation's length, private labels, body syntax and fetch count. -/
structure Return (im : Array Word) (s v : Straight.State B) (completion : Nat) : Prop where
  fetched : ∃ n, runImage im n s = some v
  resume : v.pc = s.pc+1
  cleanLow : v.gloStaged = none
  next : Ready v
  clock : v.wallClock = s.wallClock + completion
  frame : Untouched s v
  deadlines : Deadlines s v v.wallClock

variable {fn : BitVec 20} {k : BoardKind} {b : IsoBody k}

/-- Only the provider needs to open its leaf. Clients receive the call
judgment specialized to the linked entry address. -/
theorem Body.returned [PcBlindBoard B] (start : Ready s)
    (target : fn.toNat < ichCapacity) (cont : s.pc+1 < ichCapacity)
    (callWord : im[s.pc]? = some (encode (.clo ptrAddr fn .pause)))
    (leaf : b.frame = none)
    (static : ∀ i ∈ b.words, i.pcIndependent = true)
    (room : fn.toNat+b.words.length < ichCapacity)
    (code : EncodedAt im fn.toNat (b.prefixWords ++ [b.retWord]))
    (run : Body (jumpState s fn.toNat) u b.words b.cycles) :
    ∃ v, Return im s v (b.overhead+b.cycles) ∧ v.ext.board = u.ext.board ∧
      runImage im (1+(b.prefixWords.length+1)) s = some v := by
  have lnk : u.lnk.toNat = s.pc+1 := by
    rw [run.link]
    change (BitVec.ofNat 32 (s.pc+1)).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    change s.pc+1 < 131072 at cont
    omega
  have safe := lnk.symm ▸ cont
  let z := jumpState u u.lnk.toNat
  have ret : stepInstr u b.retWord = some z := by
    simp only [IsoBody.retWord,leaf,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    exact ret_link_step u run.next.toQuiet run.next.link safe
  have cost : z.wallClock = s.wallClock+(b.overhead+b.cycles) := by
    have j : u.wallClock = s.wallClock+10+b.cycles := run.clock
    change u.wallClock+10 = _
    rw [IsoBody.overhead,leaf];simp;omega
  have held : Untouched s z := by
    exact ⟨run.held.stack,run.held.read,run.held.write,run.held.values,run.held.ready,
      run.held.cursor,run.held.sent⟩
  have high : highForPtr s = 0 := by simp [highForPtr,start.clean]
  let cert : IsoExecution b s fn 0 (fun _ _ => True) :=
    ⟨z,by
      rw [call_step s fn start.toQuiet high target,Option.bind_some,IsoBody.prefixWords,leaf]
      change List.foldlM _ _ (b.words ++ [b.retWord]) = _
      rw [List.foldlM_append]
      change (runBody _ b.words).bind (fun t => (stepInstr t b.retWord).bind some) = _
      rw [run.run,Option.bind_some,ret];rfl,
    lnk,held.stack,cost,(held.frame 0).1,(held.frame 0).2,trivial⟩
  have fetched := callIso_roundtrip_sound s b cert start.toQuiet high target callWord code
    (by simpa [IsoBody.prefixWords,leaf] using static)
    (by simpa [IsoBody.prefixWords,leaf] using room)
  exact ⟨z,⟨⟨_,fetched.1⟩,lnk,rfl,run.next.jump safe,cost,held,
    run.deadlines.ret (by rw [run.clock]; exact Nat.le_add_right ..)⟩,rfl,fetched.1⟩

structure Segment (im : Array Word) (s v : Straight.State B) (n : Nat) : Prop where
  run : ∃ k, runImage im k s = some v
  next : Ready v
  clock : v.wallClock = s.wallClock + n
  link : v.lnk = s.lnk
  held : Untouched s v
  deadlines : Deadlines s v (v.wallClock+csrGap)

theorem Body.segment {code n} (d : Body s v code n)
    (words : EncodedAt im s.pc code) (ok : ∀ i ∈ code, i.pcIndependent = true) : Segment im s v n :=
  ⟨⟨_,runBody_fetch _ _ _ _ words ok (by rw [← d.pc];exact Nat.le_of_lt d.next.bound) d.run⟩,
    d.next,d.clock,d.link,d.held,d.deadlines⟩

theorem Segment.thenDo {n m} (d : Segment im s u n) (e : Segment im u v m) :
    Segment im s v (n+m) := by
  obtain ⟨j,h⟩ := d.run
  obtain ⟨k,g⟩ := e.run
  exact ⟨⟨j+k,by rw [runImage_add,h];exact g⟩,e.next,by rw [e.clock,d.clock,Nat.add_assoc],
    e.link.trans d.link,d.held.trans e.held,
    d.deadlines.trans e.deadlines (by rw [e.clock];omega)⟩

theorem Segment.returned {fn : BitVec 20} {n : Nat}
    (start : Ready s) (target : fn.toNat < ichCapacity) (cont : s.pc+1 < ichCapacity)
    (callWord : im[s.pc]? = some (encode (.clo ptrAddr fn .pause)))
    (d : Segment im (jumpState s fn.toNat) u n)
    (retWord : im[u.pc]? = some (encode (.amk ptrAddr (.xp 2 0) (.csr lnkAddr) .pause))) :
    ∃ v, Return im s v (20+n) ∧ v.ext.board = u.ext.board := by
  have lnk : u.lnk.toNat = s.pc+1 := by
    rw [d.link]
    change (BitVec.ofNat 32 (s.pc+1)).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    change s.pc+1 < 131072 at cont
    omega
  have safe := lnk.symm ▸ cont
  let z := jumpState u u.lnk.toNat
  have high : highForPtr s = 0 := by simp [highForPtr,start.clean]
  have first := fetchOne s _ _ callWord start.bound (call_step s fn start.toQuiet high target)
  have last := fetchOne u z _ retWord d.next.bound (ret_link_step u d.next.toQuiet d.next.link safe)
  obtain ⟨k,run⟩ := d.run
  refine ⟨z,⟨⟨1+(k+1),?_⟩,lnk,rfl,d.next.jump safe,?_,?_,
    d.deadlines.ret (by rw [d.clock];exact Nat.le_add_right ..)⟩,rfl⟩
  · rw [runImage_add,first,Option.bind_some,runImage_add,run,Option.bind_some,last]
  · have tick : u.wallClock = s.wallClock+10+n := d.clock
    change u.wallClock+10 = _
    omega
  · exact ⟨d.held.stack,d.held.read,d.held.write,d.held.values,d.held.ready,d.held.cursor,d.held.sent⟩

end RTMQ.Lowering.Call
