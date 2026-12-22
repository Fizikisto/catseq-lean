import RTMQ.Checker.Call
import RTMQ.Conversion.ScheduleToMachine.Preparation

namespace RTMQ.Lowering.Call
open RTMQ.Spec RTMQ.IR CoreDefs Preparation Straight
variable {B : Type} [BoardIO B] {s u v : State B} {im : Array Word}
variable {xs : List Instr} {w : Nat → Prop} {f : BitVec 8}

/-- Memory and its RAW scoreboard are protected together. -/
def Preserves (s u : State B) (writes : Nat → Prop) : Prop :=
  ∀ i, ¬ writes i → u.tcsMem.getD i 0 = s.tcsMem.getD i 0 ∧
    u.tcsReady.getD i 0 = s.tcsReady.getD i 0

omit [BoardIO B] in
theorem Preserves.trans (a : Preserves s u w) (b : Preserves u v w) : Preserves s v w :=
  fun i h => ⟨(b i h).1.trans (a i h).1,(b i h).2.trans (a i h).2⟩

omit [BoardIO B] in
theorem Preserves.stored {i : Nat} (x : Word) (own : w i) : Preserves s (stored s i x) w := by
  intro j outside
  have diff : i ≠ j := by rintro rfl; contradiction
  simp [RTMQ.Lowering.stored,advance,Vector.getD,Vector.set!,Array.setIfInBounds]
  split <;> simp [diff]

omit [BoardIO B] in
theorem Preserves.frame {base width} (a : Preserves s u w)
    (kernel : ∀ i, 28 ≤ i → i < 32 → ¬ w i)
    (localSlots : ∀ i, base+32 ≤ i → i < base+32+width → ¬ w i) :
    kernelValues u = kernelValues s ∧ CallerFrame base width s u := by
  constructor
  · unfold kernelValues
    apply List.map_congr_left
    intro i hi
    have := a (28+i) (kernel _ (by omega) (by simp at hi;omega))
    exact Prod.ext this.1 this.2
  · intro j lo hi
    simpa [Vector.getD,j.isLt] using a j (localSlots _ lo hi)

/-- A linked segment with explicit TCS writes, running for n physical ticks.
A final jump permits a stronger bound than the general CSR horizon. -/
structure Path (im : Array Word) (s u : State B) (n : Nat) (w : Nat → Prop) : Prop where
  run : ∃ k, runImage im k s = some u
  next : Ready u
  clock : u.wallClock = s.wallClock+n
  keep : Preserves s u w
  sent : u.ext.sent = s.ext.sent
  cursor : u.cursor = s.cursor
  deadlines : Deadlines s u (u.wallClock+csrGap)

variable {n m : Nat}

theorem Path.thenDo (a : Path im s u n w) (b : Path im u v m w) :
    Path im s v (n+m) w := by
  obtain ⟨j,h⟩ := a.run
  obtain ⟨k,g⟩ := b.run
  exact ⟨⟨j+k,by rw [runImage_add,h];exact g⟩,b.next,by rw [b.clock,a.clock,Nat.add_assoc],
    a.keep.trans b.keep,b.sent.trans a.sent,b.cursor.trans a.cursor,
    a.deadlines.trans b.deadlines (by rw [b.clock];omega)⟩

omit [BoardIO B] in
theorem Deadlines.later {i j : Nat} (d : Deadlines s u i) (h : i ≤ j) :
    Deadlines s u j := ⟨d.selector,fun a => by have := d.csr a;omega⟩

theorem Return.path (r : Return im s u n) : Path im s u n w :=
  ⟨r.fetched,r.next,r.clock,by intro i _;rw [r.frame.values,r.frame.ready];simp,
    r.frame.sent,r.frame.cursor,r.deadlines.later (Nat.le_add_right ..)⟩

theorem Path.exec (h : Ready s) (d : Exec s u xs w) (encoded : EncodedAt im s.pc xs) :
    Path im s u xs.length w := by
  have plain : ∀ i ∈ xs, i.pcIndependent := by
    intro i hi
    have ok := d.localCode i hi
    cases i <;> simp [registerOnly,Instr.nop] at ok <;> try rfl
    simp_all [Instr.pcIndependent]
  have read : linkReadable u := by
    have l := h.link
    unfold linkReadable at l ⊢
    rw [d.ext,d.csr,d.selector,d.clock];omega
  exact ⟨⟨_,runBody_fetch _ _ _ _ encoded plain (by rw [← d.pc];exact Nat.le_of_lt d.ready.bound)
      d.steps⟩,⟨⟨d.ready,d.mask.trans h.enabled,d.pending.trans h.clear,d.clean h.clean⟩,read⟩,
    d.clock,d.keep,by rw [d.ext],d.cursor,⟨d.selector,fun i => by rw [d.csr];omega⟩⟩

theorem Path.jump {fn : BitVec 20} (h : Ready s) (fit : fn.toNat < ichCapacity)
    (word : im[s.pc]? = some (encode (.clo ptrAddr fn .pause))) :
    Path im s (jumpState s fn.toNat) 10 w := by
  have step := call_step s fn h.toQuiet (by simp [highForPtr,h.clean]) fit
  exact ⟨⟨1,fetchOne _ _ _ word h.bound step⟩,h.jump fit,rfl,fun _ _ => ⟨rfl,rfl⟩,
    rfl,rfl,(Deadlines.jump s fn.toNat).later (Nat.le_add_right ..)⟩

def setupCode (f : BitVec 8) := prologWords f (.nop .next) ++ [.nop .next,.nop .next]

/-- The prologue saves the parent link above the protected window.
Its two fill words also make window reads legal at the nested CALL. -/
structure Entered (s u : State B) (f : BitVec 8) : Prop where
  pc : u.pc = s.pc+5
  board : u.ext.board = s.ext.board
  stack : u.stk = s.stk + f.signExtend 32
  index : u.stk.toNat = s.stk.toNat+f.toNat
  reading : u.stkReadReadyAt ≤ u.wallClock
  writing : u.stkWriteReadyAt ≤ u.wallClock
  saved : Cell u.toCoreState (u.stk.toNat+32) s.lnk u.wallClock

theorem Path.enter (h : Ready s) (fit : s.pc+5 < ichCapacity) (small : f.toNat ≤ 127)
    (space : s.stk.toNat+f.toNat+32 < 4096)
    (slot : w (s.stk.toNat+f.toNat+32)) (code : EncodedAt im s.pc (setupCode f)) :
    ∃ u, Path im s u 5 w ∧ Entered s u f := by
  let a := afterNop (adjusted s f)
  have read : linkReadable a := by
    have h' := h.link
    simp +ground [linkReadable,a,afterNop,adjusted,advance,Vector.getD,Vector.set!] at h' ⊢
    omega
  have gap := PrologSlot.nop s f h.toQuiet (by omega) read
  let z := stored a (s.stk.toNat+f.toNat+32) s.lnk
  obtain ⟨exec,_,_,stk,_,ready,val,_⟩ := prolog_sound s a f _ h.toQuiet gap small space
  have q : Quiet z := ⟨⟨rfl,h.aligned,rfl,by change s.pc+3 < _;omega⟩,h.idle⟩
  let t := afterNop z
  have n1 := Exec.nop (w := w) q (by change s.pc+4 < _;omega)
  have n2 := Exec.nop (w := w) n1.ready fit
  let y := afterNop t
  have path : runBody s (setupCode f) = some y := by
    change (runBody s (prologWords f (.nop .next) ++ [.nop .next,.nop .next])) = _
    change List.foldlM _ _ _ = _
    rw [List.foldlM_append]
    change (runBody s (prologWords f (.nop .next))).bind _ = _
    rw [exec];exact (n1.append n2).steps
  have plain : ∀ i ∈ setupCode f, i.pcIndependent := by
    intro i hi
    simp [setupCode,prologWords] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> rfl
  have idx : y.stk.toNat = s.stk.toNat+f.toNat := by
    change (s.stk + f.signExtend 32).toNat = _
    rw [BitVec.toNat_add,positive_frame f small];omega
  refine ⟨y,⟨⟨_,runBody_fetch _ _ _ _ code plain (Nat.le_of_lt fit) path⟩,
    ⟨⟨n2.ready,h.enabled,h.clear,rfl⟩,?_⟩,rfl,?_,rfl,rfl,?_⟩,
    rfl,rfl,stk,idx,Nat.le_refl _,by change s.wallClock+2 ≤ s.wallClock+5;omega,?_⟩
  · change max _ _ ≤ s.wallClock+5
    exact Nat.le_trans read (by change s.wallClock+2 ≤ _;omega)
  · exact Preserves.stored s.lnk slot (s := a)
  · exact Deadlines.write (addr := stkAddr) rfl rfl (by change _ ≤ s.wallClock+5+csrGap;omega)
  · rw [idx]
    exact ⟨val,by change z.tcsReady.getD _ _ ≤ s.wallClock+5;rw [ready];omega⟩

theorem Path.leave {back stk : Word}
    (h : Ready s) (fit : s.pc+2 < ichCapacity) (small : f.toNat ≤ 127)
    (stack : s.stk = stk + f.signExtend 32)
    (room : s.stk.toNat+32 < 4096) (canRead : s.stkReadReadyAt ≤ s.wallClock)
    (saved : Cell s.toCoreState (s.stk.toNat+32) back s.wallClock)
    (slot : w 5) (cont : back.toNat < ichCapacity) (code : EncodedAt im s.pc (epilogWords f)) :
    ∃ v, Path im s v 12 w ∧ v.pc = back.toNat ∧ v.stk = stk ∧
      v.stkReadReadyAt ≤ v.wallClock ∧ v.stkWriteReadyAt ≤ v.wallClock ∧
      v.ext = s.ext ∧ v.gloStaged = none ∧ Deadlines s v v.wallClock := by
  let a := stored s 5 back
  let b := adjusted a (-f)
  have copy : stepInstr s copyLink = some a := by
    rw [copy_step s h.toQuiet canRead room saved.2,saved.1]
  have q : Quiet a := ⟨⟨rfl,h.aligned,rfl,by change s.pc+1 < _;omega⟩,h.idle⟩
  have pop := adjust_step a q (-f)
  have next : Ready b := by
    refine ⟨⟨⟨⟨rfl,h.aligned,rfl,fit⟩,h.idle⟩,h.enabled,h.clear,rfl⟩,?_⟩
    have h' := h.link
    simp +ground [linkReadable,b,a,stored,adjusted,advance,Vector.getD,Vector.set!] at h' ⊢
    omega
  have ready : b.tcsReady.getD 5 0 ≤ b.wallClock := (stored_cell (s := s) (v := back) (by decide : 5 < 4096)).2
  have data : b.tcsMem.getD 5 0 = back := (stored_cell (s := s) (v := back) (by decide : 5 < 4096)).1
  have ret := ret_reg_step b next.toQuiet ready (by rw [data];exact cont)
  rw [data] at ret
  let v := jumpState b back.toNat
  have fetch : runImage im 3 s = some v := by
    rw [show 3 = 1+1+1 from rfl,runImage_add,runImage_add,
      fetchOne s a _ (code 0 (by simp [epilogWords])) h.bound copy,Option.bind_some,
      fetchOne a b _ (code 1 (by simp [epilogWords])) q.bound pop,Option.bind_some]
    exact fetchOne b v _ (code 2 (by simp [epilogWords])) next.bound ret
  have dead : Deadlines s v v.wallClock :=
    (Deadlines.write (s := s) (v := b) (x := a.wallClock+1+csrGap)
      (addr := stkAddr) rfl rfl (Nat.le_refl _)).trans (Deadlines.jump b back.toNat)
        (by change a.wallClock+1+csrGap ≤ a.wallClock+1+10; unfold csrGap; omega)
  refine ⟨v,⟨⟨3,fetch⟩,next.jump cont,rfl,Preserves.stored back slot (s := s),rfl,rfl,
    dead.later (Nat.le_add_right ..)⟩,rfl,?_,?_,?_,rfl,rfl,dead⟩
  · change s.stk + (-f).signExtend 32 = _
    rw [stack,signed_pop f small,BitVec.add_neg_eq_sub,BitVec.add_sub_cancel]
  · change a.wallClock+5 ≤ a.wallClock+1+10;omega
  · change a.wallClock+2 ≤ a.wallClock+1+10;omega

/-- An identity service consumes the live argument window in place and
returns in 20 ticks without disturbing either data or caller deadlines. -/
def Identity (im : Array Word) (fn : BitVec 20) (B : Type) [BoardIO B] :=
  ∀ s : State B, Ready s → s.pc+1 < ichCapacity →
    im[s.pc]? = some (encode (.clo ptrAddr fn .pause)) →
    ∃ u, Return im s u 20 ∧ u.ext.board = s.ext.board

theorem identity_leaf {fn : BitVec 20} (fit : fn.toNat < ichCapacity)
    (ret : im[fn.toNat]? = some (encode (.amk ptrAddr (.xp 2 0) (.csr lnkAddr) .pause))) :
    Identity im fn B := by
  intro s h cont word
  let a := jumpState s fn.toNat
  have d : Segment im a a 0 :=
    ⟨⟨0,rfl⟩,h.jump fit,rfl,rfl,.refl _,⟨rfl,fun _ => Nat.le_max_left ..⟩⟩
  exact d.returned h fit cont word ret

theorem Body.path {code} (d : Body s u code n)
    (encoded : EncodedAt im s.pc code) (plain : ∀ i ∈ code, i.pcIndependent = true) :
    Path im s u n w :=
  ⟨(d.segment encoded plain).run,d.next,d.clock,
    by intro i _;rw [d.held.values,d.held.ready];simp,d.held.sent,d.held.cursor,d.deadlines⟩

end RTMQ.Lowering.Call
