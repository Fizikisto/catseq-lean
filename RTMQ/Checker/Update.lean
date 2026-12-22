import RTMQ.Checker.Call
import RTMQ.Conversion.BoardToSchedule.RwgCommit

namespace RTMQ.Lowering.Call.Update
open RTMQ.Spec RTMQ.IR CoreDefs Straight Rwg
variable {caps : RwgCaps} {s u v : Machine caps}

/-- A subfile SELECT may move the bank cursor. Only the selected file can
change, and LNK remains readable throughout the register-only prefix. -/
private def Bound (x y : Vector Nat 256) (t : Nat) :=
  y.getD 1 0 = x.getD 1 0 ∧ ∀ j, y.getD j 0 ≤ max (x.getD j 0) t

private theorem Bound.set {x : Vector Nat 256} {j : Nat} (lt : j < 256) (apart : j ≠ 1)
    {d t : Nat} (le : d ≤ t) : Bound x (x.set! j d) t := by
  simp [Bound,Vector.getD,Vector.set!,Array.setIfInBounds,lt,Array.getElem?_set,apart]
  intro i;split <;> simp_all <;> omega

private theorem Bound.trans {x y z} {a b}
    (p : Bound x y a) (q : Bound y z b) (ab : a ≤ b) : Bound x z b :=
  ⟨q.1.trans p.1,fun j => by have := p.2 j;have := q.2 j;omega⟩

private structure Prefix (s u : Machine caps) (xs : List Instr) (board : RwgState caps) : Prop
    extends Transfer s u xs board where
  saved : u.stkWriteReadyAt = s.stkWriteReadyAt
  selection : u.cursor = s.cursor.set! fteAddr.toNat 0
  csr : Bound s.csrReady u.csrReady (u.wallClock+subfileReadGap)
  sel : Bound s.selectorReady u.selectorReady (u.wallClock+subfileReadGap)

private theorem Prefix.next {code board} (p : Prefix s u code board) (h : Ready s) : Ready u := by
  refine ⟨p.ready,?_⟩
  have k := h.link
  change max (s.selectorReady.getD 1 0) (s.csrReady.getD 1 0) ≤ s.wallClock at k
  change max (u.selectorReady.getD 1 0) (u.csrReady.getD 1 0) ≤ u.wallClock
  rw [p.csr.1,p.sel.1,p.clock]
  omega


private theorem Prefix.append {a b x y} (p : Prefix s u a x) (q : Prefix u v b y) :
    Prefix s v (a++b) y := by
  have le : u.wallClock+subfileReadGap ≤ v.wallClock+subfileReadGap := by rw [q.clock];omega
  refine ⟨p.toTransfer.append q.toTransfer,q.saved.trans p.saved,?_,p.csr.trans q.csr le,p.sel.trans q.sel le⟩
  rw [q.selection,p.selection]
  simp [Vector.set!]

def low (i : Fin 11) (v : BitVec 20) : ToneRow := ⟨0,i,0#12 ++ v,true⟩
def pair (i : Fin 11) (v : BitVec 20) :=
  [Rwg.select 0,Instr.clo (addr i) v .next]

private theorem low_ready (q : Straight.Ready s) (i : Fin 11) (v : BitVec 20)
    (legal : Legal caps (low i v)) (short : i = 0 ∨ i = 7) (early : s.ext.board.portReady[0] ≤ s.wallClock+1)
    (room : s.pc+2 < ichCapacity) :
    ∃ u, Prefix s u (pair i v) (setRow s.ext.board (low i v)) := by
  let t := finish s (Straight.select s fteAddr 0) (Rwg.select 0) false
  have a : Transfer s t [Rwg.select 0] s.ext.board :=
    choose_exact s q fteAddr 0 (by decide) rfl rfl (by omega)
  have put : Put t (addr i) (-1) (0#12 ++ v) (setRow s.ext.board (low i v)) := by
    intro c cursor time
    refine write_ready _ c (low i v) legal ?_ ?_
    · unfold bank
      rw [cursor]
      simp +ground [t,finish,Straight.select,low,Vector.getD,Vector.set!]
    · rw [time]
      rw [a.board,a.clock]; simpa [low,Vector.getD] using early
  have ge : 0x18 ≤ addr i := (by decide : ∀ j : Fin 11, 0x18 ≤ addr j) i
  have kind : BoardIO.kind t.ext.board (addr i) = some .subfile :=
    (by decide : ∀ j : Fin 11, BoardIO.kind ({} : RwgState .f1) (addr j) = some .subfile) i
  have b := narrow_exact t a.ready _ _ ge kind (by decide) (by rcases short with rfl|rfl <;> rfl) put room
  refine ⟨_,a.append b,rfl,rfl,?_,?_⟩
  · exact Bound.set (j := (addr i).toNat) (BitVec.isLt _) (by have := show 24 ≤ (addr i).toNat from ge;omega)
      (Nat.le_refl _)
  · exact Bound.set (j := fteAddr.toNat) (by decide) (by decide)
      (show s.wallClock+1+5 ≤ s.wallClock+1+1+5 by omega)


private theorem Prefix.write {xs ys board out} (p : Prefix s u xs board)
    (q : Transfer u v ys out) (saved : v.stkWriteReadyAt = u.stkWriteReadyAt)
    (cur : v.cursor = u.cursor) (selector : v.selectorReady = u.selectorReady)
    (csr : Bound u.csrReady v.csrReady (v.wallClock+subfileReadGap)) :
    Prefix s v (xs++ys) out := by
  have le : u.wallClock+subfileReadGap ≤ v.wallClock+subfileReadGap := by rw [q.clock];omega
  refine ⟨p.toTransfer.append q,saved.trans p.saved,cur.trans p.selection,p.csr.trans csr le,?_⟩
  rw [selector]
  exact ⟨p.sel.1,fun i => by have := p.sel.2 i;omega⟩

def highRow (i : Fin 11) (w : Word) : ToneRow := ⟨0,i,w,false⟩

private theorem Prefix.wide {xs board} (p : Prefix s u xs board) (i : Fin 11) (w : Word)
    (legal : Legal caps (highRow i w)) (early : board.portReady[0] ≤ u.wallClock)
    (room : u.pc+2 < ichCapacity) :
    ∃ v, Prefix s v (xs ++ writeWord (addr i) w) (setRow board (highRow i w)) := by
  have ge : 0x18 ≤ addr i := (by decide : ∀ j : Fin 11, 0x18 ≤ addr j) i
  have kind : BoardIO.kind u.ext.board (addr i) = some .subfile :=
    (by decide : ∀ j : Fin 11, BoardIO.kind ({} : RwgState .f1) (addr j) = some .subfile) i
  have sel : Selected u 0 := by
    unfold Selected bank
    rw [p.selection]
    simp +ground [Vector.set!,Vector.getD]
  have a := wide_exact u p.ready _ w ge kind (by decide) (out := setRow board (highRow i w))
    (by exact kind) (by
      intro c cursor time
      rw [← p.board]
      apply write_staged u c (highRow i w) legal sel cursor
      rw [p.board,time]
      simpa [Vector.getD,highRow] using Nat.le.step early) room
  refine ⟨_,p.write a rfl rfl rfl ?_⟩
  exact Bound.set (j := (addr i).toNat) (BitVec.isLt _) (by have := show 24 ≤ (addr i).toNat from ge;omega)
    (Nat.le_refl _)

def strobe := Instr.amk sbgAddr (.xp 1 0) (.imm 1) .next

private theorem Prefix.fire {xs board} (p : Prefix s u xs board)
    (ok : MayStrobe board u.wallClock 1 0 0 0) (room : u.pc+1 < ichCapacity) :
    ∃ v, Prefix s v (xs ++ [strobe]) (sample board u.wallClock 1 0 0 0) := by
  have put : Put u sbgAddr 1 (masked (u.ext.board.marks <<< 16) 1 1) (sample board u.wallClock 1 0 0 0) := by
    intro c _ time
    rw [p.board,← time]
    rw [← time] at ok
    have z := sample_put board c ok
    rw [show sbgBits 1 0 0 = 1 by decide] at z
    exact z
  have a := amk_step_exact u p.ready 1 1 (by decide) put (a := .xp 1 0) (b := .imm 1) rfl rfl room
  refine ⟨_,p.write a rfl rfl rfl ?_⟩
  exact Bound.set (j := sbgAddr.toNat) (by decide) (by decide)
    (show u.wallClock+1+3 ≤ u.wallClock+1+5 by omega)

/-- Full static lane-zero image. The two narrow values include bank
selection. FT0 and both load-control rows are wide literals. -/
structure Static where
  phase : BitVec 20
  amp : BitVec 20
  fte : Word
  ft0 : Word
  ape : Word

def stage (x : RwgState caps) (g : Static) :=
  setRow (setRow (setRow (setRow (setRow x (low 0 g.phase)) (low 7 g.amp))
    (highRow 1 g.fte)) (highRow 2 g.ft0)) (highRow 6 g.ape)

def code (g : Static) :=
  pair 0 g.phase ++ pair 7 g.amp ++ writeWord (addr 1) g.fte ++
    writeWord (addr 2) g.ft0 ++ writeWord (addr 6) g.ape ++ [strobe]

structure Valid (caps : RwgCaps) (g : Static) : Prop where
  phase : Legal caps (low 0 g.phase)
  amplitude : Legal caps (low 7 g.amp)
  fte : Legal caps (highRow 1 g.fte)
  ft0 : Legal caps (highRow 2 g.ft0)
  ape : Legal caps (highRow 6 g.ape)

variable {g : Static}

private theorem execute (q : Straight.Ready s) (legal : Valid caps g)
    (early : s.ext.board.portReady[0] ≤ s.wallClock+1)
    (ok : MayStrobe (stage s.ext.board g) (s.wallClock+10) 1 0 0 0)
    (room : s.pc+11 < ichCapacity) :
    ∃ u, Prefix s u (code g) (sample (stage s.ext.board g) (s.wallClock+10) 1 0 0 0) := by
  obtain ⟨a,p⟩ := low_ready q _ _ legal.phase (by decide) early (by omega)
  have pa : a.pc = s.pc+2 := p.pc
  have ta : a.wallClock = s.wallClock+2 := p.clock
  obtain ⟨b,h⟩ := low_ready p.ready _ _ legal.amplitude (by decide)
    (by rw [p.board,ta];exact Nat.le_trans early (by omega)) (by omega)
  have pb : b.pc = a.pc+2 := h.pc
  have tb : b.wallClock = a.wallClock+2 := h.clock
  rw [p.board] at h
  obtain ⟨c,j⟩ := (p.append h).wide _ _ legal.fte (Nat.le_trans early (by omega)) (by omega)
  have pc : c.pc = s.pc+6 := j.pc
  have tc : c.wallClock = s.wallClock+6 := j.clock
  obtain ⟨d,k⟩ := j.wide _ _ legal.ft0 (Nat.le_trans early (by omega)) (by omega)
  have pd : d.pc = s.pc+8 := k.pc
  have td : d.wallClock = s.wallClock+8 := k.clock
  obtain ⟨e,l⟩ := k.wide _ _ legal.ape (Nat.le_trans early (by omega)) (by omega)
  have pe : e.pc = s.pc+10 := l.pc
  have te : e.wallClock = s.wallClock+10 := l.clock
  rw [← te]
  exact l.fire (te.symm ▸ ok) (by omega)


private theorem Prefix.registers (p : Prefix s u (code g) board) :
    u.tcsMem = s.tcsMem ∧ u.tcsReady = s.tcsReady := by
  have same (i : Fin 4096) := p.keep i (by
    intro r l h
    simp [code,pair,Rwg.select,writeWord,strobe] at h)
  exact ⟨Vector.ext fun j hj => (same ⟨j,hj⟩).1,Vector.ext fun j hj => (same ⟨j,hj⟩).2⟩

/-- Includes the precise architectural clobber of the FTE cursor, all TCS
deadlines and an upper bound on CSR and selector hazards at the continuation. -/
structure Post (s v : Machine caps) (g : Static) : Prop where
  next : Ready v
  pc : v.pc = s.pc+1
  time : v.wallClock = s.wallClock+44
  output : v.ext.board = sample (stage s.ext.board g) (s.wallClock+20) 1 0 0 0
  frame : ∀ width, CallerFrame s.stk.toNat width s v
  kernel : kernelValues v = kernelValues s
  stack : v.stk = s.stk
  read : v.stkReadReadyAt = s.stkReadReadyAt
  write : v.stkWriteReadyAt = s.stkWriteReadyAt
  mem : v.tcsMem = s.tcsMem
  ready : v.tcsReady = s.tcsReady
  cursor : v.cursor = s.cursor.set! fteAddr.toNat 0
  sent : v.ext.sent = s.ext.sent
  csr : ∀ j, v.csrReady.getD j 0 ≤ max (s.csrReady.getD j 0) v.wallClock
  sel : ∀ j, v.selectorReady.getD j 0 ≤ max (s.selectorReady.getD j 0) v.wallClock

structure Admissible (s : Machine caps) : Prop where
  ready : Ready s
  cont : s.pc+1 < ichCapacity
  tone : s.ext.board.portReady[0] ≤ s.wallClock+11
  pulse : MayStrobe s.ext.board (s.wallClock+20) 1 0 0 0

theorem Post.window (h : Post s v g) (ok : Admissible s) (i : Fin 4) :
    let release := if i = 0 then s.wallClock+20+14 else 0
    v.ext.board.strobeReady[i] = max s.ext.board.strobeReady[i] release ∧
    v.ext.board.portReady[i] = max s.ext.board.portReady[i] release := by
  have st := ok.pulse.elapsed (0 : Fin 4) (by decide)
  change s.ext.board.strobeReady[0] ≤ s.wallClock+20 at st
  have data := ok.tone
  rw [h.output]
  by_cases eq : i = 0
  · subst i
    change s.wallClock+20+14 = max s.ext.board.strobeReady[0] (s.wallClock+20+14) ∧ s.wallClock+20+14 = max s.ext.board.portReady[0] (s.wallClock+20+14)
    omega
  · simp [sample,stage,setRow,eq]

def Installed (caps : RwgCaps) (im : Array Word) (fn : BitVec 20) (g : Static) :=
  ∀ s : Machine caps, Admissible s →
    im[s.pc]? = some (encode (.clo ptrAddr fn .pause)) →
    ∃ v, runImage im 16 s = some v ∧ Post s v g


private theorem released {dest : Nat} {z : Machine caps} {board}
    (p : Prefix (jumpState s dest) u (code g) board)
    (d : Delay u z (timerWords 0 12) 13) :
    (∀ j, (jumpState z z.lnk.toNat).csrReady.getD j 0 ≤
      max (s.csrReady.getD j 0) (z.wallClock+10)) ∧
    (∀ j, z.selectorReady.getD j 0 ≤ max (s.selectorReady.getD j 0) (z.wallClock+10)) := by
  have time : u.wallClock = s.wallClock+10+11 := p.clock
  have spent := d.time
  constructor
  · intro j
    have a := (Deadlines.jump s dest).csr j
    have b := p.csr.2 j
    have c := d.deadlines.csr j
    have e := (Deadlines.jump z z.lnk.toNat).csr j
    unfold csrGap at c
    unfold subfileReadGap at b
    omega
  · intro j
    rw [d.deadlines.selector]
    have e : u.selectorReady.getD j 0 ≤ max (s.selectorReady.getD j 0) (u.wallClock+5) := p.sel.2 j
    omega

variable {fn : BitVec 20} {im : Array Word}

private theorem post_call {z : Machine caps}
    (h : Admissible s)
    (p : Prefix (jumpState s fn.toNat) u (code g)
      (sample (stage s.ext.board g) (s.wallClock+20) 1 0 0 0))
    (d : Delay u z (timerWords 0 12) 13) :
    Post s (jumpState z z.lnk.toNat) g := by
  have lnk : z.lnk.toNat = s.pc+1 := by
    rw [d.link,p.frame.link]
    change (BitVec.ofNat 32 (s.pc+1)).toNat = _
    have := h.cont
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    change s.pc+1 < 131072 at this
    omega
  have time : u.wallClock = s.wallClock+10+11 := p.clock
  have eq : z.tcsMem = s.tcsMem := d.held.values.trans p.registers.1
  have rd : z.tcsReady = s.tcsReady := d.held.ready.trans p.registers.2
  exact ⟨d.next.jump (lnk.symm ▸ h.cont),lnk,by
      change z.wallClock+10 = _
      rw [d.time,time],
    d.board.trans p.board,fun _ _ _ _ => by
      simp only [jumpState,eq,rd,and_self],
    by simp only [kernelValues,jumpState,eq,rd],
    d.held.stack.trans p.frame.stack,d.held.read.trans p.frame.switched,
    d.held.write.trans p.saved,eq,rd,d.held.cursor.trans p.selection,d.held.sent.trans p.sent,
    (released p d).1,(released p d).2⟩

private theorem unchanged {b : RwgState caps} {t} (ok : MayStrobe b t 1 0 0 0) (r : ToneRow) :
    MayStrobe (setRow b r) t 1 0 0 0 :=
  ⟨ok.small,ok.owned,ok.unused,ok.outputs,ok.distinct,ok.elapsed⟩

private theorem start (valid : Valid caps g) (h : Admissible s)
    (room : fn.toNat+14 < ichCapacity) :
    ∃ u z, Prefix (jumpState s fn.toNat) u (code g)
      (sample (stage s.ext.board g) (s.wallClock+20) 1 0 0 0) ∧
        Delay u z (timerWords 0 12) 13 := by
  have target : fn.toNat < ichCapacity := by omega
  have q := h.ready.jump target
  have pulse : MayStrobe (stage s.ext.board g) (s.wallClock+20) 1 0 0 0 :=
    unchanged (unchanged (unchanged (unchanged (unchanged h.pulse _) _) _) _) _
  obtain ⟨u,p⟩ := execute q.toReady valid h.tone pulse (show fn.toNat+11 < ichCapacity by omega)
  have pc : u.pc = fn.toNat+11 := p.pc
  obtain ⟨z,d⟩ := (p.next q).timer (hi := 0) (lo := 12) (by decide)
    (by change u.pc+3 < ichCapacity;omega)
  exact ⟨u,z,p,d⟩

theorem refines {body : IsoBody (.rwg caps)} (valid : Valid caps g)
    (leaf : body.frame = none) (profile : body.words = code g ++ timerWords 0 12)
    (duration : body.cycles = 24)
    (room : fn.toNat+14 < ichCapacity)
    (placed : EncodedAt im fn.toNat (body.prefixWords ++ [body.retWord])) :
    Installed caps im fn g := by
  intro s h fetch
  have target : fn.toNat < ichCapacity := by omega
  obtain ⟨u,z,p,d⟩ := start valid h room
  have post := post_call h p d
  have high : highForPtr s = 0 := by simp [highForPtr,h.ready.clean]
  have static : ∀ i ∈ body.prefixWords, i.pcIndependent = true := by
    simp [IsoBody.prefixWords,leaf,profile,code,pair,Rwg.select,strobe,writeWord,
      timerWords,Instr.pcIndependent,Instr.nop,addr,pofAddr,ptrAddr,timAddr,sbgAddr]
    decide
  have count : body.prefixWords.length = 14 := by rw [IsoBody.prefixWords,leaf,profile];rfl
  let cert : IsoExecution body s fn 0 (fun _ _ => True) :=
    ⟨jumpState z z.lnk.toNat,by
      rw [call_step s fn h.ready.toQuiet high target,Option.bind_some,IsoBody.prefixWords,leaf]
      change List.foldlM _ _ (body.words ++ [body.retWord]) = _
      rw [profile,List.foldlM_append,List.foldlM_append]
      change ((runBody _ (code g)).bind fun x => runBody x (timerWords 0 12)).bind
        (fun t => (stepInstr t body.retWord).bind some) = _
      rw [p.steps,Option.bind_some,d.run,Option.bind_some]
      simp only [IsoBody.retWord,leaf,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      have ok : z.lnk.toNat < ichCapacity := by
        have pcEq : z.lnk.toNat = s.pc+1 := post.pc
        exact pcEq.symm ▸ h.cont
      rw [ret_link_step z d.next.toQuiet d.next.link ok];rfl,
    post.pc,post.stack,by rw [post.time,IsoBody.overhead,leaf,duration];rfl,
    post.frame 0,post.kernel,trivial⟩
  have run := (callIso_roundtrip_sound s body cert h.ready.toQuiet high target fetch placed static
    (by rw [count];exact room)).1
  rw [count] at run
  exact ⟨_,run,post⟩

end RTMQ.Lowering.Call.Update
