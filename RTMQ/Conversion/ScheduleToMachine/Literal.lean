import RTMQ.Conversion.ScheduleToMachine.Straight
import RTMQ.Machine.Words

/-! Shared literal setup for RWG and RSP. Derive instruction success
from the board operation at the issue clock and selector, including the
framing needed to compose setup with unrelated interleaved segments. -/
namespace RTMQ.Lowering.Straight
open RTMQ.Spec RTMQ.IR CoreDefs
variable {B : Type} [BoardIO B]

theorem below {a c : CsrAddr} (ge : 0x18 ≤ a) (lt : c < 0x18) : (a == c) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  exact Nat.not_lt_of_ge ge (h ▸ lt)

theorem device_class (s : State B) (a : CsrAddr) (ge : 0x18 ≤ a) :
    csrClass s a = BoardIO.kind s.ext.board a := by
  simp +ground (disch := decide) [csrClass,Peripherals.kind,below ge]
  split <;> simp_all
  · rename_i bad
    rcases bad with rfl|rfl|rfl|rfl <;> contradiction
  · rintro (rfl|rfl|rfl|rfl) <;> contradiction

def select (s : State B) (a : CsrAddr) (n : Reg) :=
  {s with
    gloStaged := none, chiStaged := none, cursor := s.cursor.set! a.toNat n,
    selectorReady := s.selectorReady.set! a.toNat (s.wallClock+1+subfileReadGap)}

theorem select_step (s : State B) (q : Quiet s) (a : CsrAddr) (n : Reg) (ge : 0x18 ≤ a)
    (kind : BoardIO.kind s.ext.board a = some .subfile) (sel : BoardIO.selector s.ext.board a = a) :
    stepInstr s (.sfs a (.direct n)) = some
      (finish s (select s a n) (.sfs a (.direct n)) false) := by
  rw [step_of_issue q.toIssueReady (u := select s a n) (j := false)]
  · exact settle_idle (finish s (select s a n) (.sfs a (.direct n)) false) q.idle _
  · simp (disch := decide) [issue,device_class s a ge,kind,Peripherals.selector,below ge,sel]
    rfl

def high (s : State B) (a : CsrAddr) (v : BitVec 12) :=
  {s with gloStaged := none,chiStaged := some (a,v), ext.board := BoardIO.stage s.ext.board s.cursor a v}

theorem high_step (s : State B) (q : Quiet s) (a : CsrAddr) (v : BitVec 12) (ge : 0x18 ≤ a)
    (kind : BoardIO.kind s.ext.board a = some k) (write : k ≠ .readOnly) :
    stepInstr s (.chi a v) = some (finish s (high s a v) (.chi a v) false) := by
  rw [step_of_issue q.toIssueReady (u := high s a v) (j := false)]
  · exact settle_idle (finish s (high s a v) (.chi a v) false) q.idle _
  · simp (disch := decide) [issue,device_class s a ge,kind,write,high,stageHigh,Peripherals.stage,below ge,show ¬ a < 22#8 from BitVec.not_lt.mpr (BitVec.le_trans (by decide : 22#8 ≤ 24#8) ge)]
    rfl


def written (s : State B) (a : CsrAddr) (k : CsrClass) (out : B) :=
  {s with
    gloStaged := none,chiStaged := none
    csrReady := s.csrReady.set! a.toNat (s.wallClock + 1 +
      if k == CsrClass.subfile then subfileReadGap else csrGap)
    ext.board := out}

def Put (s : State B) (a : CsrAddr) (m v : Word) (out : B) : Prop :=
  ∀ c : CoreState, c.cursor = s.cursor → c.wallClock = s.wallClock →
    BoardIO.put c s.ext.board a m v = some out

theorem put_step (s : State B) (a : CsrAddr) (k : CsrClass) (m v : Word)
    (ge : 0x18 ≤ a) (h : Put s a m v out) :
    commit {s with gloStaged := none,chiStaged := none} a m v k 0 = some (written s a k out) := by
  simp (disch := decide) [commit,Peripherals.put,cohPut,below ge,Option.bind_eq_some_iff]
  exact ⟨out,h _ rfl rfl,by simp [written]⟩

theorem literal (s : State B) (q : Quiet s) (a : CsrAddr) (lo : BitVec 20) (ge : 0x18 ≤ a)
    (kind : BoardIO.kind s.ext.board a = some k) (write : k ≠ .readOnly)
    (staged : s.chiStaged = some (a,hi) ∨ s.chiStaged = none ∧ hi = retainedHigh s a)
    (h : Put s a (-1) (hi ++ lo) out) :
    stepInstr s (.clo a lo .next) =
      some (finish s (written s a k out) (.clo a lo .next) false) := by
  rw [step_of_issue q.toIssueReady (u := written s a k out) (j := false)]
  · exact settle_idle (finish s (written s a k out) (.clo a lo .next) false) q.idle _
  · have base := put_step s a k _ _ ge h
    have ne : a ≠ 0#8 := by intro eq; rw [eq] at ge; contradiction
    rcases staged with st|⟨st,rfl⟩ <;>
      simp (disch := decide) [issue,st,writeCsr,device_class _ a ge,kind,write,below ge,ne] <;> erw [base] <;> rfl


structure Transfer (s u : State B) (xs : List Instr) (out : B) : Prop where
  steps : runBody s xs = some u
  ready : Ready u
  pc : u.pc = s.pc+xs.length
  clock : u.wallClock = s.wallClock+xs.length
  board : u.ext.board = out
  sent : u.ext.sent = s.ext.sent
  frame : Frame s u
  /-- Split AMK register pairs survive every chunk that does not load them. -/
  keep : ∀ i : Fin 4096, (∀ r l, Instr.glo r l ∈ xs → r.toNat ≠ i.val) →
    u.tcsMem[i] = s.tcsMem[i] ∧ u.tcsReady[i] = s.tcsReady[i]

theorem Transfer.append {s t u : State B} {xs ys out middle}
    (p : Transfer s t xs middle) (q : Transfer t u ys out) :
    Transfer s u (xs ++ ys) out := by
  refine ⟨?_,q.ready,by rw [q.pc,p.pc,List.length_append,Nat.add_assoc],
    by rw [q.clock,p.clock,List.length_append,Nat.add_assoc],q.board,
    q.sent.trans p.sent,p.frame.trans q.frame,?_⟩
  case refine_2 =>
    intro i safe
    obtain ⟨x,y⟩ := p.keep i (fun r l h => safe r l (List.mem_append_left _ h))
    obtain ⟨a,b⟩ := q.keep i (fun r l h => safe r l (List.mem_append_right _ h))
    exact ⟨a.trans x,b.trans y⟩
  have h := p.steps
  unfold runBody at h ⊢
  rw [List.foldlM_append,h]
  exact q.steps

theorem choose_exact (s : State B) (q : Ready s) (a : CsrAddr) (n : Reg) (ge : 0x18 ≤ a)
    (kind : BoardIO.kind s.ext.board a = some .subfile) (sel : BoardIO.selector s.ext.board a = a)
    (room : s.pc+1 < ichCapacity) :
    Transfer s
      (finish s (select s a n) (.sfs a (.direct n)) false)
      [.sfs a (.direct n)] s.ext.board := by
  refine ⟨?_,⟨⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,q.enabled,?_,rfl⟩,
    rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,fun _ _ => ⟨rfl,rfl⟩⟩
  · change (stepInstr s (.sfs a (.direct n))).bind some = _
    rw [select_step s q.toQuiet a n ge kind sel]
    rfl
  · simp [finish,select,q.clear]

theorem choose (s : State B) (q : Ready s) (a : CsrAddr) (n : Reg) (ge : 0x18 ≤ a)
    (kind : BoardIO.kind s.ext.board a = some .subfile) (sel : BoardIO.selector s.ext.board a = a)
    (room : s.pc+1 < ichCapacity) :
    ∃ u, Transfer s u [.sfs a (.direct n)] s.ext.board ∧
      u.cursor = s.cursor.set! a.toNat n :=
  ⟨_,choose_exact s q a n ge kind sel room,rfl⟩

theorem narrow_word (v : Word) (h : v >>> 20 = 0) : 0#12 ++ v.truncate 20 = v := by
  have eq := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at eq
  change v.toNat / 2^20 = 0 at eq
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append]
  change (0 ||| v.toNat % 2^20) = v.toNat
  rw [Nat.zero_or,Nat.mod_eq_of_lt (by omega)]

theorem wide_exact (s : State B) (q : Ready s) (a : CsrAddr) (v : Word) (ge : 0x18 ≤ a)
    (kind : BoardIO.kind s.ext.board a = some k) (write : k ≠ .readOnly)
    (after : BoardIO.kind (BoardIO.stage s.ext.board s.cursor a (v.extractLsb' 20 12)) a = some k)
    (put : ∀ c : CoreState, c.cursor = s.cursor → c.wallClock = s.wallClock+1 →
      BoardIO.put c (BoardIO.stage s.ext.board s.cursor a (v.extractLsb' 20 12)) a (-1) v = some out) (room : s.pc+2 < ichCapacity) :
    Transfer s
      (let hi := v.extractLsb' 20 12
      let lo := v.extractLsb' 0 20
      let t := finish s (high s a hi) (.chi a hi) false
      finish t (written t a k out) (.clo a lo .next) false)
      (writeWord a v) out := by
  let hi := v.extractLsb' 20 12
  let lo := v.extractLsb' 0 20
  let t := finish s (high s a hi) (.chi a hi) false
  have qt : Quiet t := ⟨⟨rfl,q.aligned,rfl,by change s.pc+1 < _;omega⟩,q.idle⟩
  have hv : hi ++ lo = v :=
    BitVec.extractLsb'_append_extractLsb' (w := 12) (len := 20) (x := v)
  have h : Put t a (-1) (hi ++ lo) out := by rw [hv]; exact put
  refine ⟨?_,⟨⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,q.enabled,?_,rfl⟩,
    rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,fun _ _ => ⟨rfl,rfl⟩⟩
  · change (stepInstr s (.chi a hi)).bind _ = _
    rw [high_step s q.toQuiet a hi ge kind write,Option.bind_some]
    change (stepInstr t (.clo a lo .next)).bind some = _
    rw [literal t qt a lo ge after write (.inl rfl) h]
    rfl
  · simp [finish,high,written,q.clear]

theorem wide (s : State B) (q : Ready s) (a : CsrAddr) (v : Word) (ge : 0x18 ≤ a)
    (kind : BoardIO.kind s.ext.board a = some k) (write : k ≠ .readOnly)
    (after : BoardIO.kind (BoardIO.stage s.ext.board s.cursor a (v.extractLsb' 20 12)) a = some k)
    (put : ∀ c : CoreState, c.cursor = s.cursor → c.wallClock = s.wallClock+1 →
      BoardIO.put c (BoardIO.stage s.ext.board s.cursor a (v.extractLsb' 20 12)) a (-1) v = some out) (room : s.pc+2 < ichCapacity) :
    ∃ u, Transfer s u (writeWord a v) out ∧ u.cursor = s.cursor :=
  ⟨_,wide_exact s q a v ge kind write after put room,rfl⟩

theorem narrow_exact (s : State B) (q : Ready s) (a : CsrAddr) (v : BitVec 20) (ge : 0x18 ≤ a)
    (kind : BoardIO.kind s.ext.board a = some k) (write : k ≠ .readOnly)
    (small : retainedHigh s a = 0) (put : Put s a (-1) (0#12 ++ v) out) (room : s.pc+1 < ichCapacity) :
    Transfer s
      (finish s (written s a k out) (.clo a v .next) false)
      [.clo a v .next] out := by
  refine ⟨?_,⟨⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,q.enabled,?_,rfl⟩,
    rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,fun _ _ => ⟨rfl,rfl⟩⟩
  · change (stepInstr s (.clo a v .next)).bind some = _
    rw [literal s q.toQuiet a v ge kind write (.inr ⟨q.clean,small.symm⟩) put]
    rfl
  · simp [finish,written,q.clear]

theorem narrow (s : State B) (q : Ready s) (a : CsrAddr) (v : BitVec 20) (ge : 0x18 ≤ a)
    (kind : BoardIO.kind s.ext.board a = some k) (write : k ≠ .readOnly)
    (small : retainedHigh s a = 0) (put : Put s a (-1) (0#12 ++ v) out) (room : s.pc+1 < ichCapacity) :
    ∃ u, Transfer s u [.clo a v .next] out ∧ u.cursor = s.cursor :=
  ⟨_,narrow_exact s q a v ge kind write small put room,rfl⟩

def scratchSet (s : State B) (r : Reg) (v : Word) (g : Option Reg) :=
  {s with
    gloStaged := g, tcsMem := s.tcsMem.set! r.toNat v
    tcsReady := s.tcsReady.set! r.toNat (s.wallClock+1+tcsGap)}

private theorem split (v : Word) :
    v.extractLsb' 20 12 ++ ((v.extractLsb' 0 20).signExtend 32).extractLsb' 0 20 = v := by
  suffices ∀ x : BitVec 20, (x.signExtend 32).extractLsb' 0 20 = x by
    rw [this]
    exact BitVec.extractLsb'_append_extractLsb' (w := 12) (len := 20) (x := v)
  intro x
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp [BitVec.getElem_signExtend,h,show i < 32 by omega]

def loaded (s : State B) (r : Reg) (v : Word) : State B :=
  let low := v.extractLsb' 0 20
  let high := v.extractLsb' 20 12
  let t := finish s (scratchSet s r (low.signExtend 32) (some r)) (.glo r low) false
  finish t (scratchSet t r v none) (.ghi r high) false

theorem glo_step (s : State B) (q : Quiet s) (r : Reg) (low : BitVec 20)
    (lo : 2 ≤ r.toNat) (hi : r.toNat < fixedGprLimit) :
    let a := scratchSet s r (low.signExtend 32) (some r)
    stepInstr s (.glo r low) = some (finish s a (.glo r low) false) := by
  intro a
  rw [step_of_issue q.toIssueReady (u := a) (j := false)]
  · exact settle_idle (finish s a (.glo r low) false) q.idle _
  · simp [issue,writeTcs,tcsIndex,lo,hi,guard]; rfl

/-- Preparation also runs with timer wake disabled. Neither half of a
GPR load needs a wake source. -/
theorem load_quiet (s : State B) (q : Quiet s) (r : Reg) (v : Word)
    (lo : 2 ≤ r.toNat) (hi : r.toNat < fixedGprLimit) (room : s.pc+2 < ichCapacity) :
    runBody s (loadWord r v) = some (loaded s r v) := by
  let low := v.extractLsb' 0 20
  let high := v.extractLsb' 20 12
  let a := scratchSet s r (low.signExtend 32) (some r)
  let t := finish s a (.glo r low) false
  let b := scratchSet t r v none
  let u := finish t b (.ghi r high) false
  have qt : Quiet t := ⟨⟨rfl,q.aligned,rfl,by change s.pc+1 < _;omega⟩,q.idle⟩
  have first : stepInstr s (.glo r low) = some t := glo_step s q r low lo hi
  have idx : r.toNat < 4096 := by change r.toNat < 32 at hi;omega
  have read : readTcs t.toCoreState r true = some (low.signExtend 32) := by
    have nz : r ≠ 0#8 := by intro e;subst r; contradiction
    have no : r ≠ 1#8 := by intro e;subst r; contradiction
    simp [readTcs,tcsIndex,hi,t,finish,a,scratchSet,nz,no,guard,Vector.getD,Vector.set!,idx]
  have last : stepInstr t (.ghi r high) = some u := by
    rw [step_of_issue qt.toIssueReady (u := b) (j := false)]
    · exact settle_idle u q.idle _
    · have val : high ++ (low.signExtend 32).extractLsb' 0 20 = v := split v
      simp [issue,read,writeTcs,tcsIndex,lo,hi,guard,val]
      rfl
  change (stepInstr s (.glo r low)).bind (fun x => (stepInstr x (.ghi r high)).bind some) = _
  rw [first,Option.bind_some,last];rfl

end RTMQ.Lowering.Straight
