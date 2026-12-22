import RTMQ.Machine.SpecLemmas

namespace RTMQ.Lowering
open RTMQ.Spec

abbrev BlockId := Nat

inductive RelocTerm where
  | fallthrough (next : BlockId)
  | jumpRel (target : BlockId)
  | indexedAbs (index : Reg) (table : BlockId) (count : Nat)
  | jumpAbs (target : BlockId)
  | branchRel (cond : Reg) (tBlk fBlk : BlockId)
  | constBranch (cond : Reg) (tBlk fBlk : BlockId)
  /-- Coherent feedback only. GPR 28 is dead after the predicate is formed. -/
  | wideBranch (cond : Reg) (tBlk fBlk : BlockId) (balanced : Bool)
  | call (fnEntry retBlk : BlockId)
  | retLnk
  | retReg (r : Reg)
  /-- Both words are indivisible. A prepared wait resumes locally and
      requires a register timing witness rather than a fixed branch cost. -/
  | preparedWait (source : Reg) (next : BlockId)
  | barrierHold (wakeNext : BlockId)
  | haltHold
  deriving DecidableEq

/-- A true mask skips exactly one block. The following block owns the
false transfer. Constant-time mode balances the test itself. -/
def RelocTerm.skipIf (flag : Reg) (site : Nat) (balanced := false) : RelocTerm :=
  if balanced then .constBranch flag (site+2) (site+1)
  else .branchRel flag (site+2) (site+1)

def RelocTerm.wordCount : RelocTerm → Nat
  | .fallthrough _ => 0
  | .preparedWait .. => 2
  | .indexedAbs .. => 5
  | .constBranch .. => 4
  | .wideBranch _ _ _ balanced => if balanced then 6 else 3
  | _ => 1

structure LinkBlock where
  body : List Instr
  term : RelocTerm

def LinkBlock.wordCount (b : LinkBlock) := b.body.length + b.term.wordCount

structure SymTab where
  entryPc : Array Nat
  totalWords : Nat

def layout (pc : Nat) : List LinkBlock → List Nat × Nat
  | [] => ([],pc)
  | b :: bs =>
    let tail := layout (pc+b.wordCount) bs
    (pc :: tail.1,tail.2)

def buildSymTab (blocks : Array LinkBlock) : SymTab :=
  let (entries,total) := layout 0 blocks.toList
  ⟨entries.toArray,total⟩

/-- Layout depends only on the word counts, including zero-word edges. -/
theorem buildSymTab_congr (as bs : Array LinkBlock)
    (same : as.toList.map LinkBlock.wordCount = bs.toList.map LinkBlock.wordCount) :
    buildSymTab as = buildSymTab bs := by
  have aux : ∀ (xs ys : List LinkBlock) (pc : Nat),
      xs.map LinkBlock.wordCount = ys.map LinkBlock.wordCount → layout pc xs = layout pc ys := by
    intro xs
    induction xs with
    | nil => intro ys pc h; cases ys <;> simp_all [layout]
    | cons x xs ih =>
      intro ys pc h
      cases ys with
      | nil => simp at h
      | cons y ys =>
        obtain ⟨hw,ht⟩ := List.cons.inj h
        simp only [layout,hw,ih ys (pc+y.wordCount) ht]
  unfold buildSymTab
  rw [aux _ _ 0 same]

def targetPc (sym : SymTab) (b : BlockId) : Option Nat := do
  let dest ← sym.entryPc[b]?
  guard (dest < sym.totalWords && dest < ichCapacity)
  return dest

def relative (sym : SymTab) (pc b : Nat) : Option (BitVec 8) := do
  let dest ← targetPc sym b
  let delta := (dest : Int) - pc
  guard (-128 ≤ delta && delta ≤ 127)
  return BitVec.ofInt 8 delta

def absolute (sym : SymTab) (b : Nat) : Option Instr := do
  let dest ← targetPc sym b
  guard (dest < 2^20)
  return .clo ptrAddr (BitVec.ofNat 20 dest) .pause

def adjacent (sym : SymTab) (b pc : Nat) : Option Unit := do
  guard ((← targetPc sym b) = pc)

/-- The displacement is relative to the AMK after GLO and its interlock.
    The entire ICH fits in a signed 20-bit displacement. -/
def wideOffset (sym : SymTab) (pc b : Nat) : Option (BitVec 20) := do
  let dest ← targetPc sym b
  guard (pc + 2 < ichCapacity)
  return BitVec.ofInt 20 ((dest : Int) - (pc+2 : Nat))

def wideTest (cond : Reg) := predicateWord cond (.reg 28)

def resolveSized (sym : SymTab) (pc : Nat) (term : RelocTerm) :
    Option {words : List Instr // words.length = term.wordCount} :=
  match term with
  | .fallthrough b => do
    adjacent sym b pc
    return ⟨[],rfl⟩
  | .jumpRel b => do return ⟨[.amk ptrAddr numericAdd (.imm (← relative sym pc b)) .pause],rfl⟩
  | .indexedAbs index table count => do
    let base ← targetPc sym table
    guard (count > 0 && count ≤ sym.entryPc.size - table && index.toNat ≥ 32)
    guard (base + count ≤ sym.totalWords && base + count ≤ ichCapacity)
    guard (sym.entryPc[table+count]?.getD sym.totalWords == base+count)
    guard ((List.range count).all fun i => sym.entryPc[table+i]? == some (base+i))
    -- All positive ICH addresses fit even the signed GLO range. A cell
    -- is one absolute instruction, so the opcode is already a word offset.
    return ⟨[.glo 28 (BitVec.ofNat 20 base), .nop .next,
      .alu .add 29 (.reg index) (.reg 28), .nop .next,
      .amk ptrAddr numericAssign (.reg 29) .pause], rfl⟩
  | .jumpAbs b => do return ⟨[← absolute sym b],rfl⟩
  | .branchRel cond t f => do
    adjacent sym f (pc+1)
    return ⟨[.amk ptrAddr (.reg cond) (.imm (← relative sym pc t)) .pause],rfl⟩
  | .constBranch cond t f => do
    adjacent sym f (pc+4)
    return ⟨[.amk ptrAddr (.reg cond) (.imm (← relative sym pc t)) .pause,
      .nop .next, .nop .next, .nop .next],rfl⟩
  | .wideBranch cond t f balanced => do
    guard (cond != 28)
    adjacent sym f (pc + if balanced then 6 else 3)
    let off ← wideOffset sym pc t
    if h : balanced then
      return ⟨[.glo 28 off,.nop .next,wideTest cond,.nop .next,.nop .next,.nop .next],by simp [RelocTerm.wordCount,h]⟩
    else
      return ⟨[.glo 28 off,.nop .next,wideTest cond],by simp [RelocTerm.wordCount,h]⟩
  | .call fn ret => do
    adjacent sym ret (pc+1)
    return ⟨[← absolute sym fn],rfl⟩
  | .retLnk => do return ⟨[.amk ptrAddr numericAssign (.csr lnkAddr) .pause],rfl⟩
  | .retReg r => do
    guard (2 ≤ r.toNat && r.toNat < fixedGprLimit)
    return ⟨[.amk ptrAddr numericAssign (.reg r) .pause],rfl⟩
  | .preparedWait r b => do
    adjacent sym b (pc+2)
    return ⟨[timerLoadReg r,timerHold],rfl⟩
  | .barrierHold b => do
    adjacent sym b (pc+1)
    return ⟨[.nop .hold],rfl⟩
  | .haltHold => do return ⟨[.nop .hold],rfl⟩

def resolveTerm (sym : SymTab) (pc : Nat) (term : RelocTerm) :=
  (resolveSized sym pc term).map Subtype.val

theorem resolveTerm_length (h : resolveTerm sym pc term = some words) :
    words.length = term.wordCount := by
  unfold resolveTerm at h
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact v.property

/-- Emit at the resolved addresses used by both single images and indexed layouts. -/
def linkerEmit (sym : SymTab) (pc : Nat) : List LinkBlock → Option (List Word)
  | [] => some []
  | b :: bs => do
    guard (bodyAllowed b.body)
    let tail ← resolveTerm sym (pc+b.body.length) b.term
    let rest ← linkerEmit sym (pc+b.wordCount) bs
    return (b.body ++ tail).map encode ++ rest

def linkProgram (blocks : Array LinkBlock) : Option (SymTab × Array Word) := do
  let sym := buildSymTab blocks
  guard (0 < sym.totalWords && sym.totalWords ≤ ichCapacity)
  return (sym,(← linkerEmit sym 0 blocks.toList).toArray)

/-- A straight-line image has no address-dependent tail. This characterizes
the entire linked array, including the final hold. -/
theorem linkProgram_halt {body : List Instr}
    (linked : linkProgram #[⟨body, .haltHold⟩] = some (sym, im)) :
    im = ((body ++ [Instr.nop .hold]).map encode).toArray := by
  unfold linkProgram at linked
  obtain ⟨_, _, linked⟩ := Option.bind_eq_some_iff.mp linked
  obtain ⟨ws, emitted, linked⟩ := Option.bind_eq_some_iff.mp linked
  change linkerEmit _ _ [_] = _ at emitted
  rw [linkerEmit] at emitted
  obtain ⟨_, _, emitted⟩ := Option.bind_eq_some_iff.mp emitted
  change some (((body ++ [Instr.nop .hold]).map encode) ++ []) = some ws at emitted
  cases linked
  simp [← Option.some.inj emitted]

theorem linkerEmit_at (sym : SymTab) (bs : List LinkBlock) (pc : Nat) (ws : List Word)
    (h : linkerEmit sym pc bs = some ws) (j : Nat) (b : LinkBlock) (hb : bs[j]? = some b) :
    ∃ offset tail, (layout pc bs).1[j]? = some (pc + offset) ∧
      resolveTerm sym (pc+offset+b.body.length) b.term = some tail ∧
      b.body.all Instr.pcIndependent = true ∧
      offset + b.wordCount ≤ ws.length ∧
      ws.extract offset (offset+b.wordCount) = (b.body++tail).map encode := by
  induction bs generalizing pc ws j with
  | nil => simp at hb
  | cons a bs ih =>
    unfold linkerEmit at h
    obtain ⟨_,hg,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have len : ((a.body++tail).map encode).length = a.wordCount := by
      simp [LinkBlock.wordCount, resolveTerm_length ht]
    cases j with
    | zero =>
      simp at hb; subst b
      have hg' : bodyAllowed a.body := by
        apply Classical.byContradiction; intro e
        simp [guard,e] at hg
      refine ⟨0,tail,rfl,ht,body_independent hg',?_,?_⟩
      · simp only [Nat.zero_add,List.length_append,len]; omega
      · simpa only [List.extract,Nat.zero_add,Nat.sub_zero,List.drop_zero,← len] using (List.take_left (l₁ := (a.body++tail).map encode) (l₂ := rest))
    | succ j =>
      obtain ⟨off,t,he,ht',ok,bound,code⟩ := ih _ _ hr j hb
      refine ⟨a.wordCount+off,t,?_,?_,ok,?_,?_⟩
      · simpa [layout,Nat.add_assoc] using he
      · simpa [Nat.add_assoc] using ht'
      · simp only [List.length_append,len]; omega
      · simp only [List.extract,Nat.add_sub_cancel_left,List.drop_append,len,
          List.drop_eq_nil_of_le (show ((a.body++tail).map encode).length ≤ a.wordCount+off by omega),
          List.nil_append] at ⊢
        simpa only [List.extract,Nat.add_sub_cancel_left] using code

theorem linkerEmit_length (sym : SymTab) (bs : List LinkBlock) (pc : Nat) (ws : List Word)
    (h : linkerEmit sym pc bs = some ws) : pc + ws.length = (layout pc bs).2 := by
  induction bs generalizing pc ws with
  | nil => cases h; rfl
  | cons b bs ih =>
    unfold linkerEmit at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hr, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simpa [layout,List.length_append,LinkBlock.wordCount,resolveTerm_length ht,Nat.add_assoc]
      using ih _ _ hr

theorem linkProgram_capacity {blocks : Array LinkBlock} {sym im}
    (linked : linkProgram blocks = some (sym,im)) : im.size ≤ ichCapacity := by
  unfold linkProgram at linked
  obtain ⟨_,hg,linked⟩ := Option.bind_eq_some_iff.mp linked
  obtain ⟨ws,hw,linked⟩ := Option.bind_eq_some_iff.mp linked
  cases linked
  have cap : (buildSymTab blocks).totalWords ≤ ichCapacity := by
    apply Classical.byContradiction; intro e
    simp [guard,e] at hg
  change (layout 0 blocks.toList).2 ≤ ichCapacity at cap
  rw [← linkerEmit_length _ _ _ _ hw,Nat.zero_add] at cap
  simpa using cap

structure BlockPlacement (im : Array Word) (sym : SymTab) (b : LinkBlock) (id : BlockId) where
  pc : Nat
  tail : List Instr
  entry : sym.entryPc[id]? = some pc
  resolved : resolveTerm sym (pc+b.body.length) b.term = some tail
  independent : b.body.all Instr.pcIndependent
  bound : pc + b.wordCount ≤ ichCapacity
  slice : im.extract pc (pc+b.wordCount) = ((b.body++tail).map encode).toArray

theorem linkProgram_slice {id : BlockId} (linked : linkProgram blocks = some (sym,im))
    (hb : blocks[id]? = some b) : Nonempty (BlockPlacement im sym b id) := by
  unfold linkProgram at linked
  obtain ⟨_,hg,linked⟩ := Option.bind_eq_some_iff.mp linked
  obtain ⟨ws,hw,linked⟩ := Option.bind_eq_some_iff.mp linked
  cases linked
  obtain ⟨off,tail,he,ht,ok,bound,code⟩ := linkerEmit_at _ _ 0 _ hw id b (by simpa using hb)
  have len := linkerEmit_length _ _ _ _ hw
  have cap : (buildSymTab blocks).totalWords ≤ ichCapacity := by
    apply Classical.byContradiction; intro e
    simp [guard,e] at hg
  change (layout 0 blocks.toList).2 ≤ ichCapacity at cap
  refine ⟨⟨off,tail,?_,by simpa using ht,ok,by omega,?_⟩⟩
  · simpa [buildSymTab] using he
  · apply Array.toList_inj.mp
    simpa using code

end RTMQ.Lowering

namespace RTMQ.Lowering
open RTMQ.Spec

theorem BlockPlacement.encoded (p : BlockPlacement im sym b id₀) :
    EncodedAt im p.pc (b.body++p.tail) := by
  intro j hj
  have e := congrArg (fun xs : Array Word => xs[j]?) p.slice
  simp only [Array.getElem?_extract, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_eq_getElem hj, Option.map_some] at e
  split at e <;> simp_all

private theorem iter_add (f : S → Option S) (m n : Nat) (s : S) :
    Iter f (m+n) s = (Iter f m s).bind (Iter f n) := by
  induction m generalizing s with
  | zero => simp [Iter]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [Iter]
    cases f s <;> simp [ih]

theorem runImage_add [Peripherals E] (im : Array Word) (m n : Nat) (s : NodeState E) :
    runImage im (m+n) s = (runImage im m s).bind (runImage im n) := by
  rw [show runImage im n = Iter (fetchStep im) n by funext x; exact runImage_eq_iter im n x,
    runImage_eq_iter, runImage_eq_iter, iter_add]

structure VerifiedBlock [Peripherals E] (body : List Instr) (entry exit : NodeState E) : Prop where
  origin : entry.pc = 0
  exec : runBody entry body = some exit

/-- The first fetch overwrites the previous ICH address. Empty blocks retain it. -/
def placedExit (pc prev : Nat) (body : List Instr) (exit : NodeState E) :=
  if body.isEmpty then rebase pc (fun _ => prev) exit else shiftPc pc exit

private theorem placed_body [BoardIO B] [PcBlindBoard B] {e x : NodeState (CohExt B)}
    (v : VerifiedBlock body e x) (p prev : Nat) (hb : p + body.length ≤ ichCapacity)
    (ok : ∀ i ∈ body, i.pcIndependent = true) :
    runBody (rebase p (fun _ => prev) e) body = some (placedExit p prev body x) := by
  obtain ⟨origin,run⟩ := v
  cases body with
  | nil => cases run; rfl
  | cons i xs =>
    change ((stepInstr e i).bind _) = some x at run
    obtain ⟨u,hu,run⟩ := Option.bind_eq_some_iff.mp run
    have hi := ok i (by simp)
    have hp := (body_step_pc _ _ _ hi hu).1
    simp only [List.length_cons] at hb
    change ((stepInstr _ i).bind _) = _
    rw [stepInstr_rebase _ _ _ _ hi (by omega),hu]
    exact (runBody_shift_pc xs u x p (fun j hj => ok j (by simp [hj])) (by omega) run).1

def termFetchCount : RelocTerm → Bool → Nat
  | .fallthrough _, _ => 0
  | .preparedWait .., _ => 2
  | .indexedAbs .., _ => 5
  | .constBranch .., false => 4
  | .wideBranch _ _ _ balanced, taken => if balanced && !taken then 6 else 3
  | _, _ => 1

/-- Issue costs for holds exclude suspended time. A prepared wait has
no fixed-cost edge and is checked by register_timer_sound. -/
def termCycles : RelocTerm → Bool → Nat
  | .fallthrough _, _ => 0
  | .preparedWait .., _ => 2
  | .indexedAbs .., _ => 4 + ptrJumpCycles
  | .branchRel .., false => 1 + pauseExtraCycles
  | .wideBranch _ _ _ balanced, taken =>
    2 + if balanced || taken then ptrJumpCycles else 1 + pauseExtraCycles
  | .haltHold, _ | .barrierHold _, _ => 1
  | _, _ => ptrJumpCycles

/-- An external or terminal hold with a bare NOP H. -/
def RelocTerm.holding : RelocTerm → Bool
  | .barrierHold _ | .haltHold => true
  | _ => false

/-- A local path through the terminator checks the address of each word
    before it issues. The last word may transfer control anywhere. -/
def runTermWords [Peripherals E] (pc : Nat) (s : NodeState E) : List Instr → Option (NodeState E)
  | [] => some s
  | i :: xs => do
    guard (s.pc = pc && pc < ichCapacity)
    runTermWords (pc+1) (← stepInstr s i) xs

private theorem term_fetch [Peripherals E] (xs : List Instr) (pc : Nat) (s u : NodeState E)
    (code : EncodedAt im pc xs) (hr : runTermWords pc s xs = some u) :
    runImage im xs.length s = some u := by
  rw [runImage_eq_iter]
  induction xs generalizing pc s with
  | nil => exact hr
  | cons i xs ih =>
    simp only [runTermWords] at hr
    obtain ⟨_,hg,hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨v,hv,hr⟩ := Option.bind_eq_some_iff.mp hr
    simp [guard] at hg
    have hs := hg
    have hc := code 0 (by simp)
    have hf : fetchStep im s = some v := by
      simpa [fetchStep,guard,hs.1,hs.2,show im[pc]? = some (encode i) from hc,decode_encode] using hv
    simp only [List.length_cons,Iter,hf,Option.bind_some]
    apply ih (pc+1) v _ hr
    intro j hj
    have hword := code (j+1) (by simp [hj])
    change im[pc+(j+1)]? = some (encode xs[j]) at hword
    simpa [Nat.add_assoc,Nat.add_comm 1 j] using hword

private def linkLatched (pc : Nat) (u : NodeState E) :=
  u.lnk == BitVec.ofNat 32 (pc+1)

private def absoluteReady (s : NodeState E) :=
  match s.chiStaged with
  | some (a,hi) => a != ptrAddr || hi == 0
  | none => true

/-- Architectural destination and branch mode, named in block coordinates.
    Mode 2 assigns an absolute address and cannot implement a relative predicate. -/
def RelocTerm.edge (term : RelocTerm) (sym : SymTab) (pc : Nat)
    (s u : NodeState E) (taken : Bool) : Bool :=
  let atBlock (id₀ : BlockId) := sym.entryPc[id₀]? == some u.pc
  let latched := linkLatched pc u
  match term with
  | .fallthrough b => atBlock b && u.pc == pc && u.lnk == s.lnk
  | .jumpRel b => atBlock b && latched
  | .indexedAbs index table count =>
    match readTcs s.toCoreState index with
    | none => false
    | some v => v.toNat < count && atBlock (table+v.toNat) && linkLatched (pc+4) u
  | .jumpAbs b => absoluteReady s && atBlock b && latched && u.chiStaged.isNone
  | .call fn ret => absoluteReady s && atBlock fn && sym.entryPc[ret]? == some (pc+1) &&
      latched && u.chiStaged.isNone
  | .branchRel cond t f | .constBranch cond t f | .wideBranch cond t f _ =>
    match readTcs s.toCoreState cond with
    | none => false
    | some value =>
      if taken then value.toNat % 4 == 3 && atBlock t &&
        (if term matches .wideBranch .. then linkLatched (pc+2) u else latched)
      else value.toNat % 4 < 2 && atBlock f && u.lnk == s.lnk
  | .retLnk => u.pc == s.lnk.toNat && latched
  | .retReg r =>
    (readTcs s.toCoreState r).map BitVec.toNat == some u.pc && latched
  | .preparedWait .. | .barrierHold _ | .haltHold => false

/-- Local certificates describe an actual resolved terminator path, including
    its timing. A parked or externally resumed hold has a separate final step. -/
structure SymbolicTermStep [Peripherals E] (sym : SymTab) (term : RelocTerm) (pc : Nat) (tail : List Instr)
    (s u : NodeState E) (n : Nat) : Prop where
  running : term.holding = false
  path : ∃ taken, term.edge sym pc s u taken = true ∧ n = termFetchCount term taken ∧ n ≤ tail.length ∧
    runTermWords pc s (tail.take n) = some u ∧ u.wallClock = s.wallClock + termCycles term taken

structure BlockWitness (E : Type) where
  pc : Nat
  tail : List Instr
  entry : NodeState E
  exit : NodeState E

inductive SymbolicBlockStep [Peripherals E] (sym : SymTab) (b : LinkBlock) (id₀ : BlockId) :
    NodeState E → NodeState E → Nat → Prop where
  | mk (w : BlockWitness E) (prev : Nat) (n : Nat)
      (entry : sym.entryPc[id₀]? = some w.pc)
      (resolved : resolveTerm sym (w.pc+b.body.length) b.term = some w.tail)
      (body : VerifiedBlock b.body w.entry w.exit)
      (term : SymbolicTermStep sym b.term (w.pc+b.body.length) w.tail
        (placedExit w.pc prev b.body w.exit) u n) :
      SymbolicBlockStep sym b id₀ (rebase w.pc (fun _ => prev) w.entry) u (b.body.length+n)

private theorem body_fetch [BoardIO B] [PcBlindBoard B] (p : BlockPlacement im sym b id₀)
    (v : VerifiedBlock b.body (e : NodeState (CohExt B)) x) (prev : Nat) :
    runImage im b.body.length (rebase p.pc (fun _ => prev) e) =
      some (placedExit p.pc prev b.body x) := by
  have ok := List.all_eq_true.mp p.independent
  have bound := p.bound
  unfold LinkBlock.wordCount at bound
  have room : p.pc+b.body.length ≤ ichCapacity := by omega
  have start : (rebase p.pc (fun _ => prev) e).pc = p.pc := by simp [rebase,v.origin]
  apply runBody_fetch _ _ _ _ _ ok (by rw [start]; exact room) (placed_body v _ _ room ok)
  rw [start]
  intro j hj
  have hw := p.encoded j (by simp; omega)
  rw [List.getElem_append_left hj] at hw
  exact hw

theorem link_block_sound [BoardIO B] [PcBlindBoard B] (linked : linkProgram blocks = some (sym,im))
    (hb : blocks[id₀]? = some b) (step : SymbolicBlockStep sym b id₀ (s : NodeState (CohExt B)) u n) :
    runImage im n s = some u := by
  obtain ⟨p⟩ := linkProgram_slice linked hb
  cases step with
  | mk w prev n entry resolved body term =>
    have hp := Option.some.inj (entry.symm.trans p.entry)
    have ht : w.tail = p.tail := Option.some.inj ((hp ▸ resolved).symm.trans p.resolved)
    rw [hp,runImage_add,body_fetch p body prev,Option.bind_some]
    obtain ⟨taken,_,_,bound,hr,_⟩ := term.path
    rw [hp,ht] at hr
    rw [ht] at bound
    have len : (p.tail.take n).length = n := by simp [Nat.min_eq_left bound]
    rw [← len]
    apply term_fetch _ _ _ _ _ hr
    intro j hj
    have h : j < p.tail.length := by omega
    have word := p.encoded (b.body.length+j) (by simp; omega)
    simpa [Nat.add_assoc,List.getElem_append_right (Nat.le_add_right _ _)] using word

inductive SymbolicCfgRun [Peripherals E] (blocks : Array LinkBlock) (sym : SymTab) :
    NodeState E → NodeState E → Nat → Prop where
  | done (s) : SymbolicCfgRun blocks sym s s 0
  | next (hb : blocks[id₀]? = some b) (step : SymbolicBlockStep sym b id₀ s u n)
      (rest : SymbolicCfgRun blocks sym u v m) : SymbolicCfgRun blocks sym s v (n+m)

theorem link_cfg_sound [BoardIO B] [PcBlindBoard B] (linked : linkProgram blocks = some (sym,im))
    (run : SymbolicCfgRun blocks sym (s : NodeState (CohExt B)) u n) : runImage im n s = some u := by
  induction run with
  | done => rfl
  | next hb step _ ih => rw [runImage_add,link_block_sound linked hb step,Option.bind_some,ih]

end RTMQ.Lowering

namespace RTMQ.Lowering
open RTMQ.Spec

theorem resolve_hold (h : term.holding = true)
    (resolved : resolveTerm sym pc term = some words) : words = [.nop .hold] := by
  cases term <;> try contradiction
  case haltHold => exact (Option.some.inj resolved).symm
  case barrierHold b =>
    unfold resolveTerm resolveSized at resolved
    cases he : adjacent sym b (pc+1) <;> simp [he] at resolved <;> simp_all

theorem link_block_hold_sound [BoardIO B] [PcBlindBoard B] {id₀ : Nat} {b : LinkBlock}
    (linked : linkProgram blocks = some (sym,im)) (hb : blocks[id₀]? = some b)
    (entry : sym.entryPc[id₀]? = some pc) (h : b.term.holding = true)
    (v : VerifiedBlock b.body (e : NodeState (CohExt B)) x) (prev : Nat)
    (park : stepLocal (placedExit pc prev b.body x) (.nop .hold) false = some u) :
    im[pc+b.body.length]? = some (encode (.nop .hold)) ∧
    ((runImage im b.body.length (rebase pc (fun _ => prev) e)).bind
      (fun s => stepLocal s (.nop .hold) false)) = some u := by
  obtain ⟨p⟩ := linkProgram_slice linked hb
  have eq := Option.some.inj (entry.symm.trans p.entry)
  subst pc
  refine ⟨?_,by rw [body_fetch p v prev,Option.bind_some]; exact park⟩
  have tail := resolve_hold h p.resolved
  have hw := p.encoded b.body.length (by simp [tail])
  rw [List.getElem_append_right (Nat.le_refl _)] at hw
  simpa [tail] using hw

end RTMQ.Lowering

namespace RTMQ.Lowering
open RTMQ.Spec

theorem target_sound (h : targetPc sym b = some pc) :
    sym.entryPc[b]? = some pc ∧ pc < sym.totalWords ∧ pc < ichCapacity := by
  unfold targetPc at h
  obtain ⟨dest,entry,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hg,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨entry,by simpa [guard] using hg⟩

theorem adjacent_sound (h : adjacent sym b pc = some unit) :
    sym.entryPc[b]? = some pc ∧ pc < ichCapacity := by
  unfold adjacent at h
  obtain ⟨dest,ht,h⟩ := Option.bind_eq_some_iff.mp h
  have eq : dest = pc := by simpa [guard] using h
  subst dest
  exact ⟨(target_sound ht).1,(target_sound ht).2.2⟩

/-- CALL always returns to the next fetch address, even when the body
is far away. Both addresses come from the same resolved symbol table. -/
theorem resolve_call {fn ret : Nat}
    (h : resolveTerm sym pc (.call fn ret) = some ws) :
    ∃ addr : BitVec 20, sym.entryPc[fn]? = some addr.toNat ∧
      sym.entryPc[ret]? = some (pc+1) ∧ pc+1 < ichCapacity ∧
      ws = [.clo ptrAddr addr .pause] := by
  obtain ⟨v,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [resolveSized] at ok
  obtain ⟨_,back,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨w,jump,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  obtain ⟨dest,target,jump⟩ := Option.bind_eq_some_iff.mp jump
  obtain ⟨_,guarded,eq⟩ := Option.bind_eq_some_iff.mp jump
  cases eq
  have bound : dest < 2^20 := by simpa [guard] using guarded
  obtain ⟨retPc,retRoom⟩ := adjacent_sound back
  refine ⟨BitVec.ofNat 20 dest,?_,retPc,retRoom,rfl⟩
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  exact (target_sound target).1

theorem relative_sound (h : relative sym pc b = some off) :
    ∃ dest, sym.entryPc[b]? = some dest ∧ dest < ichCapacity ∧
      off.toInt = (dest : Int)-pc ∧ (BitVec.ofNat 32 pc + off.signExtend 32).toNat = dest := by
  unfold relative at h
  obtain ⟨dest,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hg,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨entry,_,bound⟩ := target_sound ht
  have limits : -128 ≤ (dest : Int)-pc ∧ (dest : Int)-pc ≤ 127 := by simpa [guard] using hg
  have signed := BitVec.toInt_ofInt_eq_self (w := 8) (by decide) (n := (dest : Int)-pc)
    (by exact limits.1) (by change _ < 128; omega)
  refine ⟨dest,entry,bound,signed,?_⟩
  rw [BitVec.signExtend,signed,← BitVec.ofInt_natCast,← BitVec.ofInt_add,
    show (pc : Int) + ((dest : Int)-pc) = dest by omega,BitVec.ofInt_natCast]
  change dest < 131072 at bound
  exact Nat.mod_eq_of_lt (by omega)

theorem wideOffset_sound (h : wideOffset sym pc b = some off) :
    ∃ dest, sym.entryPc[b]? = some dest ∧ dest < ichCapacity ∧
      off.toInt = (dest : Int) - (pc+2 : Nat) ∧
      (BitVec.ofNat 32 (pc+2) + off.signExtend 32).toNat = dest := by
  unfold wideOffset at h
  obtain ⟨dest,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hg,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨entry,_,bound⟩ := target_sound ht
  have room : pc+2 < ichCapacity := by simpa [guard] using hg
  unfold ichCapacity at bound room
  have signed := BitVec.toInt_ofInt_eq_self (w := 20) (by decide)
    (n := (dest : Int)-(pc+2 : Nat)) (by omega) (by omega)
  refine ⟨dest,entry,bound,signed,?_⟩
  rw [BitVec.signExtend,signed,← BitVec.ofInt_natCast,← BitVec.ofInt_add,
    show ((pc+2 : Nat) : Int) + ((dest : Int)-(pc+2 : Nat)) = dest by omega,BitVec.ofInt_natCast]
  exact Nat.mod_eq_of_lt (by omega)

private theorem termWords_cons [Peripherals E] (s u : NodeState E) (i : Instr) (xs : List Instr)
    (pc : Nat) (atPc : s.pc = pc) (room : pc < ichCapacity) (step : stepInstr s i = some u) :
    runTermWords pc s (i::xs) = runTermWords (pc+1) u xs := by
  simp [runTermWords,atPc,room,guard,step]

/-- A resolved predicate gets a symbolic edge certificate directly from its
    register mode. Both arms reach their proper block at the same cycle. -/
theorem constBranch_sound [BoardIO B] (s : NodeState (CohExt B)) (sym : SymTab) (cond : Reg)
    (yes no : BlockId) (tail : List Instr) (taken : Bool) (value : Word)
    (resolved : resolveTerm sym s.pc (.constBranch cond yes no) = some tail)
    (ready : IssueReady s) (idle : s.ext.deadline = none) (read : readTcs s.toCoreState cond = some value)
    (mode : if taken then value.toNat % 4 = 3 else value.toNat % 4 < 2) :
    ∃ u, SymbolicTermStep sym (.constBranch cond yes no) s.pc tail s u
      (if taken then 1 else 4) ∧ u.wallClock = s.wallClock+10 ∧
      sym.entryPc[if taken then yes else no]? = some u.pc := by
  unfold resolveTerm resolveSized at resolved
  obtain ⟨words,h,rfl⟩ := Option.map_eq_some_iff.mp resolved
  obtain ⟨_,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨off,hoff,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨dest,target,bound,_,addr⟩ := relative_sound hoff
  obtain ⟨fallthrough,room⟩ := adjacent_sound ha
  have step := conditional_step s cond off value taken dest ready idle read mode addr bound
  cases taken with
  | true =>
    change value.toNat % 4 = 3 at mode
    let u := afterBranch s dest true
    refine ⟨u,⟨rfl,true,?_,rfl,by change 1 ≤ 4; decide,?_,rfl⟩,rfl,target⟩
    · simp [RelocTerm.edge,u,afterBranch,read,mode,target,linkLatched]
    · exact termWords_cons s u _ [] s.pc rfl ready.bound step
  | false =>
    change value.toNat % 4 < 2 at mode
    let a := afterBranch s dest false
    let b := afterNop a
    let c := afterNop b
    let u := afterNop c
    have qa : IssueReady a := ⟨rfl,ready.aligned,rfl,by change s.pc+1 < _; omega⟩
    have qb : IssueReady b := ⟨rfl,ready.aligned,rfl,by change s.pc+2 < _; omega⟩
    have qc : IssueReady c := ⟨rfl,ready.aligned,rfl,by change s.pc+3 < _; omega⟩
    refine ⟨u,⟨rfl,false,?_,rfl,by change 4 ≤ 4; decide,?_,rfl⟩,rfl,fallthrough⟩
    · change (match readTcs s.toCoreState cond with
        | none => false
        | some v => decide (v.toNat % 4 < 2) && (sym.entryPc[no]? == some (s.pc+4)) &&
            (s.lnk == s.lnk)) = true
      simp [read,mode,fallthrough]
    · change runTermWords s.pc s [conditionalWord cond off,.nop .next,.nop .next,.nop .next] = some u
      rw [termWords_cons _ a _ _ _ rfl ready.bound step,
        termWords_cons _ b _ _ (s.pc+1) rfl qa.bound (nop_next_step a qa idle),
        termWords_cons _ c _ _ (s.pc+2) rfl qb.bound (nop_next_step b qb idle),
        termWords_cons _ u _ _ (s.pc+3) rfl qc.bound (nop_next_step c qc idle)]
      rfl

end RTMQ.Lowering
