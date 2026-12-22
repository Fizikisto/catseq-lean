import RTMQ.Conversion.BoardToSchedule.Peripheral
import RTMQ.Machine.SpecLemmas

/-! RWG literal packets at the L0 instruction boundary. The statements below
are partial correctness results for successful executions, so the hardware
checks (port readiness, lane enable and control legality) remain in force. -/
namespace RTMQ.Lowering.Rwg
open RTMQ.Spec RTMQ.IR RTMQ.Lowering.CoreDefs

abbrev Machine (caps : RwgCaps) := NodeState (RwgExt caps)
def addr (i : Fin 11) := pofAddr + BitVec.ofNat 8 i.val
def select (lane : Fin 128) := Instr.sfs fteAddr (.direct (BitVec.ofNat 8 lane.val))
def Selected (s : Machine caps) (lane : Fin 128) := bank s.toCoreState fteAddr = lane.val

private theorem port (i : Fin 11) : 0x24 ≤ addr i := by
  exact (by decide : ∀ j : Fin 11, 0x24 ≤ addr j) i

private theorem below {a c : CsrAddr} (ge : 0x24 ≤ a) (lt : c < 0x24) : (a == c) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  exact Nat.not_lt_of_ge ge (h ▸ lt)

private theorem put (s : CoreState) (e out : RwgState caps) (i : Fin 11) (v : Word)
    (h : BoardIO.put s e (addr i) (-1) v = some out) :
    out.tones = e.tones.set! i.val (e.tones[i].set! (bank s fteAddr)
      (if addr i == pofAddr || addr i ≥ ap0Addr then v &&& 0xfffff else v)) := by
  simp only [BoardIO.put,below (port i) (c := sbgAddr) (by decide),Bool.false_eq_true,ite_false] at h
  have inRange : ∀ j : Fin 11,
      (decide (pofAddr ≤ addr j) && decide (addr j ≤ ap3Addr)) = true := by decide
  split at h
  · have idx : (addr i).toNat - pofAddr.toNat = i.val :=
      (by decide : ∀ j : Fin 11, (addr j).toNat - pofAddr.toNat = j.val) i
    have sel : BoardIO.selector e (addr i) = fteAddr := by
      change (if (decide (pofAddr ≤ addr i) && decide (addr i ≤ ap3Addr)) then fteAddr else addr i) = _
      rw [ite_eq_left (inRange i)]
    simp only [idx, getElem?_pos e.tones i.val i.isLt,bind,pure,Option.bind_some,Option.bind_eq_some_iff] at h
    -- Discharge the board guards from success, without imposing extra
    -- assumptions on the entry cycle or the control value.
    repeat' first
      | (obtain ⟨_,_,h⟩ := h)
      | (cases h)
      | (split at h <;> try simp only [Option.bind_eq_some_iff] at h)
    all_goals
      exact congrArg (fun a => e.tones.set! i.val (e.tones[i].set! (bank s a)
        (if addr i == pofAddr || addr i ≥ ap0Addr then v &&& 0xfffff else v))) sel
  · rename_i bad
    exact False.elim (bad (inRange i))

/-- Successful timer settlement never changes the staging bank or latch. -/
private theorem issued (s u : Machine caps) (i : Instr) (h : stepInstr s i = some u) :
    ∃ v jump, issue s i = some (v,jump) ∧ u.ext.board = v.ext.board ∧
      u.cursor = v.cursor ∧ u.chiStaged = v.chiStaged := by
  simp only [stepInstr,stepLocal,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨v,j⟩,hv,hs⟩ := h
  refine ⟨v,j,hv,?_⟩
  change settleTimer (finish s v i j) true = some u at hs
  simp only [settleTimer,Id.run,pure] at hs
  split at hs
  case h_2 => cases hs; exact ⟨rfl,rfl,rfl⟩
  split at hs
  · simp only [timerEvent,resumeAt,bind,pure,Option.bind_eq_some_iff] at hs
    obtain ⟨_,_,hs⟩ := hs
    split at hs <;> try split at hs
    all_goals try simp only [Option.bind_eq_some_iff] at hs
    all_goals repeat' obtain ⟨_,_,hs⟩ := hs
    all_goals exact ⟨rfl,rfl,rfl⟩
  · cases hs; exact ⟨rfl,rfl,rfl⟩

/-- The literal port-zero PAR_UPD emitted for a single-lane packet.
The AMK preserves marks and samples the staging bank at the issue tick. -/
theorem strobe_step (s u : Machine caps)
    (run : stepInstr s (.amk sbgAddr (.xp 1 0) (.imm 1) .next) = some u) :
    ∃ c : CoreState, c.wallClock = s.wallClock ∧
      BoardIO.put c s.ext.board sbgAddr 1 (masked (s.ext.board.marks <<< 16) 1 1) =
        some u.ext.board := by
  obtain ⟨v,j,h,b,_,_⟩ := issued s u _ run
  rw [b]
  let base := {s with gloStaged := none, chiStaged := none}
  change (commit base sbgAddr 1 (masked (s.ext.board.marks <<< 16) 1 1) .flag 0 >>= fun w =>
    some (w,false)) = some (v,j) at h
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  simp [commit,Peripherals.put,cohPut,Option.bind_eq_some_iff,sbgAddr] at hw
  obtain ⟨_,hw,rfl⟩ := hw
  exact ⟨_,rfl,hw⟩

theorem select_step (s u : Machine caps) (lane : Fin 128)
    (run : stepInstr s (select lane) = some u) :
    Selected u lane ∧ u.chiStaged = none ∧ u.ext.board = s.ext.board := by
  obtain ⟨v,j,h,b,c,w⟩ := issued s u _ run
  simp only [select,issue,bind,pure,Option.bind_eq_some_iff,Option.bind_some] at h
  obtain ⟨_,_,_,_,h⟩ := h
  cases h
  refine ⟨?_,w,b⟩
  simp [Selected,bank,c,Vector.getD]
  omega

private theorem high (s u : Machine caps) (a : CsrAddr) (hi : BitVec 12) (ge : 0x24 ≤ a)
    (run : stepInstr s (.chi a hi) = some u) :
    u.cursor = s.cursor ∧ u.chiStaged = some (a,hi) ∧ u.ext.board = BoardIO.stage s.ext.board s.cursor a hi := by
  obtain ⟨v,j,h,b,c,w⟩ := issued s u _ run
  simp only [issue,bind,pure,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,h⟩ := h
  cases h
  refine ⟨c,w,?_⟩
  rw [b]
  simp (disch := decide) [stageHigh,Peripherals.stage,below ge,BitVec.not_lt.mpr (BitVec.le_trans (by decide : 0x16#8 ≤ 0x24) ge)]

private theorem commit_board (s u : Machine caps) (a : CsrAddr) (v : Word) (k : CsrClass)
    (ge : 0x24 ≤ a) (h : commit s a (-1) v k 0 = some u) :
    u.cursor = s.cursor ∧ ∃ c : CoreState, c.cursor = s.cursor ∧
      BoardIO.put c s.ext.board a (-1) v = some u.ext.board := by
  simp (disch := decide) [commit,Peripherals.put,cohPut,below ge,Option.bind_eq_some_iff] at h
  obtain ⟨b,h,rfl⟩ := h
  exact ⟨rfl,_,rfl,h⟩

private theorem low (s u : Machine caps) (i : Fin 11) (hi : BitVec 12) (lo : BitVec 20)
    (staged : (match s.chiStaged with
      | some (a,v) => if a == addr i then v else retainedHigh s (addr i) | none => retainedHigh s (addr i)) = hi)
    (run : stepInstr s (.clo (addr i) lo .next) = some u) :
    u.cursor = s.cursor ∧ ∃ c : CoreState, c.cursor = s.cursor ∧
      BoardIO.put c s.ext.board (addr i) (-1) (hi ++ lo) = some u.ext.board := by
  obtain ⟨v,j,h,b,c,_⟩ := issued s u _ run
  simp only [issue,writeCsr,Option.isSome_none,Option.isNone_none,Bool.false_and,
    Bool.true_or,ite_true,Bool.false_eq_true,ite_false,bind,pure,Option.bind_some,
    Option.bind_eq_some_iff,Option.getD_none] at h
  obtain ⟨k,_,_,_,w,hw,h⟩ := h
  cases h
  obtain ⟨cw,d,cd,hd⟩ := commit_board _ v _ _ k (port i) hw
  rw [b,c]
  refine ⟨cw,d,cd,?_⟩
  cases choice : s.chiStaged with
  | none => simp only [choice] at staged hd; rw [← staged]; exact hd
  | some pair => obtain ⟨a,x⟩ := pair; simp only [choice] at staged hd; rw [← staged]; exact hd

/-- POF and amplitude fields are physically masked to 20 bits. -/
def Fits (i : Fin 11) (v : Word) : Prop :=
  (addr i == pofAddr || addr i ≥ ap0Addr) → v &&& 0xfffff = v

def store (t : ToneTable) (r : ToneRow) :=
  t.set! r.row.val (t[r.row].set! r.lane.val r.value)

private theorem finish_row (s u : Machine caps) (r : ToneRow)
    (sel : Selected s r.lane) (fit : Fits r.row r.value)
    (highBits : (match s.chiStaged with
      | some (a,v) => if a == addr r.row then v else retainedHigh s (addr r.row) | none => retainedHigh s (addr r.row)) =
      r.value.extractLsb' 20 12)
    (h : stepInstr s (.clo (addr r.row) (r.value.extractLsb' 0 20) .next) = some u) :
    Selected u r.lane ∧ u.ext.board.tones = store s.ext.board.tones r := by
  obtain ⟨cur,c,cc,hb⟩ := low s u _ _ _ highBits h
  rw [BitVec.extractLsb'_append_extractLsb'] at hb
  have bankEq : bank c fteAddr = r.lane.val := by unfold bank; rw [cc]; exact sel
  refine ⟨by unfold Selected bank; rw [cur]; exact sel, ?_⟩
  rw [put _ _ _ _ _ hb,bankEq]
  split
  · rename_i short
    rw [fit short]; rfl
  · rfl

theorem stage_store (s : Machine caps) (r : ToneRow) (sel : Selected s r.lane) (hi) :
    store (BoardIO.stage s.ext.board s.cursor (addr r.row) hi).tones r =
      store s.ext.board.tones r := by
  have idx : (addr r.row).toNat - pofAddr.toNat = r.row.val :=
    (by decide : ∀ j : Fin 11, (addr j).toNat - pofAddr.toNat = j.val) _
  change (s.cursor.getD fteAddr.toNat 0).toNat = _ at sel
  simp only [BoardIO.stage,idx,sel]
  split
  · simp [store,Vector.set!,Vector.setIfInBounds,Vector.getD]
  · rfl

theorem narrow_high (s : Machine caps) (r : ToneRow) (n : r.narrowLiteral) :
    retainedHigh s (addr r.row) = 0 := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp n).1 with x|x <;>
    rw [eq_of_beq x] <;> rfl

private theorem wide (s u : Machine caps) (r : ToneRow) (sel : Selected s r.lane)
    (fit : Fits r.row r.value)
    (run : runBody s (writeWord (addr r.row) r.value) = some u) :
    Selected u r.lane ∧ u.ext.board.tones = store s.ext.board.tones r := by
  simp only [writeWord,runBody,List.foldlM_cons,List.foldlM_nil,bind,pure,
    Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨v,h,w,l,rfl⟩ := run
  obtain ⟨cursor,staged,board⟩ := high s v _ _ (port _) h
  have e := finish_row v w r (by unfold Selected bank; rw [cursor]; exact sel)
    fit (by simp [staged]) l
  rw [board,stage_store s r sel] at e
  exact e

private theorem high_zero (v : Word) (h : v >>> 20 = 0) :
    v.extractLsb' 20 12 = 0 := by
  apply BitVec.eq_of_toNat_eq
  have zero := congrArg BitVec.toNat h
  simp at zero ⊢
  simp [zero]

/-- A non-selecting wide row requires the selector to have survived the
preceding slots. The narrow path always selects and so discards stale CHI. -/
theorem row_exec (s u : Machine caps) (r : ToneRow)
    (ready : r.narrowLiteral = false → r.select = false → Selected s r.lane)
    (fit : Fits r.row r.value) (run : runBody s r.words = some u) :
    Selected u r.lane ∧ u.ext.board.tones = store s.ext.board.tones r := by
  unfold ToneRow.words at run
  split at run
  · rename_i narrow
    change (stepInstr s (select r.lane)).bind _ = some u at run
    obtain ⟨v,h,l⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨sel,empty,board⟩ := select_step s v _ h
    have hz := high_zero r.value (beq_iff_eq.mp (Bool.and_eq_true_iff.mp narrow).2)
    rw [← board]
    apply finish_row v u r sel fit (by simp [empty,hz,narrow_high v r narrow])
    have trunc : r.value.truncate 20 = r.value.extractLsb' 0 20 := by
      apply BitVec.eq_of_toNat_eq; simp
    simpa only [trunc,addr,List.foldlM_cons,List.foldlM_nil,bind_pure] using l
  · rename_i wideRow
    split at run
    · change (stepInstr s (select r.lane)).bind _ = some u at run
      obtain ⟨v,h,l⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨sel,_,board⟩ := select_step s v _ h
      rw [← board]
      exact wide v u r sel fit l
    · rename_i shared
      exact wide s u r (ready (Bool.eq_false_iff.mpr wideRow) (Bool.eq_false_iff.mpr shared)) fit run

/-- Scheduler batches can change the selector flag, or place a separate
selector before a batch. Slots outside the row are required to preserve
the table. Only a wide row without SFS needs an inherited selection. -/
inductive Runs {caps : RwgCaps} : List ToneRow → Machine caps → Machine caps → Prop
  | empty {s u} (same : u.ext.board.tones = s.ext.board.tones) : Runs [] s u
  | row {s entry v u : Machine caps} {r : ToneRow} {rs} (flag : Bool)
      (gap : entry.ext.board.tones = s.ext.board.tones)
      (ready : r.narrowLiteral = false → flag = false → Selected entry r.lane)
      (step : runBody entry {r with select := flag}.words = some v)
      (rest : Runs rs v u) : Runs (r :: rs) s u

/-- Compose split batches across slots that leave the staging table
unchanged. Each batch checks its own incoming selector. -/
theorem Runs.append {s a b u : Machine caps} {xs ys : List ToneRow}
    (left : Runs xs s a) (right : Runs ys b u)
    (gap : b.ext.board.tones = a.ext.board.tones) : Runs (xs ++ ys) s u := by
  induction left with
  | empty same =>
    cases right with
    | empty final => exact .empty (final.trans (gap.trans same))
    | row flag before ready step rest =>
      exact .row flag (before.trans (gap.trans same)) ready step rest
  | row flag before ready step _ ih =>
    exact .row flag before ready step (ih gap)

theorem Runs.effect {s u : Machine caps} {rs : List ToneRow}
    (run : Runs rs s u) (fit : ∀ r ∈ rs, Fits r.row r.value) :
    u.ext.board.tones = rs.foldl store s.ext.board.tones := by
  induction run with
  | empty same => exact same
  | @row s entry v u r rs flag gap ready step rest ih =>
    have w := row_exec entry v {r with select := flag} ready (fit r (by simp)) step
    rw [ih (fun x h => fit x (by simp [h])),w.2,gap]
    rfl

/-- Contiguous shared-selector tail, as emitted by the direct lowering. -/
private theorem selected_batch (rs : List ToneRow) (s u : Machine caps) (lane : Fin 128)
    (sel : Selected s lane) (same : ∀ r ∈ rs, r.lane = lane)
    (fit : ∀ r ∈ rs, Fits r.row r.value)
    (run : runBody s (rs.flatMap ToneRow.words) = some u) : Runs rs s u := by
  induction rs generalizing s with
  | nil =>
    change some s = some u at run
    cases run; exact .empty rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons,runBody,List.foldlM_append,bind,Option.bind_eq_some_iff] at run
    obtain ⟨v,step,rest⟩ := run
    have cur : Selected s r.lane := by rw [same r (by simp)]; exact sel
    have next := (row_exec s v r (fun _ _ => cur) (fit r (by simp)) step).1
    rw [same r (by simp)] at next
    exact .row r.select (entry := s) rfl (fun _ _ => cur) step
      (ih v next (fun x hx => same x (by simp [hx])) (fun x hx => fit x (by simp [hx])) rest)

theorem fits (t : ToneSpec) (i : Fin 11) : Fits i t.rows[i] := by
  have short : ∀ j : Fin 11, (addr j == pofAddr || addr j ≥ ap0Addr) →
      j = 0 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by decide
  have mask (v : BitVec 20) : v.zeroExtend 32 &&& 0xfffff = v.zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [hk]
    intro bit
    exact (by decide : ∀ j : Fin 20, (1048575#32).getLsbD j.val = true) ⟨k,BitVec.lt_of_getLsbD bit⟩
  intro h
  rcases short i h with rfl | rfl | rfl | rfl | rfl
  · exact mask t.pof
  · exact mask t.ap0
  · exact mask t.ap1
  · exact mask t.ap2
  · exact mask t.ap3

theorem member {t : ToneSpec} {lane : Fin 128} {caps : RwgCaps} {known : KnownRows}
    {r : ToneRow} (mem : r ∈ t.dirtyRows lane caps known) :
    r.lane = lane ∧ r.value = t.rows[r.row] ∧ ToneSpec.rowWritable caps r.row := by
  simp only [ToneSpec.dirtyRows,List.mem_map,List.mem_filter,Bool.and_eq_true_iff] at mem
  obtain ⟨i,⟨_,ok,_⟩,rfl⟩ := mem
  exact ⟨rfl,rfl,ok⟩

theorem dirty_fits (t : ToneSpec) (lane : Fin 128) (caps : RwgCaps) (known : KnownRows) :
    ∀ r ∈ t.dirtyRows lane caps known, Fits r.row r.value := by
  intro r h
  rw [(member h).2.1]
  exact fits _ _

def packet (lane : Fin 128) : List ToneRow → List Instr
  | [] => [select lane]
  | r :: rs => {r with select := true}.words ++ rs.flatMap ToneRow.words

theorem lower_words (t : ToneSpec) (lane : Fin 128) (caps : RwgCaps) (known : KnownRows)
    (dst : Reg) (p : PeripheralPlan)
    (h : RwgOp.lower caps (.rwgStage lane t) dst known = some p) :
    p.words = packet lane (t.dirtyRows lane caps known) := by
  simp only [RwgOp.lower,bind,pure,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,w,last,h⟩ := h
  cases h
  let xs := packet lane (t.dirtyRows lane caps known)
  change xs.getLast? = some w at last
  change xs.dropLast ++ [w] = xs
  have ne : xs ≠ [] := by intro e; simp [e] at last
  rw [List.getLast?_eq_some_getLast ne] at last
  rw [← Option.some.inj last, List.dropLast_concat_getLast]

/-- A nonempty scheduleTone batch can start with an inline selector,
a narrow literal or a selector inherited from an earlier slot. This is the
flatMap renderer in IslandScheduler and the payload of RTStmt.stageRows. -/
theorem batch (r : ToneRow) (rs : List ToneRow) (flag : Bool) (s u : Machine caps)
    (lane : Fin 128) (same : ∀ x ∈ r :: rs, x.lane = lane)
    (fit : ∀ x ∈ r :: rs, Fits x.row x.value)
    (ready : r.narrowLiteral = false → flag = false → Selected s r.lane)
    (run : runBody s (({r with select := flag} :: rs).flatMap ToneRow.words) = some u) :
    Runs (r :: rs) s u := by
  simp only [List.flatMap_cons,runBody,List.foldlM_append,bind,Option.bind_eq_some_iff] at run
  obtain ⟨v,step,rest⟩ := run
  have sel := (row_exec s v {r with select := flag} ready (fit r (by simp)) step).1
  change Selected v r.lane at sel
  rw [same r (by simp)] at sel
  exact .row flag (entry := s) rfl ready step
    (selected_batch rs v u lane sel (fun x hx => same x (by simp [hx]))
      (fun x hx => fit x (by simp [hx])) rest)

theorem lower_runs (t : ToneSpec) (lane : Fin 128) (known : KnownRows)
    (dst : Reg) (p : PeripheralPlan) (s u : Machine caps)
    (lower : RwgOp.lower caps (.rwgStage lane t) dst known = some p)
    (run : runBody s p.words = some u) :
    Runs (t.dirtyRows lane caps known) s u := by
  rw [lower_words _ _ _ _ _ _ lower] at run
  have same : ∀ r ∈ t.dirtyRows lane caps known, r.lane = lane := fun _ h => (member h).1
  have fit := dirty_fits t lane caps known
  cases eq : t.dirtyRows lane caps known with
  | nil =>
    simp only [eq,packet,runBody,List.foldlM_cons,List.foldlM_nil,bind_pure] at run
    exact .empty (congrArg RwgState.tones (select_step s u lane run).2.2)
  | cons r rs =>
    rw [eq] at same fit run
    exact batch r rs true s u lane same fit (by simp) run

private theorem independent (r : ToneRow) : ∀ i ∈ r.words, i.pcIndependent := by
  have neq : pofAddr + BitVec.ofNat 8 r.row.val ≠ ptrAddr :=
    beq_eq_false_iff_ne.mp (below (port r.row) (by decide))
  unfold ToneRow.words
  split <;> try split
  all_goals simp [writeWord,Instr.pcIndependent]
  all_goals first | exact ⟨rfl,neq⟩ | exact neq

theorem lower_fetch (t : ToneSpec) (lane : Fin 128) (known : KnownRows)
    (dst : Reg) (p : PeripheralPlan) (s u : Machine caps) (im : Array Word)
    (lower : RwgOp.lower caps (.rwgStage lane t) dst known = some p)
    (code : EncodedAt im s.pc p.words) (bound : s.pc + p.words.length ≤ ichCapacity)
    (run : runBody s p.words = some u) :
    runImage im p.words.length s = some u := by
  refine runBody_fetch _ _ _ _ code ?_ bound run
  rw [lower_words _ _ _ _ _ _ lower]
  cases t.dirtyRows lane caps known with
  | nil => simp [packet,select,Instr.pcIndependent]
  | cons r rs =>
    intro i mem
    rcases List.mem_append.mp mem with h | h
    · exact independent {r with select := true} i h
    · obtain ⟨y,_,h⟩ := List.mem_flatMap.mp h
      exact independent y i h

/-- Each logical row occupies a consecutive block even if it is the first
row and lowering inserts an inline selector. -/
theorem packet_member (lane : Fin 128) (rs : List ToneRow) (r : ToneRow) (mem : r ∈ rs) :
    ∃ (pre : List Instr) (flag : Bool) (post : List Instr),
      packet lane rs = pre ++ {r with select := flag}.words ++ post := by
  cases rs with
  | nil => contradiction
  | cons x xs =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨[],true,_,rfl⟩
    · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp h
      refine ⟨{x with select := true}.words ++ a.flatMap ToneRow.words,r.select,
        b.flatMap ToneRow.words,?_⟩
      simp [packet,List.flatMap_append,List.append_assoc]

/-- The split path must actually execute the row even if its previous
physical value equals the new word. -/
theorem Runs.contains {s u : Machine caps} {rs : List ToneRow}
    (run : Runs rs s u) (r : ToneRow) (mem : r ∈ rs) :
    ∃ (entry v : Machine caps) (flag : Bool),
      runBody entry {r with select := flag}.words = some v ∧
      (r.narrowLiteral = false → flag = false → Selected entry r.lane) := by
  induction run with
  | empty => contradiction
  | row flag _ ready step _ ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨_,_,flag,step,ready⟩
    · exact ih h

end RTMQ.Lowering.Rwg
