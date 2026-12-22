import RTMQ.Conversion.BoardToSchedule.RwgExecution
import RTMQ.Dialect.Func.RTFunc

namespace RTMQ.Lowering.Rwg
open RTMQ.Spec RTMQ.IR

/-- Staging knowledge describes physical inputs to the next PAR_UPD. -/
def Valid (bank : StagingBank) (t : ToneTable) : Prop :=
  ∀ lane : Fin 128, ∀ i : Fin 11, ∀ v, (bank.known lane)[i] = some v → t[i][lane] = v

theorem empty_valid (t : ToneTable) : Valid {} t := by
  intro lane i v h
  change (Vector.replicate 11 (none : Option Word))[i] = some v at h
  simp at h

private theorem other (bank : StagingBank) (lane x : Fin 128) (known : KnownRows)
    (ne : x ≠ lane) : StagingBank.known (bank.insert lane.val known) x = bank.known x := by
  simp [StagingBank.known,Std.TreeMap.getElem?_insert,Ne.symm ne]

/-- The actual update boundary for record. Other lanes are unchanged and
unsupported rows keep the values they had on entry. -/
def Updated (caps : RwgCaps) (lane : Fin 128) (t : ToneSpec) (before after : ToneTable) : Prop :=
  ∀ (x : Fin 128) (i : Fin 11), after[i][x] =
    if x = lane ∧ ToneSpec.rowWritable caps i then t.rows[i] else before[i][x]

theorem Valid.record {bank : StagingBank} {before after : ToneTable} (valid : Valid bank before)
    (caps : RwgCaps) (lane : Fin 128) (t : ToneSpec) (writes : Updated caps lane t before after) :
    Valid (bank.record lane caps t) after := by
  intro x i v h
  rw [writes]
  by_cases eq : x = lane
  · subst x
    simp [StagingBank.record,StagingBank.known] at h
    split at h
    · simp_all
    · rename_i no
      simpa [no] using valid lane i v h
  · unfold StagingBank.record at h
    rw [other _ _ _ _ eq] at h
    simpa [eq] using valid x i v h

private theorem index (i : Fin 11) : (addr i).toNat - pofAddr.toNat = i.val :=
  (by decide : ∀ j : Fin 11, (addr j).toNat - pofAddr.toNat = j.val) i

private theorem forget_fold (xs : List CsrAddr) (known : KnownRows)
    (legal : ∀ a ∈ xs, ∃ j, a = addr j) (i : Fin 11) :
    (xs.foldl (fun rows a => rows.set! (a.toNat-pofAddr.toNat) none) known)[i] =
      if addr i ∈ xs then none else known[i] := by
  induction xs generalizing known with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨j,rfl⟩ := legal x (by simp)
    have eq : addr i = addr j ↔ j.val = i.val := by
      constructor
      · intro e; rw [← index i,← index j,e]
      · intro e; rw [Fin.ext e]
    rw [List.foldl_cons,ih _ (fun a ha => legal a (by simp [ha]))]
    simp only [List.mem_cons,index,eq]
    split <;> simp_all [Vector.getElem_set!]


theorem forgotten (bank : StagingBank) (lane : Fin 128) (xs : List CsrAddr)
    (legal : ∀ a ∈ xs, ∃ j, a = addr j) (x : Fin 128) (i : Fin 11) :
    ((bank.forget lane xs).known x)[i] =
      if x = lane ∧ addr i ∈ xs then none else (bank.known x)[i] := by
  unfold StagingBank.forget
  by_cases eq : x = lane
  · subst x
    rw [StagingBank.known, Std.TreeMap.getElem?_insert_self, Option.getD_some,
      forget_fold xs _ legal]
    simp
  · rw [other _ _ _ _ eq]
    simp [eq]

private theorem dynamic_addresses (t : RwgDynTone) :
    ∀ a ∈ t.rows.map Prod.fst, ∃ j, a = addr j := by
  intro a orig
  obtain ⟨⟨b,w⟩,mem,rfl⟩ := List.mem_map.mp orig
  simp only [RwgDynTone.rows,Id.run,pure,List.mem_append,List.mem_filterMap,
    Option.mem_toList,Option.map_eq_some_iff] at mem
  rcases mem with (((p | f) | ft) | a) | ap
  · obtain ⟨_,_,e⟩ := p
    cases e; exact ⟨0,rfl⟩
  · split at f <;> simp at f
    exact ⟨1,f.1⟩
  · obtain ⟨j,_,_,_,e⟩ := ft
    cases e
    exact ⟨⟨2+j.val,by omega⟩,(by decide : ∀ x : Fin 4,
      ft0Addr + BitVec.ofNat 8 x.val = addr ⟨2+x.val,by omega⟩) j⟩
  · split at a <;> simp at a
    exact ⟨6,a.1⟩
  · obtain ⟨j,_,_,_,e⟩ := ap
    cases e
    exact ⟨⟨7+j.val,by omega⟩,(by decide : ∀ x : Fin 4,
      ap0Addr + BitVec.ofNat 8 x.val = addr ⟨7+x.val,by omega⟩) j⟩

theorem Valid.forget {bank : StagingBank} {before after : ToneTable} (valid : Valid bank before)
    (t : RwgDynTone)
    (frame : ∀ (x : Fin 128) (i : Fin 11), ¬(x = t.sbg ∧ addr i ∈ t.rows.map Prod.fst) →
      after[i][x] = before[i][x]) :
    Valid (bank.forget t.sbg (t.rows.map Prod.fst)) after := by
  intro x i v h
  rw [forgotten _ _ _ (dynamic_addresses t)] at h
  split at h
  · contradiction
  · rename_i kept
    rw [frame x i kept]
    exact valid x i v h


theorem store_get (t : ToneTable) (r : ToneRow) (x : Fin 128) (i : Fin 11) :
    (store t r)[i][x] = if x = r.lane ∧ i = r.row then r.value else t[i][x] := by
  by_cases hi : i = r.row
  · subst i
    simp [store,Vector.getElem_set!,← Fin.ext_iff,eq_comm]
  · simp [store,← Fin.ext_iff,hi,Ne.symm hi]

/-- The allocator also records single rows after a scheduled stageRows batch. -/
theorem Valid.store {bank : StagingBank} {t : ToneTable} (valid : Valid bank t) (r : ToneRow) :
    Valid (bank.insert r.lane.val ((bank.known r.lane).set r.row (some r.value))) (Rwg.store t r) := by
  intro x i v h
  rw [store_get]
  by_cases eq : x = r.lane
  · subst x
    simp [StagingBank.known,Vector.getElem_set,← Fin.ext_iff] at h
    split at h
    · simp_all
    · rename_i ne
      simpa [Ne.symm ne] using valid r.lane i v h
  · rw [other _ _ _ _ eq] at h
    simpa [eq] using valid x i v h

theorem covered (t : ToneSpec) (caps : RwgCaps) (lane : Fin 128) (known : KnownRows)
    (i : Fin 11) (ok : ToneSpec.rowWritable caps i) (dirty : dirtyRow known t.rows i) :
    (⟨lane,i,t.rows[i],false⟩ : ToneRow) ∈ t.dirtyRows lane caps known := by
  simp only [ToneSpec.dirtyRows,List.mem_map,List.mem_filter]
  refine ⟨i,⟨?_,by simp only [ok,dirty,Bool.true_or,Bool.and_self]⟩,rfl⟩
  exact (by decide : ∀ j : Fin 11, j ∈ ([0,7,1,2,3,4,5,6,8,9,10] : List (Fin 11))) i

theorem reset_staged (s : ToneSpec) (lane : Fin 128) (caps : RwgCaps)
    (bank : StagingBank) (reset : s.fte.getLsbD 4) :
    let writes := s.callWitness
    let prior := if writes.isEmpty then bank else bank.forget lane writes
    (⟨lane,1,s.fte,false⟩ : ToneRow) ∈ s.dirtyRows lane caps (prior.known lane) := by
  intro writes prior
  apply covered s caps lane (prior.known lane) 1 rfl
  have e : writes = [fteAddr] := by simp [writes,ToneSpec.callWitness,reset]
  have ok : ∀ a ∈ [fteAddr], ∃ j, a = addr j := by
    intro a h
    exact ⟨1,List.mem_singleton.mp h⟩
  change ((prior.known lane)[(1 : Fin 11)] != some s.rows[(1 : Fin 11)]) = true
  unfold prior
  rw [e]
  change (((bank.forget lane [fteAddr]).known lane)[(1 : Fin 11)] != some s.rows[(1 : Fin 11)]) = true
  rw [forgotten bank lane [fteAddr] ok lane 1]
  simp [show addr 1 = fteAddr from rfl]

theorem fold_get (rs : List ToneRow) (before : ToneTable)
    (lane : Fin 128) (target : Vector Word 11)
    (same : ∀ r ∈ rs, r.lane = lane ∧ r.value = target[r.row])
    (x : Fin 128) (i : Fin 11) :
    (rs.foldl store before)[i][x] =
      if x = lane ∧ ∃ r ∈ rs, r.row = i then target[i] else before[i][x] := by
  induction rs generalizing before with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hl,hv⟩ := same r (by simp)
    rw [List.foldl_cons,ih _ (fun y hy => same y (by simp [hy])),store_get,hl,hv]
    by_cases eq : i = r.row
    · subst i; by_cases hw : x = lane <;> simp [hw]
    · simp [eq,Ne.symm eq]


def slice (table : ToneTable) (lane : Fin 128) : Vector Word 11 :=
  Vector.ofFn fun i => table[i][lane]

@[simp] theorem slice_get (table : ToneTable) (lane : Fin 128) (i : Fin 11) :
    (slice table lane)[i] = table[i][lane] := by simp [slice]

theorem Runs.lookup {s u : Machine caps} {t : ToneSpec} {lane : Fin 128} {known : KnownRows}
    (run : Runs (t.dirtyRows lane caps known) s u) (x : Fin 128) (i : Fin 11) :
    u.ext.board.tones[i][x] =
      if x = lane ∧ ∃ r ∈ t.dirtyRows lane caps known, r.row = i then t.rows[i]
      else s.ext.board.tones[i][x] := by
  rw [run.effect (dirty_fits t lane caps known)]
  exact fold_get _ _ lane t.rows (fun _ h => ⟨(member h).1,(member h).2.1⟩) x i

theorem Runs.updated {s u : Machine caps} {t : ToneSpec} {lane : Fin 128} {bank : StagingBank}
    (run : Runs (t.dirtyRows lane caps (bank.known lane)) s u)
    (valid : Valid bank s.ext.board.tones) :
    Updated caps lane t s.ext.board.tones u.ext.board.tones := by
  intro x i
  rw [run.lookup]
  split
  · rename_i included
    obtain ⟨eq,r,h,rfl⟩ := included
    rw [ite_eq_left ⟨eq,(member h).2.2⟩]
  · rename_i absent
    split
    · rename_i enabled
      obtain ⟨rfl,ok⟩ := enabled
      apply valid
      by_cases dirty : dirtyRow (bank.known x) t.rows i
      · exact False.elim (absent ⟨rfl,_,covered t caps x _ i ok dirty,rfl⟩)
      · simpa [dirtyRow] using dirty
    · rfl

/-- Invariant across successive SBG stages before a common port strobe.
An unstaged lane has its original physical slice as the target. -/
structure Staged (caps : RwgCaps) (initial : ToneTable) (bank : StagingBank)
    (current : ToneTable) (target : Fin 128 → Vector Word 11) : Prop where
  valid : Valid bank current
  rows : ∀ (x : Fin 128) (i : Fin 11), current[i][x] =
    if ToneSpec.rowWritable caps i then (target x)[i] else initial[i][x]

theorem Staged.start {bank : StagingBank} {table : ToneTable} (caps : RwgCaps) (v : Valid bank table) :
    Staged caps table bank table (slice table) := by
  exact ⟨v,fun x i => by rw [slice_get]; simp⟩

theorem Staged.stage {s u : Machine caps} {initial bank target}
    (st : Staged caps initial bank s.ext.board.tones target)
    (lane : Fin 128) (t : ToneSpec) (run : Runs (t.dirtyRows lane caps (bank.known lane)) s u) :
    Staged caps initial (bank.record lane caps t) u.ext.board.tones
      (fun x => if x = lane then t.rows else target x) := by
  have writes := run.updated st.valid
  refine ⟨st.valid.record caps lane t writes,?_⟩
  intro x i
  rw [writes,st.rows]
  by_cases eq : x = lane <;> by_cases ok : ToneSpec.rowWritable caps i <;> simp [eq,ok]


/-- The exact writes premise of sparse_capture_sound. A forced write on a
cache hit yields the same value here. Its instruction evidence is separate. -/
theorem Staged.writes {initial bank current target}
    (st : Staged caps initial bank current target) (entry : StagingBank)
    (valid : Valid entry initial) (lane : Fin 128) (i : Fin 11) :
    current[i][lane] =
      if ToneSpec.rowWritable caps i && dirtyRow (entry.known lane) (target lane) i then
        (target lane)[i] else (slice initial lane)[i] := by
  rw [st.rows,slice_get]
  by_cases ok : ToneSpec.rowWritable caps i
  · simp only [ok,ite_true,Bool.true_and]
    split
    · rfl
    · rename_i hit
      exact (valid lane i _ (by simpa [dirtyRow] using hit)).symm
  · simp [ok]

theorem Staged.capture {initial bank target} {staged out : RwgState caps}
    (st : Staged caps initial bank staged.tones target) (entry : StagingBank)
    (valid : Valid entry initial) (s : CoreState) (mask value : Word)
    (commit : BoardIO.put s staged sbgAddr mask value = some out)
    (upd : value &&& 0x1111 ≠ 0) (lane : Fin 128)
    (enabled : lane.val % 32 < caps.tonesPerPort) (port : value.getLsbD (4*(lane.val/32))) :
    out.captured[lane] = some (captureTarget caps (slice initial lane) (target lane)) := by
  apply sparse_capture_sound s staged out mask value entry.known (slice initial) target _
    (st.writes entry valid) commit upd lane enabled port
  intro x i v h
  rw [slice_get]
  exact valid x i v h

/-- A strobe does not invalidate the staging table. It samples all
implemented siblings of an enabled port and leaves the rest untouched. -/
theorem Staged.commit {initial bank target} {staged out : RwgState caps}
    (st : Staged caps initial bank staged.tones target)
    (s : CoreState) (mask value : Word) (run : BoardIO.put s staged sbgAddr mask value = some out) :
    Staged caps initial bank out.tones target ∧
    ∀ lane : Fin 128, out.captured[lane] =
      if value &&& 0x1111 ≠ 0 ∧ lane.val % 32 < caps.tonesPerPort ∧ value.getLsbD (4*(lane.val/32))
      then some (captureTarget caps (slice initial lane) (target lane)) else staged.captured[lane] := by
  simp [BoardIO.put,Option.bind_eq_some_iff,guard] at run
  obtain ⟨_,_,_,_,tr,_,rfl⟩ := run
  refine ⟨st,?_⟩
  intro lane
  by_cases upd : value &&& 4369#32 = 0#32
  · simp [upd]
  simp only [ite_eq_right upd]
  by_cases live : lane.val % 32 < caps.tonesPerPort ∧ value.getLsbD (4*(lane.val/32))
  · simp [upd,live.1,live.2]
    apply Vector.ext
    intro i hi
    simpa [captureTarget,slice] using st.rows lane ⟨i,hi⟩
  · simp [upd,live]

/-- Direct peripheral path in allocStmt. Start with Staged.start, extend
with each encoded packet, then use Staged.capture at the port strobe.
The statement starts after any wait inserted before the packet. -/
theorem Staged.lower {s u : Machine caps} {initial bank target}
    (st : Staged caps initial bank s.ext.board.tones target)
    (lane : Fin 128) (t : ToneSpec) (dst : Reg) (p : PeripheralPlan) (im : Array Word)
    (lower : RwgOp.lower caps (.rwgStage lane t) dst (bank.known lane) = some p)
    (code : EncodedAt im s.pc p.words) (bound : s.pc + p.words.length ≤ ichCapacity)
    (run : runBody s p.words = some u) :
    runImage im p.words.length s = some u ∧
      Staged caps initial (bank.record lane caps t) u.ext.board.tones
        (fun x => if x = lane then t.rows else target x) := by
  exact ⟨lower_fetch t lane _ dst p s u im lower code bound run,
    st.stage lane t (lower_runs t lane _ dst p s u lower run)⟩

end RTMQ.Lowering.Rwg
