import Conversion.CatSeqToRTMQ.Device.LocalSequence
import RTMQ.Conversion.BoardToSchedule.RwgSparse

/-! First static RWG stage after an evolving axis or a static preload.
The shadow bounds the live orders. The staging cache describes physical rows,
which can already contain a zero even when a derivative must be reloaded. -/
namespace CatSeq.RampStop
open RTMQ.Spec RTMQ.IR SubM RTMQ.Lowering.Rwg
open RTMQ.RampMath

def control : RampAxis → Fin 11
  | .frequency => 1
  | .amplitude => 6

def coefficient (a : RampAxis) (j : Fin 4) : Fin 11 :=
  match a with
  | .frequency => ⟨2 + j.val, by omega⟩
  | .amplitude => ⟨7 + j.val, by omega⟩

def order (a : RampAxis) (f x : Nat) := match a with
  | .frequency => f
  | .amplitude => x

def steady (a : RampAxis) (m : OutputMode) := match a with
  | .frequency => m.freq.steady
  | .amplitude => m.amp.steady

/-- A supported derivative within the conservative pre-stop shadow. -/
structure Required (caps : RwgCaps) (old : Nat) (j : Fin 4) : Prop where
  positive : 0 < j.val
  supported : j.val ≤ caps.maxRampOrder.val
  live : j.val ≤ old

def Reload (w : Word) (j : Fin 4) : Prop :=
  derivativeOrder w = 0 ∧ w.getLsbD 24 ∧ w.getLsbD (28 + j.val)

def Cleared (a : RampAxis) (j : Fin 4) (rows : Vector Word 11) : Prop :=
  Reload rows[control a] j ∧ rows[coefficient a j] = 0

private theorem orders {j : Fin 4} (h : 0 < j.val) :
    j = ⟨1,by decide⟩ ∨ j = ⟨2,by decide⟩ ∨ j = ⟨3,by decide⟩ := by
  simp only [Fin.ext_iff]
  omega

private theorem control_eq (a : RampAxis) (t : ToneSpec) :
    t.rows[control a] = (match a with | .frequency => t.fte | .amplitude => t.ape) := by
  cases a <;> rfl

private theorem coeff_eq (a : RampAxis) (t : ToneSpec) {j : Fin 4} (pos : 0 < j.val) :
    t.rows[coefficient a j] = (match a with
      | .frequency => if j.val = 1 then t.ft1 else if j.val = 2 then t.ft2 else t.ft3
      | .amplitude => (if j.val = 1 then t.ap1 else if j.val = 2 then t.ap2 else t.ap3).zeroExtend 32) := by
  cases a <;> rcases orders pos with rfl | rfl | rfl <;> rfl

theorem stop_reload {ctrl : Word} {n : Nat} {j : Fin 4}
    (static : derivativeOrder ctrl = 0) (pos : 0 < j.val) (hle : j.val ≤ n) :
    Reload (stopDerivatives ctrl n) j := by
  have nz : n ≠ 0 := by omega
  have hlt : 28 + j.val < 32 := by omega
  have hge : ¬28 + j.val < 29 := by omega
  have lt : 28 + j.val - 29 < n := by omega
  simp [Reload,stopDerivatives,nz,derivativeOrder,BitVec.getLsbD_ofNat,hlt,hge,lt,
    show 28 + j.val - 29 < 32 by omega] at static ⊢
  exact static

/-- The order written back by stageTone covers evolving controls and every
nonzero coefficient in the staged image, including static-order preloads. -/
theorem tracks (a : RampAxis) (s : SbgShadow r) (t : ToneSpec) (m : OutputMode) (j : Fin 4)
    (pos : 0 < j.val)
    (live : j.val ≤ derivativeOrder t.rows[control a] ∨ t.rows[coefficient a j] ≠ 0 ∨
      (steady a m = false ∧ j.val ≤ order a s.active.axes.1.order s.active.axes.2.order)) :
    j.val ≤ order a (s.rawAxes t m).1.order (s.rawAxes t m).2.order := by
  rw [control_eq,coeff_eq a t pos] at live
  cases a <;> rcases orders pos with rfl | rfl | rfl <;>
    simp [steady,order,SbgShadow.rawAxes,SbgAxis.record,SbgAxis.nextOrder] at live ⊢ <;> grind

/-- A missing wire starts with the SBG default. Local stages use the
order lookup independently of tone knowledge (also after a branch join).
These bounds apply to explicit sets. Operations requiring a known source
reject an absent tone before staging. -/
theorem unknown_orders (r : Rig) (a : RampAxis) (caps : RwgCaps) (j : Fin 4)
    (pos : 0 < j.val) (supported : j.val ≤ caps.maxRampOrder.val)
    (sh : FunctionOperands) (idx : Fin 128) (missing : sh.active[idx]? = none) :
    let s := ({} : WireState r).sbg
    let axes := (sh.frame idx).axes
    Required caps (order a s.active.axes.1.order s.active.axes.2.order) j ∧
      Required caps (order a axes.1.order axes.2.order) j := by
  unfold FunctionOperands.frame
  rw [missing]
  have r : Required caps 3 j := ⟨pos,supported,by omega⟩
  cases a <;> exact ⟨r,r⟩

theorem zero_order {ctrl : Word} (h : ctrl.extractLsb' 25 3 = 0) :
    derivativeOrder ctrl = 0 := by
  have first := congrArg (·.getLsbD 0) h
  have second := congrArg (·.getLsbD 1) h
  have third := congrArg (·.getLsbD 2) h
  simp [derivativeOrder] at first second third ⊢
  simp [first,second,third]

theorem stage_clears (a : RampAxis) (s : SbgShadow r) (caps : RwgCaps)
    (t : ToneSpec) (m : OutputMode) (j : Fin 4)
    (req : Required caps (order a s.active.axes.1.order s.active.axes.2.order) j)
    (stop : steady a m)
    (agrees : steady a m == (t.rows[control a].extractLsb' 25 3 == 0)) :
    Cleared a j (s.stageSpec caps t m).rows := by
  have static := zero_order (ctrl := t.rows[control a]) (by simpa [stop] using agrees)
  have le : j.val ≤ rampClearOrder caps (order a s.active.axes.1.order s.active.axes.2.order) (steady a m) := by
    simp only [rampClearOrder,stop,ite_true]
    exact Nat.le_min.mpr ⟨req.supported,req.live⟩
  constructor
  · have h := stop_reload static req.positive le
    cases a <;> exact h
  · rw [coeff_eq a _ req.positive]
    cases a <;> rcases orders req.positive with rfl | rfl | rfl <;>
      simp [order,steady] at le <;>
      simp [SbgShadow.stageSpec,le]

/-- Only an already static, reload-enabled control with a known zero row
can justify eliding the explicit clear. A coefficient cache hit alone cannot. -/
def AlreadyClear (known : KnownRows) (a : RampAxis) (j : Fin 4) : Prop :=
  known[coefficient a j] = some 0 ∧
    (known[control a]).any (fun w => derivativeOrder w == 0 && w.getLsbD (28+j.val))

private theorem writable (a : RampAxis) {caps : RwgCaps} {j : Fin 4}
    (supported : j.val ≤ caps.maxRampOrder.val) :
    ToneSpec.rowWritable caps (coefficient a j) := by
  cases a <;> simp [ToneSpec.rowWritable,coefficient,supported]

private theorem enumerated : ∀ i : Fin 11, i ∈ ([0,7,1,2,3,4,5,6,8,9,10] : List (Fin 11)) := by
  decide

theorem required_write (a : RampAxis) (j : Fin 4) (t : ToneSpec) (caps : RwgCaps)
    (lane : Fin 128) (known : KnownRows) (pos : 0 < j.val)
    (supported : j.val ≤ caps.maxRampOrder.val) (clear : Cleared a j t.rows)
    (needed : ¬AlreadyClear known a j) :
    (⟨lane,coefficient a j,0,false⟩ : ToneRow) ∈ t.dirtyRows lane caps known := by
  simp only [ToneSpec.dirtyRows,List.mem_map,List.mem_filter]
  refine ⟨coefficient a j, ⟨?_,?_⟩,?_⟩
  · exact enumerated _
  · obtain ⟨⟨static,_,bit⟩,zero⟩ := clear
    refine Bool.and_eq_true_iff.mpr ⟨writable a supported,?_⟩
    unfold AlreadyClear at needed
    by_cases hit : known[coefficient a j] = some 0
    · have prev := mt (And.intro hit) needed
      refine Bool.or_eq_true_iff.mpr (.inr ?_)
      rw [zero]
      simp only [Bool.and_eq_true_iff,beq_iff_eq,Bool.not_eq_true']
      have h := Bool.eq_false_iff.mpr prev
      cases a <;> rcases orders pos with rfl | rfl | rfl <;>
        exact ⟨⟨⟨⟨rfl,static⟩,bit⟩,h⟩,trivial⟩
    · exact Bool.or_eq_true_iff.mpr (.inl (by simp [dirtyRow,zero]; exact hit))
  · rw [clear.2]

/-- The sparse emitter's execution obligation for a single lane up to the
next commit. Selector execution and scheduling are separate from this proof. -/
structure AppliesRows (lane : Fin 128) (rows : List ToneRow) (prior : Vector Word 11)
    (staged : ToneTable) : Prop where
  written : ∀ r ∈ rows, staged[r.row][r.lane] = r.value
  skipped : ∀ i : Fin 11, (∀ r ∈ rows, r.row ≠ i) → staged[i][lane] = prior[i]

theorem stage_row (t : ToneSpec) (caps : RwgCaps) (lane : Fin 128) (known : KnownRows)
    (prior : Vector Word 11) (staged : ToneTable)
    (valid : ∀ i : Fin 11, ∀ v, known[i] = some v → prior[i] = v)
    (effect : AppliesRows lane (t.dirtyRows lane caps known) prior staged)
    (i : Fin 11) (ok : ToneSpec.rowWritable caps i) :
    staged[i][lane] = t.rows[i] := by
  by_cases h : ∃ r ∈ t.dirtyRows lane caps known, r.row = i
  · obtain ⟨r,mem,rfl⟩ := h
    have written := effect.written r mem
    obtain ⟨rfl,val,_⟩ := member mem
    exact written.trans val
  · rw [effect.skipped i (fun r mem eq => h ⟨r,mem,eq⟩)]
    by_cases dirty : dirtyRow known t.rows i
    · exact False.elim (h ⟨_,covered t caps lane known i ok dirty,rfl⟩)
    · exact valid i _ (by simpa [dirtyRow] using dirty)

private theorem capture (a : RampAxis) (j : Fin 4) (s : CoreState)
    (staged out : RwgState caps) (mask value : Word) (lane : Fin 128)
    (enabled : lane.val % 32 < caps.tonesPerPort)
    (port : value.getLsbD (4*(lane.val/32))) (upd : value &&& 0x1111 ≠ 0)
    (run : BoardIO.put s staged sbgAddr mask value = some out)
    (ctrl : Reload staged.tones[control a][lane] j)
    (zero : staged.tones[coefficient a j][lane] = 0) :
    ∃ rows, out.captured[lane] = some rows ∧ Cleared a j rows := by
  rw [capture_on_commit s staged out mask value lane enabled port upd run]
  refine ⟨_,rfl,?_⟩
  unfold Cleared
  have sample (i : Fin 11) : (Vector.ofFn fun r : Fin 11 => staged.tones[r][lane])[i] =
      staged.tones[i][lane] := by
    simp
  rw [sample,sample]
  exact ⟨ctrl,zero⟩

/-- Apply to the first steady target from either frontend. The conclusion
concerns sampled digital words, with no claim about analog settling. -/
theorem first_static_capture (a : RampAxis) (j : Fin 4) (t : ToneSpec)
    (s : CoreState) (staged out : RwgState caps) (mask value : Word)
    (lane : Fin 128) (known : KnownRows) (prior : Vector Word 11)
    (supported : j.val ≤ caps.maxRampOrder.val) (clear : Cleared a j t.rows)
    (valid : ∀ i : Fin 11, ∀ v, known[i] = some v → prior[i] = v)
    (effect : AppliesRows lane (t.dirtyRows lane caps known) prior staged.tones)
    (enabled : lane.val % 32 < caps.tonesPerPort)
    (port : value.getLsbD (4*(lane.val/32))) (upd : value &&& 0x1111 ≠ 0)
    (run : BoardIO.put s staged sbgAddr mask value = some out) :
    ∃ rows, out.captured[lane] = some rows ∧ Cleared a j rows := by
  have row := stage_row t caps lane known prior staged.tones valid effect
  apply capture a j s staged out mask value lane enabled port upd run
  · rw [row (control a) (by cases a <;> rfl)]
    exact clear.1
  · rw [row _ (writable a supported)]
    exact clear.2

theorem local_tracks (ctrl : Word) (old : Nat) (j : Fin 4)
    (evolving : derivativeOrder ctrl ≠ 0)
    (live : j.val ≤ derivativeOrder ctrl ∨ j.val ≤ old) :
    j.val ≤ SbgAxis.nextOrder ctrl old := by
  simp [SbgAxis.nextOrder,evolving]
  omega

/-- Static local Coeff uses the default control and a literal zero slope.
Only the frequency axis can add the phase-reset bit. -/
theorem local_reload {caps : RwgCaps} {old : Nat} {j : Fin 4}
    (req : Required caps old j) (reset : Bool) :
    Reload (stopDerivatives 0x11000000 (rampClearOrder caps old true) |||
      (if reset then 16 else 0)) j := by
  have le : j.val ≤ rampClearOrder caps old true := Nat.le_min.mpr ⟨req.supported,req.live⟩
  have raw := stop_reload (ctrl := 0x11000000) (by rfl) req.positive le
  cases reset <;> rcases orders req.positive with rfl | rfl | rfl <;>
    simp [Reload,derivativeOrder] at raw ⊢ <;> exact raw

theorem step_reload (prior : SbgAxis) (target : Option (Word × BitVec 20))
    (reset : Bool) {caps : RwgCaps} {j : Fin 4} (req : Required caps prior.order j) :
    Reload (prior.step caps target 0x11000000 reset).control j := by
  have live := Nat.ne_of_gt (Nat.lt_of_lt_of_le req.positive req.live)
  simpa [SbgAxis.step,SbgAxis.record,captureControl,axisReload,live,derivativeOrder]
    using local_reload req reset

theorem local_literal (a : RampAxis) (caps : RwgCaps) (oldF oldA : SbgAxis)
    (fBase aBase : Option (Word × BitVec 20))
    (fc ac f0 f1 a0 a1 phase : Word) (reset : Bool) (j : Fin 4)
    (req : Required caps (order a oldF.order oldA.order) j)
    (stop : match a with
      | .frequency => fc = 0x11000000 ∧ f1 = 0
      | .amplitude => ac = 0x11000000 ∧ a1 = 0) :
    Cleared a j (stageLiteral
      (oldF.step caps fBase fc reset).control
      (oldA.step caps aBase ac false).control
      f0 f1 a0 a1 phase).rows := by
  constructor
  · rw [control_eq]
    cases a
    · obtain ⟨rfl,rfl⟩ := stop
      exact step_reload oldF fBase reset req
    · obtain ⟨rfl,rfl⟩ := stop
      exact step_reload oldA aBase false req
  · rw [coeff_eq a _ req.positive]
    cases a <;> obtain ⟨rfl,rfl⟩ := stop <;> rcases orders req.positive with rfl | rfl | rfl <;> rfl

/-- All and only selected derivatives have payloads. This includes
upper reload bits retained from an earlier known-zero capture. -/
theorem dynamic_selected (axis : SbgAxis) (slope base : Operand)
    (j : Fin 4) (positive : 0 < j.val) :
    (axis.operands slope base)[j] =
      if axis.control.getLsbD (28 + j.val) then
        some (if j.val == 1 then slope else .literal 0)
      else none := by
  rcases orders positive with rfl | rfl | rfl <;> rfl

theorem local_dynamic (prior : SbgAxis) (target : Option (Word × BitVec 20))
    (reset : Bool) (base : Operand) {caps : RwgCaps} {j : Fin 4}
    (req : Required caps prior.order j) :
    let axis := prior.step caps target 0x11000000 reset
    Reload axis.control j ∧ (axis.operands (.literal 0) base)[j] = some (.literal 0) := by
  have h := step_reload prior target reset req
  refine ⟨h,?_⟩
  rw [dynamic_selected _ _ _ j req.positive, ite_eq_left h.2.2]
  simp

/-- In a mixed/register stage the static axis still emits both literal
writes, irrespective of the other axis or the source of the base value. -/
theorem dynamic_rows (a : RampAxis) (j : Fin 4) (t : RwgDynTone) (ctrl : Word)
    (controlWord : match a with
      | .frequency => t.writeFte ∧ t.fteBase = ctrl ∧ t.freqScale = none
      | .amplitude => t.writeApe ∧ t.apeBase = ctrl ∧ t.ampScale = none)
    (zero : (match a with | .frequency => t.ft | .amplitude => t.ap)[j] = some (.literal 0)) :
    (pofAddr + BitVec.ofNat 8 (control a).val,ToneValue.control ctrl none) ∈ t.rows ∧
    (pofAddr + BitVec.ofNat 8 (coefficient a j).val,ToneValue.data (.literal 0)) ∈ t.rows := by
  cases a <;> obtain ⟨on,rfl,sc⟩ := controlWord <;>
    simp only [RwgDynTone.rows,Id.run,pure,on,ite_true,sc,List.mem_append,List.mem_singleton,
      List.mem_filterMap]
  · refine ⟨.inl (.inl (.inl (.inr rfl))),.inl (.inl (.inr ⟨j,by simp,?_⟩))⟩
    change t.ft[j] = _ at zero
    rw [zero]
    have addr : ∀ i : Fin 4, ft0Addr + BitVec.ofNat 8 i.val = pofAddr + BitVec.ofNat 8 (2+i.val) := by decide
    rw [addr]; rfl
  · refine ⟨.inl (.inr rfl),.inr ⟨j,by simp,?_⟩⟩
    change t.ap[j] = _ at zero
    rw [zero]
    have addr : ∀ i : Fin 4, ap0Addr + BitVec.ofNat 8 i.val = pofAddr + BitVec.ofNat 8 (7+i.val) := by decide
    rw [addr]; rfl


/-- A dynamic stage bypasses dirtyRows. Its unscaled controls and literal
zeros must reach the addressed lane before the first commit. -/
theorem dynamic_capture (a : RampAxis) (j : Fin 4) (t : RwgDynTone) (ctrl : Word)
    (s : CoreState) (staged out : RwgState caps) (mask value : Word)
    (reload : Reload ctrl j)
    (rows : (pofAddr + BitVec.ofNat 8 (control a).val,ToneValue.control ctrl none) ∈ t.rows ∧
      (pofAddr + BitVec.ofNat 8 (coefficient a j).val,ToneValue.data (.literal 0)) ∈ t.rows)
    (writesControl : ∀ (i : Fin 11) w,
      (pofAddr + BitVec.ofNat 8 i.val,ToneValue.control w none) ∈ t.rows →
      staged.tones[i][t.sbg] = w)
    (writesZero : ∀ i : Fin 11,
      (pofAddr + BitVec.ofNat 8 i.val,ToneValue.data (.literal 0)) ∈ t.rows →
      staged.tones[i][t.sbg] = 0)
    (enabled : t.sbg.val % 32 < caps.tonesPerPort)
    (port : value.getLsbD (4*(t.sbg.val/32))) (upd : value &&& 0x1111 ≠ 0)
    (run : BoardIO.put s staged sbgAddr mask value = some out) :
    ∃ sampled, out.captured[t.sbg] = some sampled ∧ Cleared a j sampled := by
  apply capture a j s staged out mask value t.sbg enabled port upd run
  · rw [writesControl _ ctrl rows.1]
    exact reload
  · exact writesZero _ rows.2

/-- Every requested zero derivative uses the wide encoding, including when
it is the first row and needs its own bank selector. -/
theorem zero_pair (a : RampAxis) (j : Fin 4) (pos : 0 < j.val)
    (lane : Fin 128) (select : Bool) :
    let addr := pofAddr + BitVec.ofNat 8 (coefficient a j).val
    (ToneRow.mk lane (coefficient a j) 0 select).words =
      (if select then [Instr.sfs fteAddr (.direct (BitVec.ofNat 8 lane.val))] else []) ++
        [.chi addr 0,.clo addr 0 .next] := by
  cases a <;> rcases orders pos with rfl | rfl | rfl <;> cases select <;>
    simp [ToneRow.words,ToneRow.narrowLiteral,coefficient,writeWord] <;> rfl

/-- Composition for the first steady CompileM stage. The same order requirement
makes both claims: the emitter requests a zero unless already clear, and
the next successful commit samples the requested reload and zero. -/
theorem seq_stop (a : RampAxis) (j : Fin 4) (shadow : SbgShadow r) (spec : ToneSpec)
    (mode : OutputMode) (s : CoreState) (staged out : RwgState caps) (mask value : Word)
    (lane : Fin 128) (known : KnownRows) (prior : Vector Word 11)
    (req : Required caps (order a shadow.active.axes.1.order shadow.active.axes.2.order) j)
    (stop : steady a mode)
    (agrees : steady a mode == (spec.rows[control a].extractLsb' 25 3 == 0))
    (valid : ∀ i : Fin 11, ∀ v, known[i] = some v → prior[i] = v)
    (effect : AppliesRows lane ((shadow.stageSpec caps spec mode).dirtyRows lane caps known)
      prior staged.tones)
    (enabled : lane.val % 32 < caps.tonesPerPort)
    (port : value.getLsbD (4*(lane.val/32))) (upd : value &&& 0x1111 ≠ 0)
    (run : BoardIO.put s staged sbgAddr mask value = some out) :
    (¬AlreadyClear known a j → (⟨lane,coefficient a j,0,false⟩ : ToneRow) ∈
      (shadow.stageSpec caps spec mode).dirtyRows lane caps known) ∧
    ∃ rows, out.captured[lane] = some rows ∧ Cleared a j rows := by
  have clear := stage_clears a shadow caps spec mode j req stop agrees
  exact ⟨required_write a j _ caps lane known req.positive req.supported clear,
    first_static_capture a j _ s staged out mask value lane known prior req.supported
      clear valid effect enabled port upd run⟩

/-- Derive the staging premise of seq_stop from execution of the scheduled
rows. For a direct peripheral plan, lower_runs constructs this witness. -/
theorem AppliesRows.of_run {s u : Machine caps} {t : ToneSpec} {lane : Fin 128}
    {known : KnownRows} (run : Runs (t.dirtyRows lane caps known) s u) :
    AppliesRows lane (t.dirtyRows lane caps known) (slice s.ext.board.tones lane)
      u.ext.board.tones := by
  constructor
  · intro r h
    obtain ⟨eq,val,_⟩ := member h
    rw [run.lookup,ite_eq_left ⟨eq,r,h,rfl⟩,val]
  · intro i absent
    rw [run.lookup,slice_get]
    exact ite_eq_right (fun ⟨_,r,h,eq⟩ => absent r h eq)

/-- A mandatory derivative clear is present as adjacent CHI/CLO words
in the actual peripheral plan, even if the staging cache already holds zero. -/
theorem lower_zero_pair (a : RampAxis) (j : Fin 4) (t : ToneSpec) (caps : RwgCaps)
    (lane : Fin 128) (known : KnownRows) (pos : 0 < j.val)
    (supported : j.val ≤ caps.maxRampOrder.val) (clear : Cleared a j t.rows)
    (needed : ¬AlreadyClear known a j) (dst : Reg) (p : PeripheralPlan)
    (lower : RwgOp.lower caps (.rwgStage lane t) dst known = some p) :
    ∃ pre post : List Instr, p.words = pre ++ writeWord (addr (coefficient a j)) 0 ++ post := by
  have mem := required_write a j t caps lane known pos supported clear needed
  obtain ⟨pre,flag,post,h⟩ := packet_member lane _ _ mem
  rw [lower_words _ _ _ _ _ _ lower,h]
  refine ⟨pre ++ (if flag then [select lane] else []),post,?_⟩
  have pair := zero_pair a j pos lane flag
  change (ToneRow.mk lane (coefficient a j) 0 flag).words =
    (if flag then [select lane] else []) ++ writeWord (addr (coefficient a j)) 0 at pair
  simp only [pair,List.append_assoc]

/-- For a fragmented schedule the actual row execution, including the
optional inline selector, contains the required zero pair. -/
theorem executed_zero_pair {s u : Machine caps} (a : RampAxis) (j : Fin 4)
    (t : ToneSpec) (lane : Fin 128) (known : KnownRows) (pos : 0 < j.val)
    (supported : j.val ≤ caps.maxRampOrder.val) (clear : Cleared a j t.rows)
    (needed : ¬AlreadyClear known a j) (run : Runs (t.dirtyRows lane caps known) s u) :
    ∃ entry v : Machine caps, Selected entry lane ∧
      RTMQ.Lowering.runBody entry (writeWord (addr (coefficient a j)) 0) = some v := by
  have mem := required_write a j t caps lane known pos supported clear needed
  obtain ⟨entry,v,flag,step,ready⟩ := run.contains _ mem
  have pair := zero_pair a j pos lane flag
  change (ToneRow.mk lane (coefficient a j) 0 flag).words =
    (if flag then [select lane] else []) ++ writeWord (addr (coefficient a j)) 0 at pair
  rw [pair] at step
  cases flag
  · have wide : (ToneRow.mk lane (coefficient a j) 0 false).narrowLiteral = false := by
      cases a <;> rcases orders pos with rfl | rfl | rfl <;> rfl
    exact ⟨entry,v,ready wide rfl,step⟩
  · change (stepInstr entry (select lane)).bind _ = some v at step
    obtain ⟨picked,h,tail⟩ := Option.bind_eq_some_iff.mp step
    exact ⟨picked,v,(select_step _ _ lane h).1,tail⟩

/-- A nonzero physical derivative cannot count as a staging hit.
The incoming shadow may be the conservative result of a branch or retry.
The same execution witnesses the zero pair and the next port sample. -/
theorem stop_live {s u : Machine caps} {bank : StagingBank}
    (a : RampAxis) (j : Fin 4) (shadow actual : SbgShadow r) (spec : ToneSpec)
    (mode : OutputMode) (core : CoreState) (out : RwgState caps) (mask value : Word)
    (lane : Fin 128) (covers : shadow.covers actual)
    (req : Required caps (order a actual.active.axes.1.order actual.active.axes.2.order) j)
    (stop : steady a mode)
    (agrees : steady a mode == (spec.rows[control a].extractLsb' 25 3 == 0))
    (valid : Valid bank s.ext.board.tones)
    (live : s.ext.board.tones[coefficient a j][lane] ≠ 0)
    (exec : Runs ((shadow.stageSpec caps spec mode).dirtyRows lane caps (bank.known lane)) s u)
    (enabled : lane.val % 32 < caps.tonesPerPort)
    (port : value.getLsbD (4*(lane.val/32))) (upd : value &&& 0x1111 ≠ 0)
    (commit : BoardIO.put core u.ext.board sbgAddr mask value = some out) :
    (∃ entry v : Machine caps, Selected entry lane ∧
      RTMQ.Lowering.runBody entry (writeWord (addr (coefficient a j)) 0) = some v) ∧
    (∃ rows, out.captured[lane] = some rows ∧ Cleared a j rows) ∧
    Valid (bank.record lane caps (shadow.stageSpec caps spec mode)) out.tones := by
  have need : Required caps (order a shadow.active.axes.1.order shadow.active.axes.2.order) j := by
    simp [SbgShadow.covers] at covers
    refine ⟨req.positive,req.supported,Nat.le_trans req.live ?_⟩
    cases a
    · exact covers.1.2
    · exact covers.2
  have miss : ¬ AlreadyClear (bank.known lane) a j :=
    fun hit => live (valid _ _ _ hit.1)
  have clear := stage_clears a shadow caps spec mode j need stop agrees
  have sample := seq_stop a j shadow spec mode core u.ext.board out mask value lane
    (bank.known lane) (slice s.ext.board.tones lane) need stop agrees
    (by intro i v h; rw [slice_get]; exact valid lane i v h) (.of_run exec) enabled port upd commit
  have staged := (Staged.start caps valid).stage lane _ exec
  exact ⟨executed_zero_pair a j _ lane _ need.positive need.supported clear miss exec,
    sample.2,(staged.commit core mask value commit).1.valid⟩

end CatSeq.RampStop
