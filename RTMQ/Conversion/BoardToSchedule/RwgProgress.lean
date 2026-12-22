import RTMQ.Conversion.BoardToSchedule.RwgSparse
import RTMQ.Conversion.ScheduleToMachine.Literal

namespace RTMQ.Lowering.Rwg
open RTMQ.Spec RTMQ.IR
variable {caps : RwgCaps}

private theorem order_bits (v : Word) :
    ((v >>> 25) &&& 7).toNat = (v.extractLsb' 25 3).toNat := by
  have eq : (v >>> 25) &&& 7 = (v.extractLsb' 25 3).zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,BitVec.toNat_setWidth]
    change ((v.toNat >>> 25) &&& 7) = ((v.toNat >>> 25) % 2^3) % 2^32
    exact (Nat.and_two_pow_sub_one_eq_mod _ 3).trans (Nat.mod_eq_of_lt (by omega)).symm
  rw [eq,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]


private theorem reload_bits (v : Word) (n : Nat) :
    v >>> 28 >>> (n+1) = v >>> (29+n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight]
  rw [← Nat.shiftRight_add,show 28+(n+1) = 29+n by omega]

/-- Admission at the tone boundary. Timing and selection are separate. -/
structure Legal (caps : RwgCaps) (r : ToneRow) : Prop where
  enabled : r.lane.val % 32 < caps.tonesPerPort
  writable : ToneSpec.rowWritable caps r.row
  fits : Fits r.row r.value
  ctrl : r.row = 1 ∨ r.row = 6 → validControl caps.maxRampOrder.val r.value

theorem legal_dirty {t : ToneSpec} {r : ToneRow} {lane : Fin 128} {known : KnownRows}
    (ok : t.fitsCaps caps) (enabled : lane.val % 32 < caps.tonesPerPort)
    (mem : r ∈ t.dirtyRows lane caps known) : Legal caps r := by
  obtain ⟨eq,val,w⟩ := member mem
  refine ⟨by rw [eq]; exact enabled,w,dirty_fits _ _ _ _ r mem,?_⟩
  simp only [ToneSpec.fitsCaps,Bool.and_eq_true_iff] at ok
  rw [val]
  rintro (hr|hr) <;> simp only [hr]
  · exact ok.1.1.1.1
  · exact ok.1.1.1.2

private theorem index (i : Fin 11) :
    (0x24 ≤ addr i) ∧ (pofAddr ≤ addr i && addr i ≤ ap3Addr) = true ∧
    (addr i).toNat - pofAddr.toNat = i.val ∧
    ((addr i == fteAddr || addr i == apeAddr) → i = 1 ∨ i = 6) := by
  revert i; decide

private theorem row_class (x : RwgState caps) (i : Fin 11) :
    BoardIO.kind x (addr i) = some .subfile := by
  exact (by decide : ∀ j : Fin 11, BoardIO.kind ({} : RwgState .full) (addr j) = some .subfile) i

private theorem limits (i : Fin 11) (ok : ToneSpec.rowWritable caps i) :
    ((ft0Addr ≤ addr i && addr i ≤ ft3Addr) →
      (addr i).toNat - ft0Addr.toNat ≤ caps.maxRampOrder.val) ∧
    (ap0Addr ≤ addr i → (addr i).toNat - ap0Addr.toNat ≤ caps.maxRampOrder.val) := by
  have h : ∀ (n : Fin 4) (j : Fin 11), ToneSpec.rowWritable ⟨0,n⟩ j →
      ((ft0Addr ≤ addr j && addr j ≤ ft3Addr) → (addr j).toNat - ft0Addr.toNat ≤ n.val) ∧
      (ap0Addr ≤ addr j → (addr j).toNat - ap0Addr.toNat ≤ n.val) := by decide
  exact h caps.maxRampOrder i ok


def setRow (x : RwgState caps) (r : ToneRow) : RwgState caps := {x with tones := store x.tones r}

theorem write_ready (x : RwgState caps) (c : CoreState) (r : ToneRow) (legal : Legal caps r)
    (sel : bank c fteAddr = r.lane.val)
    (time : x.portReady.getD (r.lane.val/32) 0 ≤ c.wallClock) :
    BoardIO.put c x (addr r.row) (-1) r.value = some (setRow x r) := by
  obtain ⟨ge,inside,idx,ctrl⟩ := index r.row
  obtain ⟨f,a⟩ := limits r.row legal.writable
  have ne : (addr r.row == sbgAddr) = false := by
    rw [beq_eq_false_iff_ne]; intro eq
    rw [eq] at ge; contradiction
  have selector : BoardIO.selector x (addr r.row) = fteAddr :=
    (by decide : ∀ i : Fin 11, BoardIO.selector ({} : RwgState .full) (addr i) = fteAddr) r.row
  have bits : (if addr r.row == pofAddr || addr r.row ≥ ap0Addr
      then r.value &&& 0xfffff else r.value) = r.value := by
    split
    · exact legal.fits ‹_›
    · rfl
  simp only [BoardIO.put,ne,Bool.false_eq_true,ite_false]
  split
  · simp only [BoardIO.selector] at selector
    simp only [selector,sel,r.lane.isLt,legal.enabled,ge_iff_le,time,decide_true,Bool.and_self,
      guard,ite_true,idx,getElem?_pos x.tones r.row.val r.row.isLt,bits,bind,pure,Option.bind_some]
    have control := fun h => legal.ctrl (ctrl h)
    simp only [validControl,Bool.and_eq_true_iff] at control
    split <;> try rw [ite_eq_left (f ‹_›),Option.bind_some]
    all_goals split <;> try rw [ite_eq_left (a ‹_›),Option.bind_some]
    all_goals split
    all_goals try rfl
    all_goals
      obtain ⟨⟨orders,ord⟩,reload⟩ := control ‹_›
      simp only [order_bits,orders,ord,reload_bits,reload,ite_true,
        Bool.true_and,Option.bind_some]
      rfl
  · contradiction


theorem select_ready (s : Machine caps) (q : Straight.Ready s) (lane : Fin 128)
    (room : s.pc+1 < ichCapacity) :
    ∃ u, Straight.Transfer s u [select lane] s.ext.board ∧ Selected u lane := by
  obtain ⟨u,h,c⟩ := Straight.choose s q fteAddr (BitVec.ofNat 8 lane.val) (by decide)
    rfl rfl room
  refine ⟨u,h,?_⟩
  simp [Selected,bank,c,Vector.getD]
  omega

theorem write_staged (s : Machine caps) (c : CoreState) (r : ToneRow)
    (legal : Legal caps r) (sel : Selected s r.lane) (cur : c.cursor = s.cursor)
    (time : s.ext.board.portReady.getD (r.lane.val/32) 0 ≤ c.wallClock) :
    BoardIO.put c (BoardIO.stage s.ext.board s.cursor (addr r.row) (r.value.extractLsb' 20 12))
      (addr r.row) (-1) r.value = some (setRow s.ext.board r) := by
  have e := write_ready (BoardIO.stage s.ext.board s.cursor (addr r.row)
    (r.value.extractLsb' 20 12)) c r legal (by unfold bank;rw [cur];exact sel)
    (by simp only [BoardIO.stage]; split <;> exact Nat.le_trans time (by omega))
  unfold setRow at e
  rw [stage_store s r sel] at e
  simp only [BoardIO.stage] at e ⊢
  split <;> rename_i flag <;> simp only [flag,Bool.false_eq_true,↓reduceIte] at e <;> exact e

private theorem ready_wide (s : Machine caps) (q : Straight.Ready s) (r : ToneRow)
    (legal : Legal caps r) (sel : Selected s r.lane)
    (time : s.ext.board.portReady.getD (r.lane.val/32) 0 ≤ s.wallClock)
    (room : s.pc+2 < ichCapacity) :
    ∃ u, Straight.Transfer s u (writeWord (addr r.row) r.value) (setRow s.ext.board r) ∧
      Selected u r.lane := by
  obtain ⟨u,h,c⟩ := Straight.wide s q (addr r.row) r.value
    (by have := (index r.row).1; exact BitVec.le_trans (by decide : 0x18#8 ≤ 0x24) this)
    (row_class _ _) (by decide) (out := setRow s.ext.board r) (row_class _ _) (by
      intro c cur t
      exact write_staged s c r legal sel cur (by omega)) room
  exact ⟨u,h,by unfold Selected bank;rw [c];exact sel⟩

private theorem smallWord (v : Word) (h : v >>> 20 = 0) : 0#12 ++ v.truncate 20 = v := by
  exact Straight.narrow_word v h

theorem row_ready (s : Machine caps) (q : Straight.Ready s) (r : ToneRow) (legal : Legal caps r)
    (sel : r.narrowLiteral = false → r.select = false → Selected s r.lane)
    (time : s.ext.board.portReady.getD (r.lane.val/32) 0 ≤ s.wallClock)
    (room : s.pc+r.words.length < ichCapacity) :
    ∃ u, Straight.Transfer s u r.words (setRow s.ext.board r) ∧ Selected u r.lane := by
  unfold ToneRow.words at room ⊢
  split at room <;> rename_i narrow <;> simp only [narrow,↓reduceIte]
  · change s.pc+2 < _ at room
    obtain ⟨t,a,chosen⟩ := select_ready s q r.lane (by omega)
    have clock : t.wallClock = s.wallClock+1 := a.clock
    have pc : t.pc = s.pc+1 := a.pc
    have v := smallWord r.value (eq_of_beq (Bool.and_eq_true_iff.mp narrow).2)
    obtain ⟨u,b,c⟩ := Straight.narrow t a.ready (addr r.row) (r.value.truncate 20)
      (BitVec.le_trans (by decide : 0x18#8 ≤ 0x24) (index r.row).1)
      (row_class _ _) (by decide) (out := setRow s.ext.board r) (narrow_high t r narrow) (by
        rw [v]
        intro d cur dt
        rw [a.board]
        exact write_ready _ _ _ legal (by unfold bank;rw [cur];exact chosen) (by omega))
      (by omega)
    exact ⟨u,a.append b,by unfold Selected bank;rw [c];exact chosen⟩
  · split at room <;> rename_i flag <;> simp only [flag,↓reduceIte]
    · change s.pc+3 < _ at room
      obtain ⟨t,a,chosen⟩ := select_ready s q r.lane (by omega)
      have clock : t.wallClock = s.wallClock+1 := a.clock
      have pc : t.pc = s.pc+1 := a.pc
      obtain ⟨u,b,c⟩ := ready_wide t a.ready r legal chosen
        (by rw [a.board];omega) (by omega)
      rw [a.board] at b
      exact ⟨u,a.append b,c⟩
    · exact ready_wide s q r legal (sel (Bool.eq_false_iff.mpr narrow)
        (Bool.eq_false_iff.mpr flag)) time room


def applyRows (x : RwgState caps) (rs : List ToneRow) : RwgState caps :=
  {x with tones := rs.foldl store x.tones}

private theorem ready_tail (rs : List ToneRow) (lane : Fin 128) (s : Machine caps)
    (q : Straight.Ready s) (sel : Selected s lane)
    (legal : ∀ r ∈ rs, Legal caps r ∧ r.lane = lane)
    (time : s.ext.board.portReady.getD (lane.val/32) 0 ≤ s.wallClock)
    (room : s.pc+(rs.flatMap ToneRow.words).length < ichCapacity) :
    ∃ u, Straight.Transfer s u (rs.flatMap ToneRow.words) (applyRows s.ext.board rs) ∧
      Selected u lane := by
  induction rs generalizing s with
  | nil => exact ⟨s,⟨rfl,q,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,fun _ _ => ⟨rfl,rfl⟩⟩,sel⟩
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append] at room
    obtain ⟨safe,eq⟩ := legal r (by simp)
    obtain ⟨t,h,next⟩ := row_ready s q r safe (by rw [eq];exact fun _ _ => sel)
      (by rw [eq];exact time) (by omega)
    rw [eq] at next
    obtain ⟨u,g,out⟩ := ih t h.ready next (fun a ha => legal a (by simp [ha]))
      (by rw [h.board,h.clock];exact Nat.le_add_right_of_le time)
      (by rw [h.pc];omega)
    rw [h.board] at g
    exact ⟨u,h.append g,out⟩

/-- This covers both an initial batch and a split batch whose selector
is retained from an earlier slot. -/
theorem batch_ready (r : ToneRow) (rs : List ToneRow) (flag : Bool) (lane : Fin 128)
    (s : Machine caps) (q : Straight.Ready s)
    (legal : ∀ x ∈ r :: rs, Legal caps x ∧ x.lane = lane)
    (sel : r.narrowLiteral = false → flag = false → Selected s r.lane)
    (time : s.ext.board.portReady.getD (lane.val/32) 0 ≤ s.wallClock)
    (room : s.pc+(({r with select := flag} :: rs).flatMap ToneRow.words).length < ichCapacity) :
    ∃ u, Straight.Transfer s u (({r with select := flag} :: rs).flatMap ToneRow.words)
      (applyRows s.ext.board (r :: rs)) ∧ Selected u lane ∧ Runs (r :: rs) s u := by
  rw [List.flatMap_cons,List.length_append] at room
  obtain ⟨safe,eq⟩ := legal r (by simp)
  obtain ⟨t,h,next⟩ := row_ready s q {r with select := flag}
    ⟨safe.enabled,safe.writable,safe.fits,safe.ctrl⟩ sel
    (by change s.ext.board.portReady.getD (r.lane.val/32) 0 ≤ _;rw [eq];exact time) (by omega)
  change Selected t r.lane at next
  rw [eq] at next
  obtain ⟨u,g,out⟩ := ready_tail rs lane t h.ready next (fun a ha => legal a (by simp [ha]))
    (by rw [h.board,h.clock];exact Nat.le_add_right_of_le time)
    (by rw [h.pc];omega)
  rw [h.board] at g
  have both := h.append g
  exact ⟨u,both,out,batch r rs flag s u lane (fun x hx => (legal x hx).2)
    (fun x hx => (legal x hx).1.fits) sel both.steps⟩

theorem stage_ready (s : Machine caps) (q : Straight.Ready s) (lane : Fin 128)
    (t : ToneSpec) (known : KnownRows) (dst : Reg) (p : PeripheralPlan)
    (lower : RwgOp.lower caps (.rwgStage lane t) dst known = some p)
    (time : s.ext.board.portReady.getD (lane.val/32) 0 ≤ s.wallClock)
    (room : s.pc+p.words.length < ichCapacity) :
    ∃ u, Straight.Transfer s u p.words (applyRows s.ext.board (t.dirtyRows lane caps known)) ∧
      Selected u lane ∧ Runs (t.dirtyRows lane caps known) s u := by
  rw [lower_words _ _ _ _ _ _ lower] at room ⊢
  have admit : lane.val % 32 < caps.tonesPerPort ∧ t.fitsCaps caps := by
    simp only [RwgOp.lower,guard,Bool.and_eq_true_iff,decide_eq_true_eq] at lower
    split at lower
    · assumption
    · contradiction
  have legal := fun r (hr : r ∈ t.dirtyRows lane caps known) =>
    And.intro (legal_dirty admit.2 admit.1 hr) (member hr).1
  cases h : t.dirtyRows lane caps known with
  | nil =>
    rw [h] at room
    obtain ⟨u,a,b⟩ := select_ready s q lane room
    exact ⟨u,a,b,.empty (congrArg RwgState.tones a.board)⟩
  | cons r rs =>
    rw [h] at room legal
    exact batch_ready r rs true lane s q legal (by simp) time room

theorem Staged.issue {s : Machine caps} {initial bank target}
    (st : Staged caps initial bank s.ext.board.tones target)
    (q : Straight.Ready s) (lane : Fin 128) (t : ToneSpec) (dst : Reg) (p : PeripheralPlan)
    (lower : RwgOp.lower caps (.rwgStage lane t) dst (bank.known lane) = some p)
    (time : s.ext.board.portReady.getD (lane.val/32) 0 ≤ s.wallClock)
    (room : s.pc+p.words.length < ichCapacity) :
    ∃ u, Straight.Transfer s u p.words (applyRows s.ext.board (t.dirtyRows lane caps (bank.known lane))) ∧
      Selected u lane ∧
      Staged caps initial (bank.record lane caps t) u.ext.board.tones
        (fun x => if x = lane then t.rows else target x) ∧
      ∀ im, EncodedAt im s.pc p.words → runImage im p.words.length s = some u := by
  obtain ⟨u,run,selected,rows⟩ := stage_ready s q lane t _ dst p lower time room
  exact ⟨u,run,selected,st.stage lane t rows,fun im code =>
    (st.lower lane t dst p im lower code (Nat.le_of_lt room) run.steps).1⟩

end RTMQ.Lowering.Rwg
