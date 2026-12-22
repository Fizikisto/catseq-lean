import Conversion.CatSeqToRTMQ.Host.Island

namespace CatSeq.Source.Mono
open Template RTMQ.IR RTMQ.Spec RTMQ.Lowering
variable {s : Schema} {c : Syscall.WidthCall rack s} {b : Binding s}

abbrev PulseWire (s : Schema) := ProjectedWrite rack s .master
abbrev PulseRow (s : Schema) := Device.Row (Time s) (PulseWire s) .master

private theorem separated {x y : PulseRow s} (no : x.timed.kind ≠ .commit)
    (no' : y.timed.kind ≠ .commit)
    {ys} (h : Device.Grouping (r := rack) 0 (physicalClock s) [x,y] ys) :
    ys = [x,y] ∨ ys = [y,x] := by
  induction h with
  | start perm =>
    rename_i ys
    cases ys with
    | nil => have := perm.length_eq; simp at this
    | cons a rest =>
      have ha := perm.mem_iff.mp (List.mem_cons_self (a := a) (l := rest))
      simp at ha
      rcases ha with rfl | rfl
      · left; simp_all
      · right
        have := perm.trans (List.Perm.swap _ _ [])
        simp_all
  | @join a b z left right _ joined ih =>
    cases joined with
    | commit _ _ ka _ =>
      have mem : a ∈ [x,y] := by
        rcases ih with eq | eq
        · rw [← eq];simp
        · have : a ∈ [y,x] := by rw [← eq];simp
          simp at this ⊢;exact this.symm
      simp at mem
      rcases mem with rfl|rfl <;> contradiction


variable {entry exit : BoardCarry rack s} {t : UserTrace rack {schema := s} (Time s)}
  {p : MasterPulse rack} {start width : Time s} {domain : Field} {reentry : Nat}

theorem bound_width (ok : Syscall.WidthCall.ofTime p domain width start reentry = .ok c)
    (b : Binding s) : c.profile = p ∧ c.width = width ∧ c.reentry = reentry ∧
      c.start = start ∧ 0 < (width.eval b).cycles ∧ p.calibrated := by
  simp only [Syscall.WidthCall.ofTime,Transport.selectWidth,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i fit
  split at ok <;> try contradiction
  rename_i valid
  cases ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at fit valid
  refine ⟨rfl,rfl,rfl,rfl,?_,valid.2⟩
  have bounds : width.lower.cycles ≤ (width.eval b).cycles := (width.eval_bounds b).1
  omega

private theorem single (i : BoardId rack) : i = 0 := by
  apply Fin.ext
  have h : i.val < 1 := i.isLt
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)

def pulsePair (c : Syscall.WidthCall rack s) :=
  BoardSelection.edges (r := rack) 0 c.profile (single _) 0 c.start c

theorem selection {ws}
    (src : t.events = [(.widthCall p domain width reentry,start)]) (b : Binding s)
    (proj : BoardProjection (r := rack) 0 t entry ws exit) :
    ∃ c, Syscall.WidthCall.ofTime p domain width start reentry = .ok c ∧ ws = pulsePair c := by
  obtain ⟨raw,logical,a,⟨_,run⟩,_,_,_,collected,_,ord⟩ := proj
  have arr := a.masterGroups.1
  have seq := (ord b).1
  rw [src] at run
  cases run with
  | next head tail =>
    cases tail
    cases head with
    | away other =>
      have eq : p.board = 0 := single _
      exact False.elim (other (congrArg some eq))
    | @call _ _ _ _ _ _ c _ _ _ bound =>
      obtain ⟨profile,wide,_,atStart,positive,_⟩ := bound_width bound b
      refine ⟨_,bound,?_⟩

      subst p start width
      simp only [BoardSelection.edges,List.append_nil,List.map_cons,List.map_nil] at arr
      rcases separated (by intro e;cases e) (by intro e;cases e) arr with same | rev
      · rw [same] at collected
        apply (Except.ok.inj (Eq.trans (by rfl) collected)).symm
      · rw [rev] at seq
        simp at seq
        change ((c.finish - Time.fixed ⟨0⟩).eval b).cycles ≤
          ((c.start - Time.fixed ⟨0⟩).eval b).cycles at seq
        rw [Time.eval_sub,Time.eval_sub,(c.shift b).1,Time.eval_fixed] at seq
        change (c.start.eval b).cycles + (c.width.eval b).cycles - 0 ≤
          (c.start.eval b).cycles - 0 at seq
        omega


variable {entry : BoardId rack → BoardCarry rack s} {a : Island rack s}
    {p : MasterPulse rack} {start width : Time s} {domain : Field} {reentry : Nat}

def rise (c : Syscall.WidthCall rack s) (b : Binding s) : Edit :=
  ⟨(c.start.eval b).cycles,c.profile.mask,c.profile.mask⟩

def fall (c : Syscall.WidthCall rack s) (b : Binding s) : Edit :=
  ⟨(c.start.eval b).cycles+(c.width.eval b).cycles,c.profile.mask,0⟩

def lead (c : Syscall.WidthCall rack s) (b : Binding s) :=
  max (max (max 0 (1-(fall c b).offset)) (0-(c.issue.eval b).cycles)) (0-(rise c b).offset)

def drainAt (c : Syscall.WidthCall rack s) (b : Binding s) (cursor : Int) :=
  max (max (max cursor ((fall c b).offset+1)) (c.release.eval b).cycles) ((rise c b).offset+1)

theorem pair_delivery (b : Binding s)
    (placed : a.Placed entry 0)
    (src : a.trace.events = [(.widthCall p domain width reentry,start)])
    (up : (Edit.mk 0 p.mask p.mask).small) (down : (Edit.mk 0 p.mask 0).small) :
    ∃ c high low proof, Syscall.WidthCall.ofTime p domain width start reentry = .ok c ∧
      a.boards 0 = [high,low] ∧ a.reservations 0 = [.invoke c high low proof] ∧
      high.issue = c.risingIssue ∧ low.issue = c.fallingIssue ∧
      (∀ x, c.release.eval x ≤ a.finish.eval x) ∧
      Tagged high.call b high (rise c b) ∧ Tagged low.call b low (fall c b) ∧
      high.plan = MasterOp.lower (.ttlWrite c.profile.mask c.profile.mask) 19 ∧
      low.plan = MasterOp.lower (.ttlWrite c.profile.mask 0) 19 ∧
      (a.origin.eval b).cycles = lead c b ∧
      (a.finish.eval b).cycles = drainAt c b (a.trace.cursor.eval b).cycles := by
  obtain ⟨ws,_,proj,_⟩ := id placed
  obtain ⟨c,bound,rfl⟩ := selection src b proj
  obtain ⟨profile,_,_,_,_,_⟩ := bound_width bound b
  subst p
  unfold pulsePair BoardSelection.edges at proj
  dsimp only at proj
  have diff (x : Time s) : ((x-Time.fixed ⟨0⟩).eval b).cycles = (x.eval b).cycles := by
    rw [Time.eval_sub,Time.eval_fixed]
    exact Int.sub_zero _
  have stop : (c.finish.eval b).cycles = (c.start.eval b).cycles+(c.width.eval b).cycles :=
    congrArg Duration.cycles (c.shift b).1
  obtain ⟨high,low,pair,hi,lo,_,_,ph,pl,plans,eq,roll,env⟩ :=
    delivered_pair placed (b := b) (c := c) (e := rise c b) (f := fall c b) proj
      ⟨diff c.start,rfl,rfl,rfl,rfl,up⟩
      ⟨(diff c.finish).trans stop,stop,rfl,rfl,rfl,down⟩
  obtain ⟨proof,reserved,eq1,eq2,safe⟩ := reserved_pair placed pair hi.2.2.2.2.1 lo.2.2.2.2.1
  have pos := (bound_width bound b).2.2.2.2.1
  have wide := (bound_width bound b).2.1
  obtain ⟨early,late⟩ := pair_window (a := a) eq env hi lo
    (by simp [rise,fall,wide];omega)
  have zero : (a.shift.eval b).cycles = 0 := by
    unfold preRoll at roll
    rw [src,List.foldlM_cons] at roll
    obtain ⟨z,h,roll⟩ := Block.bind_ok roll
    unfold rollStep at h
    simp at h
    cases h
    change Time.maximum "pre-roll" (.fixed ⟨0⟩) [] = .ok a.shift at roll
    have same := Time.maximum_sound roll b
    simpa using same.symm
  rw [zero] at early
  simp [List.max?,List.foldl] at early late
  exact ⟨c,high,low,proof,bound,pair,reserved,eq1,eq2,safe,by rw [hi.2.2.2.2.1];exact hi,
    by rw [lo.2.2.2.2.1];exact lo,ph,pl,by unfold lead;omega,by unfold drainAt;omega⟩


theorem pair_inline {high low : Packet rack s} (pair : a.boards 0 = [high,low])
    {proof : PulsePlacement c high low} (res : a.reservations 0 = [.invoke c high low proof])
    (hi : Tagged high.call b high (rise c b)) (lo : Tagged low.call b low (fall c b)) :
    Inline b (a.finish.eval b).cycles (a.stream 0).2.drain (-(a.origin.eval b).cycles)
      (a.stream 0).2.steps.toList [rise c b,fall c b] ∧
      ∃ g, (a.stream 0).1.steps[0]? = some (g,.invoke c high low proof) := by
  have fits := a.board_sound 0 b
  rw [pair] at fits
  obtain ⟨start,_,mid,_,done⟩ := fits
  rw [hi.2.2.1,hi.1] at start
  rw [lo.2.2.1,hi.1,lo.1] at mid
  change (low.issue.eval b).cycles + 1 ≤ (a.finish.eval b).cycles at done
  rw [lo.1] at done
  rw [pair_streams res]
  refine ⟨.step hi ?_ (by omega) (.step lo ?_ (by omega) (.done ?_ done)),_,rfl⟩
  · change ((high.start - (Time.fixed 0-a.origin)).eval b).cycles = _
    rw [Time.eval_sub,Time.eval_sub,Time.eval_fixed]
    change (high.start.eval b).cycles - (0-(a.origin.eval b).cycles) = _
    rw [Packet.start_cycle,hi.2.2.1,hi.1];simp
  · change ((low.start - high.stop).eval b).cycles = _
    rw [Time.eval_sub]
    change (low.start.eval b).cycles - ((high.issue+Time.fixed ⟨1⟩).eval b).cycles = _
    rw [Packet.start_cycle,lo.2.2.1,lo.1,Time.eval_add,Time.eval_fixed]
    change _ - ((high.issue.eval b).cycles + 1) = _
    rw [hi.1];simp
  · change ((a.finish - (low.issue + Time.fixed ⟨1⟩)).eval b).cycles = _
    rw [Time.eval_sub,Time.eval_add,Time.eval_fixed]
    change _ - ((low.issue.eval b).cycles+1) = _
    rw [lo.1]


theorem single_pin {r : Rig} (p : MasterPulse r) :
    (Edit.mk 0 p.mask p.mask).small ∧ (Edit.mk 0 p.mask 0).small := by
  have bit (i : Nat) : p.mask.getLsbD i = decide (i = p.pin.val) := by
    unfold MasterPulse.mask
    change (BitVec.ofNat 32 (1 <<< p.pin.val)).getLsbD i = _
    rw [BitVec.getLsbD_ofNat]
    apply Bool.eq_iff_iff.mpr
    simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  have ne : p.mask ≠ 0 := by
    intro zero
    have h := bit p.pin.val
    simp [zero] at h
  have notAll : p.mask ≠ -1 := by
    intro all
    have h := bit 0
    have k := bit 1
    rw [all] at h k
    have a : p.pin.val = 0 := (of_decide_eq_true h.symm).symm
    have d : p.pin.val = 1 := (of_decide_eq_true k.symm).symm
    omega
  have nibble : withinNibble p.mask (p.pin.val/4) := by
    refine ⟨by omega,notAll,?_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have low (j : Nat) : (15#32).getLsbD j = decide (j < 4) := by
      change (BitVec.ofNat 32 (2^4-1)).getLsbD j = _
      rw [BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one]
      simp;omega
    apply Bool.eq_iff_iff.mpr
    simp [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,bit,low]
    omega
  have off : withinNibble 0 (p.pin.val/4) := ⟨nibble.1,by decide,by simp⟩
  exact ⟨⟨ne,notAll,notAll,MasterOp.nibble nibble nibble⟩,
    ⟨ne,notAll,off.2.1,MasterOp.nibble nibble off⟩⟩


theorem reference_call {block : UserBlock rack {schema := s}} (b : Binding s)
    (ok : block.compile entry = .ok a)
    {atTime : Duration}
    (src : (block.reference b 0 0).events = [(.widthCall p domain width reentry,atTime)]) :
    ∃ stamp, a.trace.events = [(.widthCall p domain width reentry,stamp)] ∧
      stamp.eval b = atTime ∧ a.trace.cursor.eval b = (block.reference b 0 0).cursor := by
  have trace : a.trace.eval b = block.reference b 0 0 := Block.compile_trace ok b
  rw [← trace,Trace.eval] at src
  obtain ⟨⟨e,t⟩,same,events⟩ := List.map_eq_singleton_iff.mp src
  obtain ⟨rfl,eq⟩ := Prod.mk.inj events
  exact ⟨t,same,eq,congrArg Trace.cursor trace⟩

end CatSeq.Source.Mono
