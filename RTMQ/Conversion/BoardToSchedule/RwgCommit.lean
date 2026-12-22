import RTMQ.Conversion.BoardToSchedule.RwgProgress
import RTMQ.Conversion.ScheduleToMachine.Literal

namespace RTMQ.Lowering.Straight
open RTMQ.Spec RTMQ.IR CoreDefs
variable {B : Type} [BoardIO B]

private theorem wideLoad (s : State B) (q : Ready s) (r : Reg) (v : Word)
    (lo : 2 ≤ r.toNat) (hi : r.toNat < fixedGprLimit) (room : s.pc+2 < ichCapacity) :
    ∃ u, Transfer s u (loadWord r v) s.ext.board ∧ u.cursor = s.cursor ∧
      u.tcsMem = s.tcsMem.set! r.toNat v ∧
      u.tcsReady = s.tcsReady.set! r.toNat (s.wallClock+3) := by
  let low := v.extractLsb' 0 20
  let high := v.extractLsb' 20 12
  let a := scratchSet s r (low.signExtend 32) (some r)
  let t := finish s a (.glo r low) false
  let b := scratchSet t r v none
  let u := finish t b (.ghi r high) false
  have idx : r.toNat < 4096 := by change r.toNat < 32 at hi;omega
  refine ⟨u,⟨?_,⟨⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,q.enabled,?_,q.clean⟩,
    rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,?_⟩,?_⟩,rfl,?_,?_⟩
  · exact load_quiet s q.toQuiet r v lo hi room
  · simp [u,b,t,a,finish,scratchSet,q.clear]
  · intro i big
    have ne : r.toNat ≠ i.val := by omega
    simp [u,b,t,a,finish,scratchSet,Vector.set!,ne]
  · intro i safe
    have ne := safe r low (by simp [loadWord,low])
    simp [u,b,t,a,finish,scratchSet,Vector.set!,ne]
  · simp [u,b,t,a,finish,scratchSet,Vector.set!]
  · simp [u,b,t,a,finish,scratchSet,Vector.set!,tcsGap,Instr.flow]


theorem load (s : State B) (q : Ready s) (r : Reg) (v : Word)
    (lo : 2 ≤ r.toNat) (hi : r.toNat < fixedGprLimit) (room : s.pc+immWidth v < ichCapacity) :
    ∃ u, Transfer s u (loadImm r v) s.ext.board ∧ u.cursor = s.cursor ∧
      u.tcsMem = s.tcsMem.set! r.toNat v ∧
      u.tcsReady = s.tcsReady.set! r.toNat (s.wallClock+immWidth v+1) := by
  unfold immWidth at room ⊢
  unfold loadImm
  split <;> rename_i h
  · rw [ite_eq_left h] at room
    let low := v.extractLsb' 0 20
    let a := scratchSet s r (low.signExtend 32) (some r)
    let t := finish s a (.glo r low) false
    have e : low.signExtend 32 = v := eq_of_beq h
    refine ⟨t,⟨?_,⟨⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,q.enabled,?_,q.clean⟩,
      rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,?_⟩,?_⟩,rfl,?_,rfl⟩
    · have first : stepInstr s (.glo r low) = some t := glo_step s q.toQuiet r low lo hi
      exact (show (stepInstr s (.glo r low)).bind some = some t by rw [first];rfl)
    · simp [t,a,finish,scratchSet,q.clear]
    · intro i big
      have ne : r.toNat ≠ i.val := by omega
      simp [t,a,finish,scratchSet,Vector.set!,ne]
    · intro i safe
      have ne := safe r low (.head _)
      simp [t,a,finish,scratchSet,Vector.set!,ne]
    · simp [t,a,finish,scratchSet,e]
  · rw [ite_eq_right h] at room
    exact wideLoad s q r v lo hi room

theorem single (s : State B) (q : Ready s) (m : Word) (room : s.pc+immWidth m+1 < ichCapacity) :
    ∃ u, Transfer s u (loadImm 6 m ++ [.nop .next]) s.ext.board ∧ u.cursor = s.cursor ∧
      readTcs u.toCoreState 6 = some m := by
  obtain ⟨w,b,d,wm,wr⟩ := load s q 6 m (by decide) (by decide) (by omega)
  have wp := b.pc
  have wt := b.clock
  rw [loadImm_length] at wp wt
  obtain ⟨_,u,h,quiet,pc,clock,f⟩ := wait_linear_sound w 1 b.ready.toQuiet
    (by change w.pc+1 < _;omega)
  have nop : Transfer w u [.nop .next] s.ext.board :=
    ⟨h,⟨quiet,f.mask.trans b.ready.enabled,f.clear b.ready.clear,f.high b.ready.clean⟩,pc,clock,
      by rw [f.peripheral,b.board],by rw [f.peripheral],
      ⟨f.stack,f.link,f.switched,fun _ _ => by rw [f.memory,f.ready];simp⟩,
      fun _ _ => by rw [f.memory,f.ready]; simp⟩
  refine ⟨u,b.append nop,f.cursor.trans d,?_⟩
  simp +ground [readTcs,tcsIndex,clock,wt,f.memory,f.ready,wm,wr,guard,Vector.getD,Vector.set!,fixedGprLimit]

def setup (m v : Word) := loadImm 6 m ++ loadImm 7 v ++ [.nop .next]

theorem registers (s : State B) (q : Ready s) (m v : Word) (room : s.pc+immWidth m+immWidth v+1 < ichCapacity) :
    ∃ u, Transfer s u (setup m v) s.ext.board ∧ u.cursor = s.cursor ∧
      readTcs u.toCoreState 6 = some m ∧ readTcs u.toCoreState 7 = some v := by
  obtain ⟨t,a,c,tm,tr⟩ := load s q 6 m (by decide) (by decide) (by omega)
  have tp := a.pc
  have tt := a.clock
  rw [loadImm_length] at tp tt
  obtain ⟨w,b,d,wm,wr⟩ := load t a.ready 7 v (by decide) (by decide) (by omega)
  have wp := b.pc
  have wt := b.clock
  rw [loadImm_length] at wp wt
  obtain ⟨_,u,h,quiet,pc,clock,f⟩ := wait_linear_sound w 1 b.ready.toQuiet
    (by change w.pc+1 < _;omega)
  have nop : Transfer w u [.nop .next] s.ext.board :=
    ⟨h,⟨quiet,f.mask.trans b.ready.enabled,f.clear b.ready.clear,f.high b.ready.clean⟩,pc,clock,
      by rw [f.peripheral,b.board,a.board],by rw [f.peripheral],
      ⟨f.stack,f.link,f.switched,fun _ _ => by rw [f.memory,f.ready];simp⟩,
      fun _ _ => by rw [f.memory,f.ready]; simp⟩
  refine ⟨u,(a.append b).append nop,f.cursor.trans (d.trans c),?_,?_⟩
  all_goals
    simp +ground [readTcs,tcsIndex,clock,wt,tt,f.memory,f.ready,wm,wr,tm,tr,
      guard,Vector.getD,Vector.set!,fixedGprLimit] <;> omega


end RTMQ.Lowering.Straight
namespace RTMQ.Lowering.Rwg
open RTMQ.Spec RTMQ.IR CoreDefs
variable {caps : RwgCaps}

private theorem amk_commit (s : Machine caps) (m v : Word) (nz : m ≠ 0)
    (h : Straight.Put s sbgAddr m (masked (s.ext.board.marks <<< 16) m v) out) :
    writeCsr {s with gloStaged := none,chiStaged := none} sbgAddr .next (some m) v 0 =
      some (Straight.written s sbgAddr .flag out,false) := by
  change m ≠ 0#32 at nz
  simp +ground [writeCsr,csrClass,Peripherals.kind,BoardIO.kind,csrValue,Peripherals.selector,
    Peripherals.get,cohGet,BoardIO.get,nz]
  erw [Straight.put_step s sbgAddr .flag _ _ (by decide) h]
  rfl


theorem amk_step_exact (s : Machine caps) (q : Straight.Ready s) (m v : Word) (nz : m ≠ 0)
    (h : Straight.Put s sbgAddr m (masked (s.ext.board.marks <<< 16) m v) out)
    (mask : Straight.maskValue s a = some m) (value : Straight.sourceValue s b = some v)
    (room : s.pc+1 < ichCapacity) :
    Straight.Transfer s
      (finish s (Straight.written s sbgAddr .flag out) (.amk sbgAddr a b .next) false)
      [.amk sbgAddr a b .next] out := by
  let base := Straight.written s sbgAddr .flag out
  refine ⟨?_,⟨⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,q.enabled,?_,rfl⟩,
    rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,fun _ _ => ⟨rfl,rfl⟩⟩
  · change (stepInstr s (.amk sbgAddr a b .next)).bind some = _
    rw [step_of_issue q.toIssueReady (u := base) (j := false)]
    · rw [settle_idle (finish s base (.amk sbgAddr a b .next) false) q.idle];rfl
    · have ok := amk_commit s m v nz h
      cases a <;> cases b <;>
        simp only [Straight.maskValue,Straight.sourceValue,Option.some.injEq] at mask value <;>
        try contradiction
      all_goals subst_vars
      all_goals simp +ground [issue, *] <;> exact ok
  · simp [finish,Straight.written,q.clear]

theorem amk_step (s : Machine caps) (q : Straight.Ready s) (m v : Word) (nz : m ≠ 0)
    (h : Straight.Put s sbgAddr m (masked (s.ext.board.marks <<< 16) m v) out)
    (mask : Straight.maskValue s a = some m) (value : Straight.sourceValue s b = some v)
    (room : s.pc+1 < ichCapacity) :
    ∃ u, Straight.Transfer s u [.amk sbgAddr a b .next] out ∧ u.cursor = s.cursor :=
  ⟨_,amk_step_exact s q m v nz h mask value room,rfl⟩

theorem masked_ready {s : Machine caps} (q : Straight.Ready s)
    {ports rst m v : BitVec 4} {p : PeripheralPlan} {dst : Reg}
    (lower : RwgOp.lower caps (.rwgCommit ports rst m v) dst = some p)
    (nz : sbgBits ports rst m ≠ 0)
    (put : ∀ c : CoreState, c.wallClock = s.wallClock+p.prepare.length →
      BoardIO.put c s.ext.board sbgAddr (sbgBits ports rst m)
        (masked (s.ext.board.marks <<< 16) (sbgBits ports rst m) (sbgBits ports rst v)) = some out)
    (room : s.pc+p.words.length < ichCapacity) :
    ∃ u, Straight.Transfer s u p.words out ∧ u.cursor = s.cursor := by
  unfold PeripheralPlan.words at room ⊢
  rcases commit_words lower with ⟨x,pos,src,eq,amk,mask,value⟩|⟨w,u,_,prep,amk,exactOp,_⟩
  · rw [eq,amk] at room ⊢
    rw [eq] at put
    refine amk_step s q _ (sbgBits ports rst v) nz (a := .xp x pos) (b := src) (fun c _ t => put c t)
      (congrArg some mask) ?_ room
    rcases value with ⟨_,_,rfl,sv⟩|⟨_,rfl,sv⟩ <;> exact congrArg some sv
  · have run (t : Machine caps) (a b) (h : Straight.Transfer s t p.prepare s.ext.board)
        (c : t.cursor = s.cursor) (issue : p.issue = .amk sbgAddr a b .next)
        (hm : Straight.maskValue t a = some (sbgBits ports rst m))
        (hv : Straight.sourceValue t b = some (sbgBits ports rst v)) :
        ∃ z, Straight.Transfer s z (p.prepare ++ [p.issue]) out ∧ z.cursor = s.cursor := by
      rw [issue]
      have pc := h.pc
      simp only [List.length_append,List.length_cons,List.length_nil] at room
      obtain ⟨z,e,cur⟩ := amk_step t h.ready _ _ nz (out := out)
        (by intro core _ time;rw [h.board]; exact put core (time.trans h.clock)) hm hv (by omega)
      exact ⟨z,h.append e,cur.trans c⟩
    rw [prep] at room
    simp only [List.length_append,List.length_cons,List.length_nil,loadImm_length] at room
    cases u with
    | pair value =>
      obtain ⟨hm,hv⟩ := exactOp
      simp only [MaskUse.tailWords,loadImm_length] at room
      obtain ⟨t,h,c,a,b⟩ := Straight.registers s q w value (by omega)
      exact run t (.reg 6) (.reg 7) (prep.symm ▸ h) c amk (hm.symm ▸ a) (hv.symm ▸ b)
    | shared =>
      obtain ⟨hm,hv⟩ := exactOp
      obtain ⟨t,h,c,a⟩ := Straight.single s q w (by omega)
      simp only [prep,MaskUse.tailWords,List.append_nil] at run ⊢
      exact run t (.reg 6) (.reg 6) h c amk (hm.symm ▸ a) (hv.symm ▸ a)
    | source bits =>
      obtain ⟨hv,x,pos,rfl,hm⟩ := exactOp
      obtain ⟨t,h,c,a⟩ := Straight.single s q w (by omega)
      simp only [prep,MaskUse.tailWords,List.append_nil] at run ⊢
      exact run t (.xp x pos) (.reg 6) h c amk (congrArg some hm) (hv.symm ▸ a)
    | mask src =>
      obtain ⟨hm,hv⟩ := exactOp
      obtain ⟨t,h,c,a⟩ := Straight.single s q w (by omega)
      simp only [prep,MaskUse.tailWords,List.append_nil] at run ⊢
      apply run t (.reg 6) src h c amk (hm.symm ▸ a)
      rcases hv with ⟨_,_,rfl,sv⟩|⟨_,rfl,sv⟩ <;> exact congrArg some sv

def updateMarks (old : Word) (m v : BitVec 4) : Word :=
  masked old (m.zeroExtend 32) (v.zeroExtend 32)

private theorem masked_mask (x m v k : Word) :
    masked x m v &&& k = masked (x &&& k) (m &&& k) (v &&& k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [masked]
  cases k.getLsbD i <;> simp

private theorem masked_right (x m v : Word) :
    masked x m v >>> 16 = masked (x >>> 16) (m >>> 16) (v >>> 16) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [masked]
  intro hi
  by_cases h : 16+i < 32
  · simp [hi,h]
  · have hx : x.getLsbD (16+i) = false := Bool.eq_false_iff.mpr (fun he => h (BitVec.lt_of_getLsbD he))
    simp [hx]

private theorem shifted (x : Word) :
    (x <<< 16 >>> 16) &&& 15 = x &&& 15 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp
  intro hi
  by_cases h : 16+i < 32
  · simp [h,show ¬16+i < 16 by omega]
  · have eq : (15#32).getLsbD i = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (by decide : 15 < 2^4) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [eq]

private theorem mark_only (ports rst m : BitVec 4) : sbgBits ports rst m >>> 16 = m.zeroExtend 32 := by
  unfold sbgBits
  rw [← spreadPorts_mask ports, ← spreadPorts_mask rst, ← extend_port_mask m,BitVec.shiftLeft_and_distrib,
    BitVec.shiftLeft_and_distrib]
  simp +ground [BitVec.ushiftRight_or_distrib,BitVec.ushiftRight_and_distrib]
  exact shifted _

private theorem ports_only (ports rst m : BitVec 4) : sbgBits ports rst m &&& 0x1111 = spreadPorts ports := by
  unfold sbgBits
  rw [← spreadPorts_mask rst, ← extend_port_mask m,BitVec.shiftLeft_and_distrib,BitVec.shiftLeft_and_distrib]
  simp +ground [BitVec.and_or_distrib_right,BitVec.and_assoc]
  exact spreadPorts_mask _

private theorem old_only (x : Word) (small : x &&& 15 = x) :
    (x <<< 16) &&& ~~~0xf3333 = 0 ∧
    (x <<< 16) &&& 0x1111 = 0 := by
  rw [← small,BitVec.shiftLeft_and_distrib]
  simp +ground [BitVec.and_assoc]

private theorem mark_detect (x : Word) (small : x &&& 15 = x) (p r m v : BitVec 4) :
    (masked (x <<< 16) (sbgBits p r m) (sbgBits p r v) >>> 16) &&& 15 =
    masked x (m.zeroExtend 32) (v.zeroExtend 32) := by
  rw [masked_right,masked_mask,shifted,small,mark_only,mark_only,extend_port_mask,extend_port_mask]

private theorem port_detect (x : Word) (small : x &&& 15 = x) (p r m v : BitVec 4) :
    (masked (x <<< 16) (sbgBits p r m) (sbgBits p r v) &&& 0x1111 == 0) = (p == 0) := by
  rw [masked_mask,(old_only x small).2,ports_only,ports_only]
  simp only [masked,BitVec.and_self]
  revert p; decide

private theorem two_low (x : Word) : (x &&& 3 != 0) = (x.getLsbD 0 || x.getLsbD 1) := by
  have eq : x &&& 3 = (x.truncate 2).zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,BitVec.toNat_setWidth]
    change (x.toNat &&& 3) = (x.toNat % 2^2) % 2^32
    exact (Nat.and_two_pow_sub_one_eq_mod _ 2).trans (Nat.mod_eq_of_lt (by omega)).symm
  have truth : ∀ w : BitVec 2, (w.zeroExtend 32 != 0) = (w.getLsbD 0 || w.getLsbD 1) := by decide
  rw [eq,truth]
  simp

private theorem port_bits (p r m : BitVec 4) (i : Fin 4) :
    (sbgBits p r m).getLsbD (4*i.val) = p.getLsbD i.val ∧
    (sbgBits p r m).getLsbD (4*i.val+1) = r.getLsbD i.val := by
  have offset : (4*i.val) < 16 := by omega
  have next : (4*i.val+1) < 16 := by omega
  unfold sbgBits
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,offset,next,decide_true,Bool.not_true,
    Bool.and_false,Bool.false_and,Bool.or_false]
  have bits : ∀ (x : BitVec 4) (j : Fin 4),
      (spreadPorts x).getLsbD (4*j.val) = x.getLsbD j.val ∧
      (spreadPorts x).getLsbD (4*j.val+1) = false ∧
      ((spreadPorts x) <<< 1).getLsbD (4*j.val) = false ∧
      ((spreadPorts x) <<< 1).getLsbD (4*j.val+1) = x.getLsbD j.val := by decide
  obtain ⟨a,b,_,_⟩ := bits p i
  obtain ⟨_,_,c,d⟩ := bits r i
  simp only [BitVec.getLsbD_shiftLeft] at c d
  rw [a,b,c,d,Bool.or_false,Bool.false_or]
  exact ⟨rfl,rfl⟩

private theorem strobe_slice (x : Word) (p r m v : BitVec 4) (i : Fin 4) :
    let w := masked (x <<< 16) (sbgBits p r m) (sbgBits p r v)
    w.getLsbD (4*i.val) = p.getLsbD i.val ∧
      ((w >>> (4*i.val)) &&& 3 != 0) = (p ||| r).getLsbD i.val := by
  have lt : 4*i.val < 16 := by omega
  have next : 4*i.val+1 < 16 := by omega
  dsimp only
  erw [two_low]
  simp [masked,(port_bits p r m i).1,(port_bits p r v i).1,
    (port_bits p r m i).2,(port_bits p r v i).2,lt,next]

theorem strobe_bits (old : Word) (small : old &&& 15 = old) (ports rst m v : BitVec 4) :
    let w := masked (old <<< 16) (sbgBits ports rst m) (sbgBits ports rst v)
    w &&& ~~~0xf3333 = 0 ∧
    (w >>> 16) &&& 15 = updateMarks old m v ∧
    (w &&& 0x1111 == 0) = (ports == 0) ∧
    ∀ i : Fin 4, w.getLsbD (4*i.val) = ports.getLsbD i.val ∧
      ((w >>> (4*i.val)) &&& 3 != 0) = (ports ||| rst).getLsbD i.val := by
  refine ⟨?_,mark_detect old small ports rst m v,port_detect old small ports rst m v,
    strobe_slice old ports rst m v⟩
  rw [masked_mask,(old_only old small).1,sbg_allowed,sbg_allowed]
  rfl

structure MayStrobe (x : RwgState caps) (t : Nat) (ports rst m v : BitVec 4) : Prop where
  small : x.marks &&& 15 = x.marks
  owned : updateMarks x.marks m v &&& ~~~x.markOwned = 0
  unused : x.ttl &&& x.markOwned = 0
  outputs : (x.marks ^^^ updateMarks x.marks m v) &&& x.dio.getD 0 0 = 0
  distinct : x.trace.head?.map ObsEvent.cycle ≠ some t
  elapsed : ∀ p : Fin 4, (ports ||| rst).getLsbD p.val → x.strobeReady[p] ≤ t


/-- An enabled update snapshots every implemented sibling of the port.
A reset alone protects the next strobe but does not copy the tone bank. -/
def sample (x : RwgState caps) (t : Nat) (ports rst m v : BitVec 4) : RwgState caps :=
  let ctrl := masked (x.marks <<< 16) (sbgBits ports rst m) (sbgBits ports rst v)
  {x with
    trace := ⟨t,sbgAddr,sbgBits ports rst m,ctrl,none⟩ :: x.trace
    marks := updateMarks x.marks m v
    captured := Vector.ofFn fun i =>
      if i.val % 32 < caps.tonesPerPort && ports.getLsbD (i.val / 32)
        then some (slice x.tones i) else x.captured[i]
    portReady := Vector.ofFn fun i =>
      if ports.getLsbD i.val then t+parUpdCycles else x.portReady[i]
    strobeReady := Vector.ofFn fun i =>
      if (ports ||| rst).getLsbD i.val then t+parUpdCycles else x.strobeReady[i]}

theorem sample_put (x : RwgState caps) (c : CoreState) {ports rst m v}
    (ok : MayStrobe x c.wallClock ports rst m v) :
    BoardIO.put c x sbgAddr (sbgBits ports rst m)
      (masked (x.marks <<< 16) (sbgBits ports rst m) (sbgBits ports rst v)) =
      some (sample x c.wallClock ports rst m v) := by
  let w := masked (x.marks <<< 16) (sbgBits ports rst m) (sbgBits ports rst v)
  obtain ⟨allowed,marks,zero,bits⟩ := strobe_bits x.marks ok.small ports rst m v
  have timing : (List.range 4).all (fun p =>
      !((w >>> (4*p)) &&& 3 != 0) || c.wallClock ≥ x.strobeReady.getD p 0) := by
    apply List.all_eq_true.mpr
    intro p mem
    have lt := List.mem_range.mp mem
    rw [(bits ⟨p,lt⟩).2]
    cases h : (ports ||| rst).getLsbD p with
    | false => rfl
    | true => simpa [Vector.getD,lt] using ok.elapsed ⟨p,lt⟩ h
  unfold w at timing
  simp only [BoardIO.put,beq_self_eq_true,ite_true,allowed,marks,ok.owned,ok.unused,
    ok.outputs,timing,recordCommit,bne_iff_ne,Bool.and_self,guard,bind,pure,
    Option.bind_some,sample,zero]


  rw [ite_eq_left ok.distinct,Option.bind_some,Option.bind_some,Option.some.injEq]
  simp only [RwgState.mk.injEq,true_and]
  refine ⟨?_,?_,?_⟩
  · apply Vector.ext
    intro j hj
    have hp := (bits ⟨j/32,by omega⟩).1
    split
    · rename_i none
      simp [eq_of_beq none]
    · simp only [Vector.getElem_ofFn,hp]
      rfl
  · apply Vector.ext
    intro j hj
    simp only [Vector.getElem_ofFn,← bne_iff_ne,(bits ⟨j,hj⟩).2]
  · apply Vector.ext
    intro j hj
    simp only [Vector.getElem_ofFn,(bits ⟨j,hj⟩).1]


theorem sample_ready {s : Machine caps} (q : Straight.Ready s)
    {ports rst m v : BitVec 4} {p : PeripheralPlan} {dst : Reg}
    (lower : RwgOp.lower caps (.rwgCommit ports rst m v) dst = some p)
    (nz : sbgBits ports rst m ≠ 0)
    (ok : MayStrobe s.ext.board (s.wallClock+p.prepare.length) ports rst m v)
    (room : s.pc+p.words.length < ichCapacity) :
    ∃ u, Straight.Transfer s u p.words
      (sample s.ext.board (s.wallClock+p.prepare.length) ports rst m v) ∧
      u.cursor = s.cursor := by
  refine masked_ready q lower nz ?_ room
  intro c t
  rw [← t] at ok ⊢
  exact sample_put _ _ ok

theorem sample_lanes {x : RwgState caps} {initial bank target t ports rst m v}
    (st : Staged caps initial bank x.tones target)
    (ok : MayStrobe x t ports rst m v) (lane : Fin 128) :
    (sample x t ports rst m v).captured[lane] =
      if lane.val % 32 < caps.tonesPerPort ∧ ports.getLsbD (lane.val/32)
      then some (captureTarget caps (slice initial lane) (target lane)) else x.captured[lane] := by
  let c : CoreState := {wallClock := t}
  have put := sample_put x c (ports := ports) (rst := rst) (m := m) (v := v) ok
  have capture := (st.commit c _ _ put).2 lane
  have bits := strobe_bits x.marks ok.small ports rst m v
  simp only [← beq_eq_false_iff_ne,bits.2.2.1,(bits.2.2.2 ⟨lane.val/32,by omega⟩).1] at capture
  by_cases empty : ports = 0#4
  · subst ports; simpa using capture
  · simpa [empty,c] using capture

theorem pdm_ready {s : Machine caps} (q : Straight.Ready s)
    {v : Word} {p : PeripheralPlan} {dst : Reg}
    (lower : RwgOp.lower caps (.pdmWrite v) dst = some p)
    (room : s.pc+p.words.length < ichCapacity) :
    ∃ u, Straight.Transfer s u p.words {s.ext.board with pdm := v &&& 0x7777} ∧
      u.cursor = s.cursor := by
  cases lower
  exact Straight.wide s q pdmAddr v (by decide) (k := .flag) rfl (by decide) rfl
    (fun _ _ _ => rfl) room

/-- PDM has no implemented high bits. -/
theorem pdm_narrow_ready {s : Machine caps} (q : Straight.Ready s)
    (v : Word) (upper : v.extractLsb' 20 12 = 0) (room : s.pc+1 < ichCapacity) :
    ∃ u, Straight.Transfer s u [.clo pdmAddr (v.extractLsb' 0 20) .next]
      {s.ext.board with pdm := v &&& 0x7777} ∧ u.cursor = s.cursor := by
  refine Straight.narrow s q _ _ (by decide) (k := .flag) rfl (by decide) rfl ?_ room
  have h := BitVec.extractLsb'_append_extractLsb' (w := 12) (len := 20) (x := v)
  rw [upper] at h
  erw [h]
  exact fun _ _ _ => rfl

/-- Equal strobe operands need at most one lease. General marked commits
    also admit independent operands, covered by commit_words and masked_ready. -/
theorem commit_encoding {caps : RwgCaps} {ports rst m : BitVec 4}
    {p : PeripheralPlan} {dst : Reg} (lower : RwgOp.lower caps (.rwgCommit ports rst m m) dst = some p) :
    let mask := sbgBits ports rst m
    (p.splitMask = none ∧ p.prepare = [] ∧ ∃ a b, p.issue = .amk sbgAddr a b .next ∧
      ∀ s : Machine caps, Straight.maskValue s a = some mask ∧ Straight.sourceValue s b = some mask) ∨
    (p.splitMask = some (mask,.shared,sbgAddr) ∧
      ∀ r, (p.withScratch r).issue = .amk sbgAddr (.reg r) (.reg r) .next) := by
  intro mask
  rcases commit_words lower with ⟨x,pos,src,prep,issue,hm,hv⟩ | ⟨w,u,eq,_,_,_,same⟩
  · refine .inl ⟨by cases h : p.scratch <;> simp [PeripheralPlan.splitMask,prep,h],prep,_,_,issue,?_⟩
    intro s
    refine ⟨congrArg some hm,?_⟩
    rcases hv with ⟨_,_,rfl,sv⟩|⟨_,rfl,sv⟩ <;> exact congrArg some sv
  · obtain ⟨rfl,rfl⟩ := same rfl
    exact .inr ⟨eq,by intro r; simp [PeripheralPlan.withScratch,eq,PeripheralPlan.stageMask,MaskUse.issue]⟩

def Loaded (reg : Reg) (value : Word) (byTick : Nat)
    (mem : Vector Word 4096) (ready : Vector Nat 4096) :=
  mem.getD reg.toNat 0 = value ∧ ready.getD reg.toNat 0 ≤ byTick

theorem Loaded.read {caps : RwgCaps} {s : Machine caps} {r : Reg} {v t}
    (h : Loaded r v t s.tcsMem s.tcsReady)
    (lo : 2 ≤ r.toNat) (hi : r.toNat < fixedGprLimit) (now : t ≤ s.wallClock) :
    readTcs s.toCoreState r = some v := by
  have nz : r ≠ 0#8 := by intro e; subst r; contradiction
  have no : r ≠ 1#8 := by intro e; subst r; contradiction
  have due := Nat.le_trans h.2 now
  simp [readTcs,tcsIndex,hi,guard,nz,no,due]
  exact h.1

theorem Loaded.write {r : Reg} {v : Word} {t due : Nat}
    {mem : Vector Word 4096} {ready : Vector Nat 4096} (ok : t ≤ due) :
    Loaded r v due (mem.set! r.toNat v) (ready.set! r.toNat t) := by
  have idx : r.toNat < 4096 := by omega
  simp [Loaded,Vector.getD,Vector.set!,idx,ok]

theorem Loaded.keep {r j : Reg} {v w : Word} {t due : Nat}
    {mem : Vector Word 4096} {ready : Vector Nat 4096}
    (h : Loaded r v due mem ready) (other : j ≠ r) :
    Loaded r v due (mem.set! j.toNat w) (ready.set! j.toNat t) := by
  have idx : r.toNat < 4096 := by omega
  have ne : j.toNat ≠ r.toNat := fun e => other (BitVec.eq_of_toNat_eq e)
  simpa [Loaded,Vector.getD,Vector.set!,idx,ne] using h

theorem leased_pair {caps : RwgCaps} {s : Machine caps} {r : Reg} {mask value : Word}
    (pool : r ∈ CallABI.maskPairs)
    (hm : Loaded r mask s.wallClock s.tcsMem s.tcsReady)
    (hv : Loaded (r+1) value s.wallClock s.tcsMem s.tcsReady) :
    Straight.maskValue s (.reg r) = some mask ∧
      Straight.sourceValue s (.reg (r+1)) = some value := by
  have bounds : 2 ≤ r.toNat ∧ r.toNat < fixedGprLimit ∧
      2 ≤ (r+1).toNat ∧ (r+1).toNat < fixedGprLimit := by
    simp at pool
    rcases pool with rfl|rfl|rfl|rfl <;> decide
  exact ⟨hm.read bounds.1 bounds.2.1 (Nat.le_refl _),
    hv.read bounds.2.2.1 bounds.2.2.2 (Nat.le_refl _)⟩
end RTMQ.Lowering.Rwg
