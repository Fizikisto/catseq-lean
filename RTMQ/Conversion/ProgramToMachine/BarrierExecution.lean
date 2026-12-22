import RTMQ.Conversion.ProgramToMachine.ProgramCFG
import RTMQ.Conversion.ControlToMachine.Barrier
import RTMQ.Conversion.ScheduleToMachine.Straight

namespace RTMQ.Lowering.Barrier
open RTMQ.Spec RTMQ.IR CoreDefs
variable {B : Type} [BoardIO B]

def select (s : Straight.State B) (a : CsrAddr) (n : Reg) :=
  {s with
    gloStaged := none, chiStaged := none, cursor := s.cursor.set! a.toNat n,
    selectorReady := s.selectorReady.set! a.toNat (s.wallClock+1+subfileReadGap)}

theorem select_step (s : Straight.State B) (q : Quiet s) (a : CsrAddr) (n : Reg)
    (ok : a = scpAddr ∨ a = frmAddr) (sel : BoardIO.selector s.ext.board a = a) :
    stepInstr s (.sfs a (.direct n)) = some
      (finish s (select s a n) (.sfs a (.direct n)) false) := by
  rw [step_of_issue q.toIssueReady (u := select s a n) (j := false)]
  · exact settle_idle (finish s (select s a n) (.sfs a (.direct n)) false) q.idle _
  · rcases ok with rfl|rfl <;> simp +ground at sel <;> simp +ground [issue,csrClass,Peripherals.kind,Peripherals.selector,sel]
    all_goals rfl

private def high (s : Straight.State B) (a : CsrAddr) (v : BitVec 12) :=
  stageHigh {s with gloStaged := none} a v

private theorem high_step (s : Straight.State B) (q : Quiet s) (a : CsrAddr) (v : BitVec 12)
    (ok : a = scpAddr ∨ a = frmAddr) :
    stepInstr s (.chi a v) = some (finish s (high s a v) (.chi a v) false) := by
  rw [step_of_issue q.toIssueReady (u := high s a v) (j := false)]
  · apply settle_idle
    rcases ok with rfl|rfl <;> exact q.idle
  · rcases ok with rfl|rfl <;> rfl'

private def monitor (s : Straight.State B) (v : BitVec 20) :=
  {s with
    gloStaged := none, chiStaged := none
    csrReady := s.csrReady.set! scpAddr.toNat (s.wallClock+1+subfileReadGap)
    ext.scp := s.ext.scp.set! 1 ((0x800#12 ++ v) &&& 0x800fffff)}

private theorem monitor_step (s : Straight.State B) (q : Quiet s)
    (staged : s.chiStaged = some (scpAddr,0x800)) (sel : bank s.toCoreState scpAddr = 1)
    (v : BitVec 20) :
    stepInstr s (.clo scpAddr v .next) =
      some (finish s (monitor s v) (.clo scpAddr v .next) false) := by
  rw [step_of_issue q.toIssueReady (u := monitor s v) (j := false)]
  · exact settle_idle (finish s (monitor s v) (.clo scpAddr v .next) false) q.idle _
  · unfold bank at sel
    simp +ground at sel
    simp +ground [bank,sel,issue,staged,writeCsr,csrClass,commit,Peripherals.kind,Peripherals.put,cohPut]
    rfl


/-- The compiler's four-word RTLink setup plus its linked barrier terminator. -/
def park (tag : Fin 8192) := arm tag.val .rtlink ++ [.nop .hold]

structure Armed (s : Straight.State B) (tag : Fin 8192) : Prop where
  held : s.holdAt = some (s.wallClock+1)
  aligned : s.resumeMisaligned = false
  idle : s.ext.deadline = none
  enabled : s.rsm = 2
  monitor : s.ext.scp.getD 1 0 = 0x80000000 ||| BitVec.ofNat 32 tag.val

private theorem monitored (tag : Fin 8192) :
    ((0x800#12 ++ BitVec.ofNat 20 tag.val) &&& 0x800fffff) =
      0x80000000 ||| BitVec.ofNat 32 tag.val := by
  have small : (BitVec.ofNat 20 tag.val).zeroExtend 32 = BitVec.ofNat 32 tag.val := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (by omega : tag.val < 2^20),Nat.mod_eq_of_lt (by omega : tag.val < 2^32)]
  rw [← small]
  generalize BitVec.ofNat 20 tag.val = t
  change ((0x800#12 ++ t) &&& (0x800#12 ++ BitVec.allOnes 20)) = _
  rw [BitVec.and_append,BitVec.and_self,BitVec.and_allOnes]
  rfl

theorem park_run (s : Straight.State B) (tag : Fin 8192) (q : Straight.Ready s)
    (room : s.pc+4 < ichCapacity) (sel : BoardIO.selector s.ext.board scpAddr = scpAddr) :
    ∃ u, runBody s (park tag) = some u ∧ Armed u tag ∧ u.pc = s.pc+5 ∧
      u.wallClock = s.wallClock+5 ∧ u.ext.board = s.ext.board ∧ u.ext.sent = s.ext.sent ∧ Straight.Frame s u ∧
      u.ext.scratch = s.ext.scratch ∧ u.chiStaged = none ∧
      u.tcsMem = s.tcsMem ∧ u.tcsReady = s.tcsReady := by
  let v := BitVec.ofNat 20 tag.val
  let a := finish s (select s scpAddr 1) (.sfs scpAddr (.direct 1)) false
  have ha := select_step s q.toQuiet scpAddr 1 (.inl rfl) sel
  have qa : Quiet a := ⟨⟨rfl,q.aligned,rfl,by change s.pc+1 < _; omega⟩,q.idle⟩
  let b := finish a (high a scpAddr 0x800) (.chi scpAddr 0x800) false
  have hb := high_step a qa scpAddr 0x800 (.inl rfl)
  have qb : Quiet b := ⟨⟨rfl,q.aligned,rfl,by change s.pc+2 < _; omega⟩,q.idle⟩
  have chosen : bank b.toCoreState scpAddr = 1 := by
    change ((s.cursor.set! scpAddr.toNat 1).getD scpAddr.toNat 0).toNat = 1
    simp +ground [Vector.getD,Vector.set!]
  let c := finish b (monitor b v) (.clo scpAddr v .next) false
  have hc := monitor_step b qb rfl chosen v
  have qc : Quiet c := ⟨⟨rfl,q.aligned,rfl,by change s.pc+3 < _; omega⟩,q.idle⟩
  let d := finish c (Straight.rsm c 2) (.clo rsmAddr 2 .next) false
  have clear : c.pendingResume = false := by simp [c,b,a,finish,monitor,high,select,stageHigh,q.clear]
  have hd := Straight.mask_step c qc rfl clear (by change s.rsm.extractLsb' 20 12 = 0; rw [q.enabled];rfl) 2 (by decide)
  have qd : IssueReady d := ⟨rfl,q.aligned,rfl,room⟩
  let u := finish d {d with gloStaged := none,chiStaged := none} (.nop .hold) false
  have hu : stepInstr d (.nop .hold) = some u :=
    (step_of_issue qd (u := {d with gloStaged := none,chiStaged := none}) (j := false) rfl).trans
      (settle_idle u q.idle _)
  refine ⟨u,?_,⟨rfl,q.aligned,q.idle,rfl,?_⟩,rfl,rfl,rfl,rfl,
    ⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,rfl,rfl,rfl,rfl⟩
  · change (stepInstr s (.sfs scpAddr (.direct 1))).bind _ = _
    rw [ha,Option.bind_some]
    change (stepInstr a (.chi scpAddr 0x800)).bind _ = _
    rw [hb,Option.bind_some]
    change (stepInstr b (.clo scpAddr v .next)).bind _ = _
    rw [hc,Option.bind_some]
    change (stepInstr c (.clo rsmAddr 2 .next)).bind _ = _
    rw [hd,Option.bind_some]
    change (stepInstr d (.nop .hold)).bind some = _
    rw [hu]; rfl
  · change (b.ext.scp.set! 1 ((0x800#12 ++ v) &&& 0x800fffff)).getD 1 0 = _
    simpa [Vector.getD,Vector.set!,v] using monitored tag


def wakeTime (route : BarrierRoute) (dispatch : Nat) := dispatch + route.transit + route.release

theorem wake (s : Straight.State B) (tag : Fin 8192) (a : Armed s tag)
    (clean : s.chiStaged = none) (room : s.pc+1 < ichCapacity)
    (arrival release : Nat) (early : s.wallClock+1 ≤ arrival) (hi lo : Word) :
    ∃ v u, receiveData s arrival (BitVec.ofNat 20 tag.val) hi lo release = some v ∧
      runBody v (postWake tag.val .wake) = some u ∧ Straight.Ready u ∧ v.pc = s.pc ∧ u.pc = s.pc+1 ∧
      u.wallClock = arrival+release+1 ∧ u.ext.board = s.ext.board ∧ u.ext.sent = s.ext.sent ∧ Straight.Frame s u ∧
      u.ext.scratch = (s.ext.scratch.set! (2*tag.val) hi).set! (2*tag.val+1) lo ∧
      v.ext.board = s.ext.board ∧ s.wallClock ≤ v.wallClock ∧
      u.tcsMem = s.tcsMem ∧ u.tcsReady = s.tcsReady := by
  let mem := (s.ext.scratch.set! (2*tag.val) hi).set! (2*tag.val+1) lo
  let v := {s with
      ext.scratch := mem, holdAt := none, pendingResume := false,
      wallClock := arrival+release, fetchAt := arrival+release}
  have q : Quiet v := ⟨⟨rfl,a.aligned,rfl,by change s.pc < _;omega⟩,a.idle⟩
  let u := finish v (Straight.rsm v 4) runningRsm false
  refine ⟨v,u,ProgramCFG.receiveData_armed s tag hi lo arrival release _ a.held a.aligned a.idle
    (by omega) early (by rw [a.enabled];rfl) a.monitor,?_,
    ⟨⟨⟨rfl,a.aligned,rfl,room⟩,a.idle⟩,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,
    ⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,rfl,rfl,by change s.wallClock ≤ arrival+release;omega,rfl,rfl⟩
  change (stepInstr v (.clo rsmAddr 4 .next)).bind some = _
  rw [Straight.mask_step v q clean rfl (by change s.rsm.extractLsb' 20 12 = 0; rw [a.enabled];rfl) 4 (.inr (.inl rfl))]
  rfl

def field (s : NodeState MasterExt) (i : Fin 4) (w : Word) :=
  let mask := frmMask i.val
  let frm := s.ext.frm.set! i.val (w &&& mask)
  {s with
    gloStaged := none,chiStaged := none
    csrReady := s.csrReady.set! frmAddr.toNat (s.wallClock+1+subfileReadGap)
    ext.frm := frm, ext.sent := if i.val == 0 then (s.wallClock,frm)::s.ext.sent else s.ext.sent}

private theorem field_step (s : NodeState MasterExt) (q : Quiet s) (i : Fin 4)
    (sel : bank s.toCoreState frmAddr = i.val) (lo : BitVec 20) (w : Word)
    (value : (match s.chiStaged with
      | some (a,h) => if a == frmAddr then h else retainedHigh s frmAddr
      | none => retainedHigh s frmAddr) ++ lo = w) :
    stepInstr s (.clo frmAddr lo .next) =
      some (finish s (field s i w) (.clo frmAddr lo .next) false) := by
  rw [step_of_issue q.toIssueReady (u := field s i w) (j := false)]
  · exact settle_idle (finish s (field s i w) (.clo frmAddr lo .next) false) q.idle _
  · unfold bank at sel
    simp +ground at sel
    subst w
    simp +ground [field,issue,bank,sel,writeCsr,csrClass,commit,Peripherals.kind,Peripherals.put,cohPut,frmMask,i.isLt]
    constructor <;> rfl

private theorem send_zero (s : NodeState MasterExt) (q : Quiet s)
    (sel : bank s.toCoreState frmAddr = 0) :
    stepInstr s (.amk frmAddr (.reg 1) (.imm 0) .next) =
      some (finish s (field s 0 0) (.amk frmAddr (.reg 1) (.imm 0) .next) false) := by
  rw [step_of_issue q.toIssueReady (u := field s 0 0) (j := false)]
  · exact settle_idle (finish s (field s 0 0) _ false) q.idle _
  · unfold bank at sel
    simp +ground at sel
    simp +ground [field,issue,bank,sel,writeCsr,csrClass,commit,Peripherals.kind,Peripherals.put,
      cohPut,frmMask,csrValue,Peripherals.get,cohGet,readTcs,tcsIndex,masked,guard]

private def loadField (s : NodeState MasterExt) (i : Fin 4) (v : Word) :=
  let n := BitVec.ofNat 8 i.val
  let a := finish s (select s frmAddr n) (.sfs frmAddr (.direct n)) false
  let b := finish a (high a frmAddr (v.extractLsb' 20 12)) (.chi frmAddr (v.extractLsb' 20 12)) false
  let t := {b with ext.frm := s.ext.frm}
  finish t (field t i v) (.clo frmAddr (v.extractLsb' 0 20) .next) false

private theorem loadField_run (s : NodeState MasterExt) (i : Fin 4) (v : Word)
    (q : Quiet s) (room : s.pc+2 < ichCapacity) :
    runBody s (.sfs frmAddr (.direct (BitVec.ofNat 8 i.val)) :: writeWord frmAddr v) =
      some (loadField s i v) := by
  let n := BitVec.ofNat 8 i.val
  let a := finish s (select s frmAddr n) (.sfs frmAddr (.direct n)) false
  let b := finish a (high a frmAddr (v.extractLsb' 20 12)) (.chi frmAddr (v.extractLsb' 20 12)) false
  have qa : Quiet a := ⟨⟨rfl,q.aligned,rfl,by change s.pc+1 < _; omega⟩,q.idle⟩
  have qb : Quiet b := ⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩
  have chosen : bank b.toCoreState frmAddr = i.val := by
    change ((s.cursor.set! frmAddr.toNat n).getD frmAddr.toNat 0).toNat = i.val
    simp +ground [Vector.getD,Vector.set!,n,Nat.mod_eq_of_lt (by omega : i.val < 2^8)]
  change (stepInstr s (.sfs frmAddr (.direct n))).bind _ = _
  rw [select_step s q frmAddr n (.inr rfl) rfl,Option.bind_some]
  change (stepInstr a (.chi frmAddr (v.extractLsb' 20 12))).bind _ = _
  rw [high_step a qa _ _ (.inr rfl),Option.bind_some]
  change (stepInstr b (.clo frmAddr (v.extractLsb' 0 20) .next)).bind some = _
  rw [field_step b qb i chosen _ v]
  · have fm : ∀ w, b.ext.frm.set! i.val w = s.ext.frm.set! i.val w := by
      intro w
      change (s.ext.frm.setIfInBounds (bank b.toCoreState frmAddr) _).set! i.val w = _
      rw [chosen]
      simp [Vector.setIfInBounds,Vector.set!]
    change some (finish b (field b i v) _ false) = _
    unfold loadField
    dsimp only [field]
    rw [fm]
    rfl
  · change v.extractLsb' 20 12 ++ v.extractLsb' 0 20 = v
    exact BitVec.extractLsb'_append_extractLsb' (w := 12) (len := 20) (x := v)

private theorem append_run [Peripherals E] {s u : NodeState E} {xs ys : List Instr}
    (h : runBody s xs = some u) : runBody s (xs ++ ys) = runBody u ys := by
  simp only [runBody,List.foldlM_append,Option.bind_eq_bind] at *
  rw [h]; rfl


def message (dest : Word) (tag : Fin 8192) : Frame :=
  #v[0,0,0x100000 + BitVec.ofNat 32 tag.val,dest]

private theorem sent_frame (f : Frame) (dest : Word) (tag : Fin 8192) (bound : dest.toNat < 65536) :
    ((((f.set! 3 (dest &&& 0x01F0FFFF)).set! 2
      ((0x100000 + BitVec.ofNat 32 tag.val) &&& 0x007FFFFF)).set! 1 0).set! 0 0) =
        message dest tag := by
  have md : dest &&& 0x01F0FFFF = dest := by
    have low : dest &&& 0xffff = dest := by
      apply BitVec.eq_of_toNat_eq
      exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 16) bound
    rw [← low,BitVec.and_assoc]
    rfl
  have mt : (0x100000 + BitVec.ofNat 32 tag.val) &&& 0x007FFFFF =
      0x100000 + BitVec.ofNat 32 tag.val := by
    have lt : BitVec.ofNat 32 tag.val < 8192 := by
      change (BitVec.ofNat 32 tag.val).toNat < 8192
      simp [Nat.mod_eq_of_lt (by omega : tag.val < 2^32),tag.isLt]
    generalize BitVec.ofNat 32 tag.val = w at *
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    apply Nat.and_two_pow_sub_one_of_lt_two_pow (n := 23)
    change w.toNat < 8192 at lt
    simp [BitVec.toNat_add]
    omega
  rw [md,mt]
  apply Vector.ext
  intro i hi
  have range : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases range with rfl|rfl|rfl|rfl <;> simp [Vector.set!,message]

theorem send_run (s : NodeState MasterExt) (tag : Fin 8192) (dest : Word)
    (bound : dest.toNat < 65536) (q : Straight.Ready s) (room : s.pc+11 < ichCapacity) :
    ∃ u, runBody s (sendRt dest tag .wake) = some u ∧ Straight.Ready u ∧
      u.pc = s.pc+11 ∧ u.wallClock = s.wallClock+11 ∧ u.ext.board = s.ext.board ∧
      Straight.Frame s u ∧ u.ext.sent = (s.wallClock+10,message dest tag)::s.ext.sent ∧
      u.tcsMem = s.tcsMem ∧ u.tcsReady = s.tcsReady := by
  let v := 0x100000 + BitVec.ofNat 32 tag.val
  let a := loadField s 3 dest
  let b := loadField a 2 v
  let c := loadField b 1 0
  let d := finish c (select c frmAddr 0) (.sfs frmAddr (.direct 0)) false
  let u := finish d (field d 0 0) (.amk frmAddr (.reg 1) (.imm 0) .next) false
  have qa : Quiet a := ⟨⟨rfl,q.aligned,rfl,by change s.pc+3 < _;omega⟩,q.idle⟩
  have qb : Quiet b := ⟨⟨rfl,q.aligned,rfl,by change s.pc+6 < _;omega⟩,q.idle⟩
  have qc : Quiet c := ⟨⟨rfl,q.aligned,rfl,by change s.pc+9 < _;omega⟩,q.idle⟩
  have qd : Quiet d := ⟨⟨rfl,q.aligned,rfl,by change s.pc+10 < _;omega⟩,q.idle⟩
  have chosen : bank d.toCoreState frmAddr = 0 := by
    change ((c.cursor.set! frmAddr.toNat 0).getD frmAddr.toNat 0).toNat = 0
    simp +ground [Vector.getD,Vector.set!]
  refine ⟨u,?_,⟨⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,q.enabled,?_,rfl⟩,
    rfl,rfl,rfl,⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,?_,rfl,rfl⟩
  · let xs (k : Fin 4) (w : Word) :=
      Instr.sfs frmAddr (.direct (BitVec.ofNat 8 k.val)) :: writeWord frmAddr w
    change runBody s (xs 3 dest ++ (xs 2 v ++ (xs 1 0 ++
      [.sfs frmAddr (.direct 0),.amk frmAddr (.reg 1) (.imm 0) .next]))) = _
    rw [append_run (loadField_run s 3 dest q.toQuiet (by omega)),
      append_run (loadField_run a 2 v qa (by change s.pc+5 < _;omega)),
      append_run (loadField_run b 1 0 qb (by change s.pc+8 < _;omega))]
    change (stepInstr c (.sfs frmAddr (.direct 0))).bind _ = _
    rw [select_step c qc _ _ (.inr rfl) rfl,Option.bind_some]
    change (stepInstr d (.amk frmAddr (.reg 1) (.imm 0) .next)).bind some = _
    rw [send_zero d qd chosen]
    rfl
  · simp [u,d,c,b,a,loadField,finish,field,select,high,stageHigh,q.clear]
  · rw [← sent_frame s.ext.frm dest tag bound]
    rfl'


private theorem tag_bits (tag : Fin 8192) :
    (0x100000 + BitVec.ofNat 32 tag.val).extractLsb' 0 20 = BitVec.ofNat 20 tag.val := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- A single dispatch can be consumed by each active coherent receiver.
Only entry skew and the physical route are external. Monitor state, hold
readiness and the release cycle are consequences of the compiled code. -/
theorem receive_run (s : Straight.State B) (tag : Fin 8192) (dest : Word)
    (route : BarrierRoute) (link : route.link = .rtlink)
    (valid : ValidBarrierRoute route phase .wake 4 10)
    (base sender : Nat) (early : s.wallClock ≤ base + route.receiverLag)
    (late : base + route.senderLead ≤ sender)
    (q : Straight.Ready s) (room : s.pc+6 < ichCapacity) (sel : BoardIO.selector s.ext.board scpAddr = scpAddr) :
    ∃ p v u, runBody s (park tag) = some p ∧
      ProgramCFG.deliverFrame tag dest route (sender+10,message dest tag) p = some v ∧
      runBody v (postWake tag.val .wake) = some u ∧ Straight.Ready u ∧
      p.pc = s.pc+5 ∧ v.pc = p.pc ∧ u.pc = s.pc+6 ∧
      u.wallClock = wakeTime route (sender+10)+1 ∧ u.ext.board = s.ext.board ∧
      Straight.Frame s u ∧
      u.ext.scratch = (s.ext.scratch.set! (2*tag.val) 0).set! (2*tag.val+1) 0 ∧
      p.ext.board = s.ext.board ∧ v.ext.board = p.ext.board ∧ p.wallClock ≤ v.wallClock ∧
      u.tcsMem = s.tcsMem ∧ u.tcsReady = s.tcsReady ∧ u.ext.sent = s.ext.sent := by
  obtain ⟨p,run,a,pc,t,b,sent,f,mem,clean,cells,raw⟩ := park_run s tag q (by omega) sel
  have ready := armedByArrival valid early late
  change s.wallClock+4+2 ≤ _ at ready
  obtain ⟨v,u,delivered,post,r,entry,pc',time,board,quiet,frame,written,bv,tv,cells',raw'⟩ :=
    wake p tag a clean (by omega) (sender+10+route.transit) route.release (by omega) 0 0
  refine ⟨p,v,u,run,?_,post,r,pc,entry,by omega,time,board.trans b,f.trans frame,by rw [written,mem],b,bv,tv,
    cells'.trans cells,raw'.trans raw,quiet.trans sent⟩
  · change (if (route.link == SyncLink.rtlink && dest == dest &&
        0x100000 + BitVec.ofNat 32 tag.val == 0x100000 + BitVec.ofNat 32 tag.val) then
        receiveData p _ ((0x100000 + BitVec.ofNat 32 tag.val).extractLsb' 0 20) 0 0 _ else none) = _
    rw [tag_bits]
    simpa [link] using delivered

end RTMQ.Lowering.Barrier

namespace RTMQ.Lowering
open RTMQ.Spec
theorem no_fetch [Peripherals E] {s : NodeState E} {t : Nat}
    (held : s.holdAt = some t) (im : Array Word) (n : Nat) :
    runImage im (n+1) s = none := by
  have blocked : fetchStep im s = none := by
    simp [fetchStep,stepInstr,stepLocal,held,guard]
  rw [Nat.add_comm,runImage_add,show runImage im 1 s = (fetchStep im s).bind some from rfl,blocked]
  rfl

end RTMQ.Lowering
