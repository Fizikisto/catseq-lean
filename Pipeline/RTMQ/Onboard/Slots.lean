import RTMQ.Conversion.ScheduleToMachine.Straight
import Pipeline.RTMQ.Onboard
open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
variable {r : Rig} {s : Schema}

open Conversion.CatSeqToRTMQ.Host Straight

theorem Timer.load_range (t : Timer s) (b : Binding s) :
    10 ≤ (t.delay.eval b).cycles ∧ (t.delay.eval b).cycles ≤ 2^32-1 := by
  obtain ⟨lo,eq⟩ := t.exact b
  have hi := (t.result b).isLt
  unfold timMinLoad at lo
  omega

/-- Physical caller cells at the slot stack location. Includes the RAW
deadline and the stack interlock, independent of supervisor readback. -/
structure Live (u : CoreState) (xs : List Word) : Prop where
  room : xs.length ≤ RTMQ.RegisterWindow.driverWidth
  base : u.stk = BitVec.ofNat 32 slotBase
  switched : u.stkReadReadyAt ≤ u.wallClock
  cells : ∀ i w, xs[i]? = some w →
    u.tcsMem.getD (slotBase+32+i) 0 = w ∧
    u.tcsReady.getD (slotBase+32+i) 0 ≤ u.wallClock

theorem Live.read {u : CoreState} {xs i w} (h : Live u xs) (atSlot : xs[i]? = some w) :
    readTcs u (window i) = some w := by
  obtain ⟨val,ok⟩ := h.cells i w atSlot
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp atSlot).choose h.room
  rw [read_slot u i small h.base h.switched ok,val]

theorem Live.later {B : Type} {u v : State B} {xs}
    (h : Live u.toCoreState xs) (frame : Straight.Frame u v)
    (clock : u.wallClock ≤ v.wallClock) :
    Live v.toCoreState xs := by
  refine ⟨h.room,frame.stack.trans h.base,by rw [frame.switched];exact Nat.le_trans h.switched clock,?_⟩
  intro i w hi
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hi).choose h.room
  change i < 120 at small
  have idx : slotBase+32+i < 4096 := by unfold slotBase; omega
  obtain ⟨mem,time⟩ := frame.data ⟨_,idx⟩ (by change 32 ≤ slotBase+32+i; omega)
  obtain ⟨a,b⟩ := h.cells i w hi
  simp [Vector.getD,idx] at a b ⊢
  exact ⟨mem.trans a,Nat.le_trans (Nat.le_of_eq time) (Nat.le_trans b clock)⟩


theorem Live.timer {B : Type} [BoardIO B] {u : State B} {p : Plan s} {b : Binding s}
    (h : Live u.toCoreState (p.values b)) (a : Arm s) {j : Nat}
    (slot : a.slot = p.inputs.size+j) (selected : p.timers[j]? = some a.timer)
    (origin : Int) (atArm : (u.wallClock : Int) = origin + (a.arm.eval b).cycles)
    (ready : Ready u) (room : u.pc+1 < ichCapacity) :
    ∃ v, waitView v = waitView u ∧ v.resumeMisaligned = false ∧ v.pendingResume = false ∧
      v.rsm = 4 ∧ v.chiStaged = none ∧ runBody u [a.instr,timerHold] = some v ∧ v.pc = u.pc+2 ∧ v.holdAt = none ∧
      (v.wallClock : Int) = origin + (a.nextFetch.eval b).cycles ∧
      v.fetchAt = v.wallClock ∧ v.ext.deadline = none := by
  apply resume_at_fetch _ _ b _ a.exact u _ origin atArm ready.toIssueReady room
    ready.idle ready.clear
  apply h.read
  rw [Plan.values,slot,List.getElem?_append_right (by simp [Plan.payload])]
  simp [Plan.payload,selected]

/-- A slice of the installation input vector. Offsets count operands,
not cycles, so wide fields consume exactly one cell. -/
def Slice (xs : List Word) (start : Nat) (ys : List Word) :=
  ∀ i w, ys[i]? = some w → xs[start+i]? = some w

theorem Slice.tail {xs n w ys} (h : Slice xs n (w :: ys)) : Slice xs (n+1) ys := by
  intro i z hz
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact h (i+1) z hz

theorem Slice.head {xs n w ys} (h : Slice xs n (w :: ys)) : xs[n]? = some w :=
  h 0 w rfl

end Pipeline.RTMQ.Onboard
