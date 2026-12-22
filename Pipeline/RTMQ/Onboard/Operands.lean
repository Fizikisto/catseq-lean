import Pipeline.RTMQ.Onboard.Slots
import RTMQ.Conversion.BoardToSchedule.RwgProgress

namespace Pipeline.RTMQ.Onboard
open RTMQ.Spec RTMQ.IR RTMQ.Lowering CoreDefs Straight
open RTMQ.Controller.Onboard
variable {B : Type} [BoardIO B]

private theorem overwrite (x y : Word) : masked x (-1) y = y := by
  simp [masked]
  exact BitVec.and_allOnes

private theorem fullMask (s : State B) (a : CsrAddr) (v : Word)
    (ge : 0x18 ≤ a) (kind : BoardIO.kind s.ext.board a = some .subfile)
    (peek : ∃ old, csrValue {s with gloStaged := none,chiStaged := none} a false = some old)
    (h : Put s a (-1) v out) :
    writeCsr {s with gloStaged := none,chiStaged := none} a .next (some (-1)) v 0 =
      some (written s a .subfile out,false) := by
  obtain ⟨old,read⟩ := peek
  have nz : a ≠ 0#8 := by intro e; rw [e] at ge;contradiction
  have ne : a ≠ 3#8 := by intro e; rw [e] at ge;contradiction
  simp +ground [writeCsr,device_class _ a ge,kind,read,nz,ne]
  erw [overwrite]
  erw [put_step s a .subfile _ _ ge h]
  simp [nz]

theorem write_window (s : State B) (q : Ready s) {xs n v} (live : Live s.toCoreState xs)
    (slot : xs[n]? = some v) (_one : s.tcsReady.getD 1 0 ≤ s.wallClock)
    (a : CsrAddr) (ge : 0x18 ≤ a) (kind : BoardIO.kind s.ext.board a = some .subfile)
    (peek : ∃ old, csrValue {s with gloStaged := none,chiStaged := none} a false = some old)
    (h : Put s a (-1) v out) (room : s.pc+1 < ichCapacity) :
    ∃ u, Transfer s u [amkWriteSubfile a (.reg (window n))] out ∧ u.cursor = s.cursor ∧
      Live u.toCoreState xs ∧ u.tcsReady = s.tcsReady := by
  let w := amkWriteSubfile a (.reg (window n))
  let base := written s a .subfile out
  let u := finish s base w false
  have mask : readTcs s.toCoreState 1#8 = some (-1) := by
    simp +ground [readTcs,tcsIndex,fixedGprLimit,guard]
  have rd := live.read slot
  have iss : issue s w = some (base,false) := by
    simp +ground [w,amkWriteSubfile,issue,mask,rd]
    exact fullMask s a v ge kind peek h
  have t : Transfer s u [w] out := by
    refine ⟨?_,⟨⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,q.enabled,?_,rfl⟩,
      rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,fun _ _ => ⟨rfl,rfl⟩⟩
    · change (stepInstr s w).bind some = _
      rw [step_of_issue q.toIssueReady iss,settle_idle (finish s base w false) q.idle]; rfl
    · simp [u,base,finish,written,q.clear]
  exact ⟨u,t,rfl,live.later t.frame (Nat.le_succ _),rfl⟩


open Rwg
variable {caps : RwgCaps}

private theorem facts (i : Fin 11) :
    0x24 ≤ addr i ∧ (pofAddr ≤ addr i && addr i ≤ ap3Addr) = true ∧
      (addr i).toNat - 0x24 = i.val := by
  revert i; decide

private theorem peekRow (s : Machine caps) (r : ToneRow)
    (sel : Selected s r.lane) (legal : Legal caps r) :
    ∃ old, csrValue {s with gloStaged := none,chiStaged := none} (addr r.row) false = some old := by
  obtain ⟨ge,inside,idx⟩ := facts r.row
  have below {a : CsrAddr} (lt : a < 0x24) : (addr r.row == a) = false := by
    rw [beq_eq_false_iff_ne]
    intro e;rw [e] at ge;exact Nat.not_lt_of_ge ge lt
  simp +ground (disch := decide) [csrValue,below,Peripherals.get,cohGet,BoardIO.get]
  have selector : BoardIO.selector s.ext.board (addr r.row) = fteAddr :=
    (by decide : ∀ i : Fin 11, BoardIO.selector ({} : RwgState .full) (addr i) = fteAddr) r.row
  have selected : bank s.toCoreState (BoardIO.selector s.ext.board (addr r.row)) = r.lane.val :=
    selector.symm ▸ sel
  erw [ite_eq_left inside,selected]
  simp [idx,legal.enabled,guard]


/-- The old table entry is accessible on every enabled selected lane.
Full-mask AMK therefore has exactly the row effect used by literal P3 code. -/
theorem row_window (s : Machine caps) (q : Ready s) (r : ToneRow) (legal : Legal caps r)
    (sel : Selected s r.lane) (time : s.ext.board.portReady.getD (r.lane.val/32) 0 ≤ s.wallClock)
    {xs n} (live : Live s.toCoreState xs) (slot : xs[n]? = some r.value)
    (one : s.tcsReady.getD 1 0 ≤ s.wallClock) (room : s.pc+1 < ichCapacity) :
    ∃ u, Transfer s u [amkWriteSubfile (addr r.row) (.reg (window n))] (setRow s.ext.board r) ∧
      Selected u r.lane ∧ Live u.toCoreState xs ∧ u.tcsReady = s.tcsReady := by
  have k : BoardIO.kind s.ext.board (addr r.row) = some .subfile :=
    (by decide : ∀ i : Fin 11, BoardIO.kind ({} : RwgState .full) (addr i) = some .subfile) r.row
  obtain ⟨u,t,cur,h⟩ := write_window s q live slot one (addr r.row)
    (BitVec.le_trans (by decide : 0x18#8 ≤ 0x24) (facts r.row).1)
    k (peekRow s r sel legal) (out := setRow s.ext.board r) (by
      intro d cursor clock
      exact write_ready _ d r legal (by unfold bank; rw [cursor];exact sel) (clock.symm ▸ time)) room
  exact ⟨u,t,by unfold Selected bank; rw [cur]; exact sel,h⟩


theorem wide_window (s : Machine caps) (q : Ready s) (r : ToneRow) (legal : Legal caps r)
    (sel : Selected s r.lane) (time : s.ext.board.portReady.getD (r.lane.val/32) 0 ≤ s.wallClock+1)
    {xs n} (live : Live s.toCoreState xs) (slot : xs[n]? = some r.value)
    (one : s.tcsReady.getD 1 0 ≤ s.wallClock+1) (room : s.pc+2 < ichCapacity) :
    ∃ u, Transfer s u [.nop .next, amkWriteSubfile (addr r.row) (.reg (window n))]
      (setRow s.ext.board r) ∧ Selected u r.lane ∧ Live u.toCoreState xs ∧ u.tcsReady = s.tcsReady := by
  have advance : Transfer s (afterNop s) [.nop .next] s.ext.board := by
    refine ⟨?_,⟨⟨⟨rfl,q.aligned,rfl,by change s.pc+1 < _; omega⟩,q.idle⟩,q.enabled,q.clear,rfl⟩,
      rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,fun _ _ => ⟨rfl,rfl⟩⟩
    change (stepInstr s (.nop .next)).bind some = _
    rw [nop_next_step s q.toIssueReady q.idle]; rfl
  obtain ⟨u,step,h⟩ := row_window (afterNop s) advance.ready r legal sel time
    (live.later advance.frame (Nat.le_succ _)) slot one room
  exact ⟨u,advance.append step,h⟩


open CatSeq.Template Conversion.CatSeqToRTMQ.Host
variable {schema : Schema}

/-- Relate complete materializations to their physical register operands.
Keeping the source field indivisible excludes splitting a CHI/CLO pair
or treating a fixed low half as an independent slot. -/
inductive Relocated (b : Binding schema) (xs : List Word) : List (Materialization schema) → List Instr → Prop
  | nil : Relocated b xs [] []
  | fixed {a code w} : Relocated b xs a code → Relocated b xs (.fixed w :: a) (w :: code)
  | narrow {a code n} (addr : CsrAddr) (v : Operand schema (BitVec 20)) :
      xs[n]? = some ((v.eval b).zeroExtend 32) → Relocated b xs a code →
      Relocated b xs (.narrow addr v :: a) (amkWriteSubfile addr (.reg (window n)) :: code)
  | wide {a code n} (addr : CsrAddr) (v : Operand schema Word) :
      xs[n]? = some (v.eval b) → Relocated b xs a code →
      Relocated b xs (.wide addr v :: a)
        (.nop .next :: amkWriteSubfile addr (.reg (window n)) :: code)

theorem relocate_work (b : Binding schema) (xs : List Word) (n : Nat) (work : List (Materialization schema))
    (placed : Slice xs n ((materialize n work).1.map (Codec.word b))) :
    Relocated b xs work (materialize n work).2 := by
  induction work generalizing n with
  | nil => exact .nil
  | cons x work ih =>
    cases x with
    | fixed w => exact .fixed (ih n placed)
    | narrow a v =>
      simp only [materialize,Materialization.inputs,List.map_cons] at placed
      exact .narrow a _ placed.head (ih _ placed.tail)
    | wide a v =>
      simp only [materialize,Materialization.inputs,List.map_cons] at placed
      exact .wide a _ placed.head (ih _ placed.tail)

namespace Relocated
variable {b : Binding schema} {xs : List Word} {work : List (Materialization schema)} {code : List Instr}

theorem width (h : Relocated b xs work code) : code.length = (work.map Materialization.cost).sum := by
  induction h <;> simp [Materialization.cost, *] <;> omega

theorem split {left right : List (Materialization schema)}
    (h : Relocated b xs (left ++ right) code) :
    ∃ a z, code = a ++ z ∧ Relocated b xs left a ∧ Relocated b xs right z := by
  induction left generalizing code with
  | nil => exact ⟨[],_,rfl,.nil,h⟩
  | cons x l ih =>
    rw [List.cons_append] at h
    cases h with
    | fixed tail =>
      obtain ⟨a,z,rfl,h,k⟩ := ih tail
      exact ⟨_::a,z,rfl,.fixed h,k⟩
    | narrow u v val tail =>
      obtain ⟨a,z,rfl,h,k⟩ := ih tail
      exact ⟨_::a,z,rfl,.narrow u v val h,k⟩
    | wide u v val tail =>
      obtain ⟨a,z,rfl,h,k⟩ := ih tail
      exact ⟨_::_::a,z,rfl,.wide u v val h,k⟩

theorem literal {ws : List Instr} (h : Relocated b xs (ws.map .fixed) code) : code = ws := by
  induction ws generalizing code with
  | nil => cases h;rfl
  | cons w ws ih =>
    cases h with
    | fixed tail => exact congrArg (w :: ·) (ih tail)

end Relocated
end Pipeline.RTMQ.Onboard
