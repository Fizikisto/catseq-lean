import RTMQ.Conversion.ScheduleToMachine.RwgCalendar

namespace RTMQ.Lowering.IslandScheduler
open RTMQ.Spec RTMQ.IR Scheduling.Placement

variable {fixed : List (RigidIssue Work)} {fits : Work → Nat → Bool} {span : Nat}
  {c : Plan span fixed fits} {ctx : Deadline} {book : Booking} {plan : PeripheralPlan}

namespace Servo

private theorem bind_ok {α β ε : Type} {b : β} {x : Except ε α} {f : α → Except ε β}
    (ok : (x >>= f) = Except.ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok => exact ⟨_,rfl,ok⟩
  | error => contradiction

abbrev Cursor (span : Nat) (fixed : List (RigidIssue Work)) (fits : Work → Nat → Bool) :=
  CycleExpr × Nat × Plan span fixed fits × Booking

/-- The plan for a transaction is packed backwards. The resulting
    configuration instructions still run in the caller's field order. -/
inductive Atoms (ctx : Deadline) (lo : Nat) :
    Nat → List (List Instr) → List Allocation → Prop where
  | nil (window : lo ≤ hi) : Atoms ctx lo hi [] []
  | push (edge : t.b + words.length ≤ hi) (pos : words.length ≠ 0)
      (earlier : Atoms ctx lo t.b ops xs) :
      Atoms ctx lo hi (ops ++ [words]) (xs ++ [preload ctx t words])

variable {lo : Nat} {tail : CycleExpr}

private theorem backward {xs : List (List Instr)} {a z : Cursor span fixed fits} {ε : Type}
    {f : List Instr → Cursor span fixed fits → Except ε (ForInStep (Cursor span fixed fits))}
    (window : lo ≤ a.1.b)
    (run : forIn xs a f = .ok z)
    (step : ∀ words ∈ xs, ∀ v y, f words v = .ok y →
      ∃ u, y = .yield u ∧ lo ≤ u.1.b ∧ u.1.b + words.length ≤ v.1.b ∧
        words.length ≠ 0 ∧ u.2.2.1.rows.allocations.Perm
          (preload ctx u.1 words :: v.2.2.1.rows.allocations)) :
    ∃ rows, Atoms ctx lo a.1.b xs.reverse rows ∧
      z.2.2.1.rows.allocations.Perm (rows ++ a.2.2.1.rows.allocations) := by
  induction xs generalizing a with
  | nil =>
    rw [List.forIn_nil] at run
    cases run
    exact ⟨[],.nil window,.refl _⟩
  | cons w ws ih =>
    rw [List.forIn_cons] at run
    obtain ⟨y,h,r⟩ := bind_ok run
    obtain ⟨u,rfl,low,high,pos,perm⟩ := step w (.head _) a y h
    obtain ⟨rows,trace,more⟩ := ih low r (fun x hx => step x (.tail _ hx))
    rw [List.reverse_cons]
    exact ⟨_,.push high pos trace,by rw [List.append_assoc];exact more.trans (perm.append_left _)⟩

def trailer (p : PeripheralPlan) := p.prepare.drop p.servoAtoms.flatten.length

theorem extract {out leases rest}
    (servo : plan.servoWrites.isEmpty = false)
    (atoms : ∀ w ∈ plan.servoAtoms, w.length ≠ 0)
    (positive : (trailer plan).length ≠ 0)
    (ok : schedulePeripheral span ctx .rsp book plan .machine c leases = .ok out)
    (before : c.rows.allocations.Perm (issued ctx plan.issue :: rest)) :
    out.1.servoFence = later ctx.calibratedIssueCycle 1 ∧
    ∃ t xs, Atoms ctx book.servoFence.b t.b plan.servoAtoms xs ∧
      t.b + (trailer plan).length = ctx.calibratedIssueCycle.b ∧
      out.2.1.rows.allocations.Perm (xs ++
        preload ctx t (trailer plan) :: issued ctx (plan.withScratch 6).issue :: rest) := by
  simp only [schedulePeripheral,servo,Bool.not_false,↓reduceIte] at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  split at ok <;> try contradiction
  rename_i t early
  split at ok <;> try contradiction
  rename_i win
  obtain ⟨first,prepared,ok⟩ := bind_ok ok
  obtain ⟨cursor,loop,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,refined,done⟩ := bind_ok ok
  cases done
  refine ⟨rfl,t,?_⟩
  have earlierBound : ∀ u : CycleExpr, Scheduling.Placement.before span (frontier span book.callFence book.servoFence) u →
      book.servoFence.b ≤ u.b := by
    intro u h
    have a := frontier_sound book.callFence book.servoFence (Nat.zero_le span)
    have b := before_sound h (Nat.zero_le span)
    simp only [Scheduling.CycleExpr.eval,Nat.mul_zero] at a b
    omega
  have step := backward (ctx := ctx) (lo := book.servoFence.b) (a := (t,_,first,book))
    (earlierBound t win) loop

  have chain : ∃ xs, Atoms ctx book.servoFence.b t.b plan.servoAtoms xs ∧
      cursor.2.2.1.rows.allocations.Perm (xs ++ first.rows.allocations) := by
    rw [List.reverse_reverse] at step
    apply step
    intro w hw v y run
    split at run <;> try contradiction
    rename_i slot _
    obtain ⟨next,add,run⟩ := bind_ok run
    split at run <;> try contradiction
    obtain ⟨_,_,done⟩ := bind_ok run
    cases done
    have bounds := slot.property 0 (Nat.zero_le span)
    have a := frontier_sound book.callFence book.servoFence (Nat.zero_le span)
    simp only [Scheduling.CycleExpr.eval,Nat.mul_zero] at bounds a
    have pos := atoms w (List.mem_reverse.mp hw)
    exact ⟨_,rfl,by change _ ≤ slot.val.b;omega,by change slot.val.b + _ ≤ _;omega,pos,
      (Plan.prepared pos add).allocations⟩
  obtain ⟨xs,ordered,more⟩ := chain
  refine ⟨xs,ordered,?_,?_⟩
  · simp [earlier,guard,Option.bind_eq_some_iff] at early
    obtain ⟨low,rfl⟩ := early
    simp [trailer]; omega
  have setup : first.rows.allocations.Perm (preload ctx t (trailer plan) :: c.rows.allocations) :=
    (Plan.prepared positive prepared).allocations
  have placed := more.trans ((setup.trans (before.cons _)).append_left _)
  rw [← List.singleton_append,← List.append_assoc] at placed ⊢
  exact (Plan.replaced refined (placed.trans List.perm_middle)).trans List.perm_middle.symm

end Servo

inductive RspWrite : RspOp → Prop where
  | dac : RspWrite (.dacInp i v)
  | adc : RspWrite (.extAdc v)
  | dds : RspWrite (.extDds v)
  | servo : RspWrite (.servo i a ds)

def RspOnly (sites : List (CycleExpr × Site .rsp)) :=
  ∀ s ∈ sites, ∃ op, s.2.op = .peripheral op ∧ RspWrite op

namespace Servo

def Inputs (ctx : Deadline) (t : CycleExpr) (p : PeripheralPlan) :=
  [preload ctx t p.prepare,issued ctx p.issue]

inductive Transaction (fence : Nat) (ctx : Deadline) : RspOp → List Allocation → Nat → Prop where
  | ordinary (op : RspOp) (allowed : RspWrite op)
      (plain : (op.lower 19).servoWrites = [])
      (time : t.b + (op.lower 19).prepare.length = ctx.calibratedIssueCycle.b) :
      Transaction fence ctx op (Inputs ctx t (op.lower 19)) fence
  | config (ordered : Atoms ctx fence t.b (servoAtoms i none ds) xs)
      (time : t.b + (trailer (RspOp.servoPlan i a ds)).length = ctx.calibratedIssueCycle.b) :
      Transaction fence ctx (.servo i a ds)
        (xs ++ preload ctx t (trailer (RspOp.servoPlan i a ds)) ::
          [issued ctx (RspOp.servoPlan i a ds).issue]) (ctx.calibratedIssueCycle.b+1)

private theorem simple {op : RspOp} {leases out rest}
    (allowed : RspWrite op)
    (plain : (op.lower 19).servoWrites = [])
    (notPdm : pdmIssue (op.lower 19) = false)
    (direct : (op.lower 19).splitMask = none)
    (prep : (op.lower 19).prepare.isEmpty = false)
    (ok : schedulePeripheral span ctx .rsp book (op.lower 19) .machine c leases = .ok out)
    (prior : c.rows.allocations.Perm (issued ctx (op.lower 19).issue :: rest)) :
    ∃ xs, Transaction book.servoFence.b ctx op xs out.1.servoFence.b ∧
      out.2.1.rows.allocations.Perm (xs ++ rest) := by
  obtain ⟨t,paid,time,cost,eq,setup⟩ := schedulePeripheral_direct plain ok
  simp only [notPdm,Bool.false_eq_true,↓reduceIte] at time cost setup
  obtain ⟨xs,placed,perm⟩ := setup.placed prior
  have fence : out.1.servoFence = book.servoFence := by rw [eq];exact cost.fence
  generalize out.2.2 = other at placed
  cases placed with
  | split wide => rw [direct] at wide;contradiction
  | direct =>
    rw [fence]
    refine ⟨_,.ordinary (t := t) op allowed plain ?_,?_⟩
    · simp [earlier,guard,Option.bind_eq_some_iff] at time
      obtain ⟨low,rfl⟩ := time
      simp;omega
    simp only [prep,Bool.false_eq_true,↓reduceIte,PeripheralPlan.withScratch,direct] at perm
    exact perm

private theorem nonempty {i last ds} : ∀ w ∈ servoAtoms i last ds, w.length ≠ 0 := by
  induction ds generalizing last with
  | nil => simp [servoAtoms]
  | cons d ds ih =>
    rw [servoAtoms,List.forall_mem_cons]
    refine ⟨?_,ih⟩
    unfold compactWrite
    split <;> split <;> simp [writeWord]

theorem trailer_words (i : Fin 2) (a : ServoAnchor) (ds : List DspSetting) :
    trailer (RspOp.servoPlan i a ds) =
      (selectBank a.addr i.val :: compactWrite a.addr a.value).dropLast := by
  simp [trailer,RspOp.servoPlan]

theorem transaction {op : RspOp} {leases out rest}
    (allowed : RspWrite op)
    (ok : schedulePeripheral span ctx .rsp book (op.lower 19) .machine c leases = .ok out)
    (prior : c.rows.allocations.Perm (issued ctx (op.lower 19).issue :: rest)) :
    ∃ xs, Transaction book.servoFence.b ctx op xs out.1.servoFence.b ∧
      out.2.1.rows.allocations.Perm (xs ++ rest) := by
  cases allowed with
  | dac => exact simple .dac rfl rfl rfl rfl ok prior
  | adc => exact simple .adc rfl rfl rfl rfl ok prior
  | dds => exact simple .dds rfl rfl rfl rfl ok prior
  | @servo i a ds =>
    have active : (RspOp.servoPlan i a ds).servoWrites.isEmpty = false := by
      simp [RspOp.servoPlan]
    have pos : (trailer (RspOp.servoPlan i a ds)).length ≠ 0 := by
      rw [trailer_words];unfold compactWrite;split <;> simp [writeWord]
    obtain ⟨fence,t,xs,ordered,time,perm⟩ := extract active nonempty pos ok prior
    rw [fence]
    refine ⟨_,.config ordered time,?_⟩
    have direct : (RspOp.servoPlan i a ds).splitMask = none := rfl
    simpa [PeripheralPlan.withScratch,direct] using perm

inductive Transactions :
    Nat → List (CycleExpr × Site .rsp) → List Allocation → Prop where
  | done : Transactions fence [] []
  | step {ctx : Deadline} (stamp : ctx.calibratedIssueCycle = due)
      (current : Transaction fence ctx op xs next)
      (tail : Transactions next sites ys) :
      Transactions fence ((due,⟨t,ch,.peripheral op⟩)::sites) (xs ++ ys)

private theorem placed {sites fs jobs} {p q : Packing span fixed fits}
    {rest : List Allocation} (h : RspSites sites fs jobs)
    (only : RspOnly sites)
    (steps : Packing.Steps p jobs q)
    (before : p.calendar.rows.allocations.Perm (fs.map RigidIssue.allocation ++ rest)) :
    ∃ xs, Transactions p.book.servoFence.b sites xs ∧
      q.calendar.rows.allocations.Perm (xs ++ rest) := by
  induction h generalizing p rest with
  | nil => cases steps;exact ⟨[],.done,before⟩
  | @issue due desired ch op sites fs jobs ctx stamp tail ih =>
    obtain ⟨b,cal,after,ok,more⟩ := steps.issue
    have first : p.calendar.rows.allocations.Perm
        (issued ctx (op.lower 19).issue :: (fs.map RigidIssue.allocation ++ rest)) := by
      rw [← stamp] at before
      exact before
    obtain ⟨v,eq,cmd⟩ := only _ (.head _)
    cases eq
    obtain ⟨xs,current,perm⟩ := transaction cmd ok first
    have later := permPrepend perm (List.Perm.refl (fs.map RigidIssue.allocation ++ rest))
    obtain ⟨ys,done,out⟩ := ih (fun x hx => only x (.tail _ hx)) more later
    exact ⟨_,.step stamp current done,permFinish out⟩

theorem scheduled {sites board servo varying rows boundary}
    (allowed : RspOnly sites)
    (ok : packBoard lookup span board sites servo varying #[] = .ok (rows,boundary)) :
    ∃ xs, Transactions 0 sites xs ∧ rows.allocations.Perm xs := by
  obtain ⟨fs,jobs,fits,start,last,h,run,rfl,exit⟩ := packBoard_rsp (fun i hi =>
    let ⟨op,eq,_⟩ := allowed i hi; ⟨op,eq⟩) ok
  have init : start.plan.rows.allocations.Perm (fs.map RigidIssue.allocation ++ []) := by
    rw [List.append_nil]
    apply (Plan.allocated start.records).trans
    rw [List.map_reverse]
    exact List.reverse_perm _
  obtain ⟨xs,assigned,perm⟩ := placed h allowed run init
  exact ⟨xs,assigned,by simpa using perm⟩

end Servo
end RTMQ.Lowering.IslandScheduler

namespace RTMQ.Lowering.IslandScheduler.Servo
open RTMQ.Spec RTMQ.IR Scheduling.Placement

private theorem Atoms.window {ctx : Deadline} {lo hi ops xs}
    (h : Atoms ctx lo hi ops xs) : lo ≤ hi := by
  induction h with
  | nil w => exact w
  | push edge _ _ ih => omega

/-- Each bare anchor occupies its contiguous selector/literal trailer
through the issue. Recover its actual lower fence from the calendar. -/
theorem bare_window {ctx : Deadline} {i a xs next lo}
    (h : Transaction lo ctx (.servo i a []) xs next) :
    lo + (RspOp.servoPlan i a).cycles ≤ ctx.calibratedIssueCycle.b + 1 ∧
    next = ctx.calibratedIssueCycle.b + 1 := by
  cases h with
  | ordinary _ _ plain => simp [RspOp.lower,RspOp.servoPlan] at plain
  | config ordered time =>
    have bound := ordered.window
    have eq : trailer (RspOp.servoPlan i a []) = (RspOp.servoPlan i a []).prepare := by
      simp [trailer,RspOp.servoPlan,servoAtoms]
    rw [eq] at time
    unfold PeripheralPlan.cycles
    omega

/-- The shared fence ties the two reservations together. At the derived
enable spacing there is no free slot inside the compound window. -/
theorem resume_window {route gate : Deadline} {i v xs ys mid next lo}
    (left : Transaction lo route (.servo i (.route v) []) xs mid)
    (right : Transaction mid gate (.servo i .start []) ys next)
    (adjacent : gate.calibratedIssueCycle.b = route.calibratedIssueCycle.b + RspOp.enableCycles) :
    lo + 5 ≤ next ∧ next = gate.calibratedIssueCycle.b + 1 ∧ mid + 2 = next := by
  obtain ⟨l,h⟩ := bare_window left
  obtain ⟨_,g⟩ := bare_window right
  have len : (RspOp.servoPlan i (.route v)).cycles = 3 := by
    rw [← RspOp.releaseCycles_eq_plan]
    rfl
  have two : RspOp.enableCycles = 2 := rfl
  omega

end RTMQ.Lowering.IslandScheduler.Servo
