import RTMQ.Machine.WindowLemmas

namespace RTMQ.Lowering
open RTMQ.Spec CoreDefs

def linearWait (d : Nat) : List Instr :=
  List.replicate (d / 7) (.nop .pause) ++ List.replicate (d % 7) (.nop .next)

def timWait (d : Nat) : List Instr :=
  let load := BitVec.ofNat 32 (d-1)
  timerWords (load.extractLsb' 20 12) (load.extractLsb' 0 20)

/- Fixed gaps use the full-width immediate TIM only when its load (d-1)
is legal. A register arm instead writes d. Pipeline interlocks must stay
linear even when a hold would be shorter in words. -/
namespace Gap

/-- A paired immediate arms TIM one cycle later than a prepared register.
These are fetch-to-fetch budgets, including the arm itself. -/
inductive Load where
  | immediate
  | prepared

def Load.offset : Load → Nat
  | .immediate => 1
  | .prepared => 0

abbrev Load.minDelay (l : Load) := timMinLoad + l.offset
abbrev Load.maxDelay (l : Load) := 2^32 - 1 + l.offset

theorem Load.legal (l : Load) (d : Nat) :
    (l.minDelay ≤ d ∧ d ≤ l.maxDelay) ↔
    (timMinLoad ≤ d - l.offset ∧ d - l.offset < 2^32) := by
  unfold minDelay maxDelay timMinLoad
  omega

inductive Policy where
  | fixed
  | minWords
  | interlock

def useTimer (policy : Policy) (n : Nat) : Bool :=
  decide (timMinLoad < n) && match policy with
    | .fixed => true
    | .minWords => decide (3 < n / 7 + n % 7)
    | .interlock => false

def emit (policy : Policy) (n : Nat) :=
  if useTimer policy n then timWait n else linearWait n

theorem legal (h : useTimer policy n) : 11 ≤ n := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

#guard !(useTimer .fixed 10) && useTimer .fixed 11
#guard !(useTimer .interlock 1000) && useTimer .fixed (2^32)

end Gap

theorem timWait_length (d : Nat) : (timWait d).length = 3 := rfl

theorem timParts (d : Nat) (bound : d ≤ 2^32) :
    let v := BitVec.ofNat 32 (d-1)
    (v.extractLsb' 20 12 ++ v.extractLsb' 0 20).toNat = d-1 := by
  dsimp only
  have parts (v : Word) : v.extractLsb' 20 12 ++ v.extractLsb' 0 20 = v := by bv_decide
  rw [parts,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

/-- A leaf that waits before RET also needs the outstanding LNK hazards.
TIM and the fused RSM assignment each update one CSR deadline. -/
def callWaitView (s : NodeState (CohExt B)) :=
  (waitView s, s.selectorReady, s.csrReady.getD lnkAddr.toNat 0, s.stkWriteReadyAt)

private def afterIssue (s : NodeState (CohExt B)) := (callWaitView s,s.csrReady)

private theorem settleView (s u : NodeState (CohExt B)) (h : settleTimer s true = some u) :
    afterIssue u = afterIssue s ∧ u.gloStaged = s.gloStaged := by
  unfold settleTimer at h
  cases ht : s.ext.deadline with
  | none => simp [ht,Id.run, pure] at h; cases h; exact ⟨rfl,rfl⟩
  | some t =>
    simp only [ht,Id.run] at h
    split at h
    · unfold timerEvent at h
      rw [ht] at h
      split at h
      · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        cases h; exact ⟨rfl,rfl⟩
      · simp only [bind,pure,Option.bind] at h
        split at h
        · cases h; exact ⟨rfl,rfl⟩
        unfold resumeAt at h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        cases h; exact ⟨rfl,rfl⟩
    · cases h; exact ⟨rfl,rfl⟩

private theorem settleFreeClock (s u : NodeState (CohExt B)) (free : s.holdAt = none)
    (h : settleTimer s true = some u) : u.wallClock = s.wallClock := by
  cases ht : s.ext.deadline with
  | none =>
    simp [settleTimer,ht,Id.run,pure] at h
    cases h; rfl
  | some t =>
    by_cases expired : t ≤ s.wallClock
    · by_cases off : s.rsm[2] = false
      · simp [settleTimer,timerEvent,ht,expired,off,Id.run,guard] at h
        cases h; rfl
      · simp [settleTimer,timerEvent,ht,expired,off,resumeAt,free,Id.run] at h
        cases h; rfl
    · simp [settleTimer,ht,expired,free,Id.run,pure] at h
      cases h; rfl

/-- Every successful non-holding linear word has a state-independent cost,
    including a disabled timer expiring during a pause. -/
theorem linear_step_clock [BoardIO B] (s u : NodeState (CohExt B)) (i : Instr)
    (linear : i.isLinearBody = true) (exec : stepInstr s i = some u) :
    u.wallClock = s.wallClock+(if i.flow == .pause then 7 else 1) := by
  simp [Instr.isLinearBody] at linear
  unfold stepInstr stepLocal at exec
  obtain ⟨_,_,exec⟩ := Option.bind_eq_some_iff.mp exec
  obtain ⟨⟨v,j⟩,hv,exec⟩ := Option.bind_eq_some_iff.mp exec
  have hj := (body_issue_frame s i linear.1 _ hv).1
  change j = false at hj
  subst j
  exact settleFreeClock (finish s v i false) u (by simp [finish,linear.2]) exec

def linearBodyCycles (xs : List Instr) := (xs.map fun i => if i.flow == .pause then 7 else 1).sum

theorem linear_body_clock [BoardIO B] (s u : NodeState (CohExt B)) (xs : List Instr)
    (linear : xs.all Instr.isLinearBody) (exec : runBody s xs = some u) :
    u.wallClock = s.wallClock + linearBodyCycles xs := by
  induction xs generalizing s with
  | nil => cases exec; rfl
  | cons i xs ih =>
    change (stepInstr s i).bind _ = some u at exec
    obtain ⟨v,step,tail⟩ := Option.bind_eq_some_iff.mp exec
    simp only [List.all_cons,Bool.and_eq_true] at linear
    rw [ih v linear.2 tail,linear_step_clock s v i linear.1 step]
    exact Nat.add_assoc ..

theorem linearWait_length (d : Nat) : (linearWait d).length = d/7 + d%7 := by simp [linearWait]

theorem wait_linear_clock [BoardIO B] (s u : NodeState (CohExt B)) (d : Nat)
    (run : runBody s (linearWait d) = some u) : u.wallClock = s.wallClock+d := by
  have linear : (linearWait d).all Instr.isLinearBody := by
    apply List.all_eq_true.mpr
    intro i hi
    simp [linearWait] at hi
    obtain ⟨_,rfl⟩ | ⟨_,rfl⟩ := hi
    · exact nop_body_flags.2.1
    · exact nop_body_flags.1
  have h := linear_body_clock s u _ linear run
  simp +ground [linearBodyCycles,linearWait,List.sum_replicate_nat,Instr.flow,Instr.nop] at h
  omega

private theorem stepView [BoardIO B] (s u : NodeState (CohExt B)) (i : Instr)
    (raw : Vector Nat 256)
    (issueView : ∀ v j, issue s i = some (v,j) → afterIssue v = (callWaitView s,raw))
    (h : stepInstr s i = some u) : afterIssue u = (callWaitView s,raw) := by
  unfold stepInstr stepLocal at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨v,j⟩,hv,h⟩ := Option.bind_eq_some_iff.mp h
  exact (settleView (finish s v i j) u h).1.trans (issueView v j hv)

theorem timerHold_clear [Peripherals E] {s u : NodeState E}
    (run : stepInstr s timerHold = some u) : s.pendingResume = false := by
  cases h : s.pendingResume
  · rfl
  simp [stepInstr,stepLocal,timerHold,Instr.flow,guard,h] at run
  contradiction

private theorem holdView [BoardIO B] (s v u : NodeState (CohExt B)) (t : Nat)
    (tick : v.wallClock = t) (last : stepInstr v timerHold = some u)
    (prev : afterIssue v = (callWaitView s,s.csrReady.set! timAddr.toNat (t+csrGap))) :
    callWaitView u = callWaitView s ∧
    u.csrReady = (s.csrReady.set! timAddr.toNat (t+csrGap)).set! rsmAddr.toNat (t+1+csrGap) := by
  have clear := timerHold_clear last
  have step := stepView v u timerHold (v.csrReady.set! rsmAddr.toNat (v.wallClock+1+csrGap))
    (by
      intro z j h
      rw [issue_timerHold v clear] at h
      cases h
      simp +ground [afterIssue,callWaitView,waitView,timerArmed,Vector.getD,Vector.set!]) last
  simp only [afterIssue,Prod.mk.injEq] at prev step
  rw [step.1,step.2,prev.1,prev.2,tick]
  exact ⟨rfl,rfl⟩

theorem timerView [BoardIO B] (s u : NodeState (CohExt B)) (hi lo)
    (h : runBody s (timerWords hi lo) = some u) :
    callWaitView u = callWaitView s ∧
    u.csrReady = (s.csrReady.set! timAddr.toNat (s.wallClock+2+csrGap)).set! rsmAddr.toNat (s.wallClock+3+csrGap) := by
  change ((stepInstr s _).bind (fun a => (stepInstr a _).bind
    (fun b => (stepInstr b _).bind some))) = some u at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have first := stepView _ _ _ s.csrReady (by intro v j hv; cases hv; rfl) ha
  have tickB : b.wallClock = a.wallClock+1 := linear_step_clock _ _ _ rfl hb
  have tick : a.wallClock = s.wallClock+1 := linear_step_clock _ _ _ rfl ha
  have fa := Prod.mk.inj first
  refine holdView s b u (s.wallClock+2) (by omega) hc ?_
  rw [← fa.1,← fa.2,show s.wallClock+2 = a.wallClock+1 by omega]
  refine stepView _ _ _ _ ?_ hb
  intro v j hv
  simp +ground [issue,writeCsr,csrClass,commit,Peripherals.kind,Peripherals.put,cohPut] at hv
  simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at hv
  obtain ⟨_,⟨_,_,rfl⟩,rfl,_⟩ := hv
  simp +ground [afterIssue,callWaitView,waitView,Vector.getD,Vector.set!]

theorem registerView [BoardIO B] (s u : NodeState (CohExt B)) (r : Reg)
    (h : runBody s [.amk timAddr (.xp 2 0) (.reg r) .next,timerHold] = some u) :
    callWaitView u = callWaitView s ∧
    u.csrReady = (s.csrReady.set! timAddr.toNat (s.wallClock+1+csrGap)).set! rsmAddr.toNat (s.wallClock+2+csrGap) := by
  change ((stepInstr s _).bind (fun a => (stepInstr a _).bind some)) = some u at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine holdView s a u (s.wallClock+1) (linear_step_clock _ _ _ rfl ha) hb ?_
  refine stepView _ _ _ _ ?_ ha
  intro v j hv
  simp +ground [issue,writeCsr,csrClass,commit,Peripherals.kind,Peripherals.put,cohPut] at hv
  simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at hv
  obtain ⟨_,_,_,⟨_,_,rfl⟩,rfl,_⟩ := hv
  simp +ground [afterIssue,callWaitView,waitView,Vector.getD,Vector.set!]

theorem wait_tim_sound [BoardIO B] (s : NodeState (CohExt B)) (d : Nat)
    (small : 11 ≤ d) (bound : d ≤ 2^32) (q : Quiet s) (room : s.pc+2 < ichCapacity)
    (clear : s.pendingResume = false) :
    bodyAllowed (timWait d) = true ∧ ∃ u, runBody s (timWait d) = some u ∧
      u.pc = s.pc+3 ∧ u.wallClock = s.wallClock+d ∧ u.holdAt = none ∧
      u.fetchAt = u.wallClock ∧ u.ext.deadline = none ∧ waitView u = waitView s ∧
      u.resumeMisaligned = false ∧ u.pendingResume = false ∧ u.rsm = 4 ∧ u.chiStaged = none := by
  let v := BitVec.ofNat 32 (d-1)
  have parts := timParts d bound
  have valid : timMinLoad ≤ (v.extractLsb' 20 12 ++ v.extractLsb' 0 20).toNat := by
    rw [show (v.extractLsb' 20 12 ++ v.extractLsb' 0 20).toNat = d-1 from parts]
    change 10 ≤ d-1
    omega
  obtain ⟨u,hr,hp,hh,ht,hf,he,aligned,clearAfter,mask,clean⟩ := timer_wait_sound s _ _ q.toIssueReady room q.idle clear valid
  refine ⟨?_, u, hr, hp, ?_, hh, hf, he,congrArg Prod.fst (timerView _ _ _ _ hr).1,aligned,clearAfter,mask,clean⟩
  · exact (by simpa only [List.append_nil, bodyAllowed.eq_3, timWait, v] using timerWords_allowed _ _ valid [])
  · rw [ht,show (v.extractLsb' 20 12 ++ v.extractLsb' 0 20).toNat = d-1 from parts]
    omega

structure WaitFrame (s u : NodeState E) : Prop where
  memory : u.tcsMem = s.tcsMem
  ready : u.tcsReady = s.tcsReady
  stack : u.stk = s.stk
  switched : u.stkReadReadyAt = s.stkReadReadyAt
  link : u.lnk = s.lnk
  cursor : u.cursor = s.cursor
  peripheral : u.ext = s.ext
  mask : u.rsm = s.rsm
  csr : u.csrReady = s.csrReady
  selector : u.selectorReady = s.selectorReady
  stackWrite : u.stkWriteReadyAt = s.stkWriteReadyAt
  clear : s.pendingResume = false → u.pendingResume = false
  high : s.chiStaged = none → u.chiStaged = none
  low : s.gloStaged = none → u.gloStaged = none

private def nopCycles (ps : List Bool) := (ps.map fun p => if p then 7 else 1).sum

private theorem settleBefore [BoardIO B] (s : NodeState (CohExt B))
    (free : s.holdAt = none) (future : ∀ t, s.ext.deadline = some t → s.wallClock < t) :
    Peripherals.settle s true = some s := by
  cases ht : s.ext.deadline with
  | none => exact settle_idle s ht true
  | some t =>
    change settleTimer s true = _
    simp [settleTimer,ht,free,Nat.not_le_of_lt (future t ht),Id.run]; rfl

private theorem runNops [BoardIO B] (flows : List Bool) (s : NodeState (CohExt B))
    (q : IssueReady s) (future : ∀ t, s.ext.deadline = some t → s.wallClock+nopCycles flows < t)
    (room : s.pc + flows.length < ichCapacity) :
    let words := flows.map fun p => Instr.nop (if p then .pause else .next)
    let cycles := nopCycles flows
    bodyAllowed words = true ∧ ∃ u, runBody s words = some u ∧ IssueReady u ∧
      u.pc = s.pc+flows.length ∧ u.wallClock = s.wallClock+cycles ∧ WaitFrame s u := by
  induction flows generalizing s with
  | nil => exact ⟨rfl,s,rfl,q,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,id,id,id⟩⟩
  | cons p ps ih =>
    let i := Instr.nop (if p then .pause else .next)
    let base := {s with gloStaged := none, chiStaged := none}
    let u := finish s base i false
    have issueN : issue s i = some (base,false) := by cases p <;> rfl
    have pc : u.pc = s.pc+1 := rfl
    have clock : u.wallClock = s.wallClock+(if p then 7 else 1) := by cases p <;> rfl
    simp only [List.length_cons] at room
    have free : u.holdAt = none := by cases p <;> rfl
    have qu : IssueReady u := ⟨free,q.aligned,rfl,by rw [pc]; omega⟩
    have remaining (t) (ht : u.ext.deadline = some t) : u.wallClock + nopCycles ps < t := by
      have h := future t ht
      change s.wallClock + ((if p then 7 else 1) + nopCycles ps) < t at h
      rw [clock]; omega
    have step : stepInstr s i = some u := (step_of_issue q issueN (by cases p <;> rfl)).trans
      (settleBefore u free (fun t ht => by have h := remaining t ht; omega))
    obtain ⟨ok,v,run,qv,hpc,ht,f⟩ := ih u qu remaining (by rw [pc]; omega)
    refine ⟨?_,v,?_,qv,?_,?_,⟨f.memory,f.ready,f.stack,f.switched,f.link,f.cursor,f.peripheral,f.mask,f.csr,f.selector,f.stackWrite,
      fun clear => f.clear (by simp [u,finish,base,clear]),fun _ => f.high rfl,fun _ => f.low rfl⟩⟩
    · cases p <;> exact ok
    · change (stepInstr s i).bind _ = _
      rw [step]; exact run
    · simp only [List.length_cons,hpc,pc]; omega
    · change v.wallClock = s.wallClock + ((if p then 7 else 1) + nopCycles ps)
      rw [ht,clock]; omega

theorem wait_linear_before_event [BoardIO B] (s : NodeState (CohExt B)) (d : Nat)
    (q : IssueReady s) (future : ∀ t, s.ext.deadline = some t → s.wallClock+d < t)
    (room : s.pc + (linearWait d).length < ichCapacity) :
    bodyAllowed (linearWait d) = true ∧ ∃ u, runBody s (linearWait d) = some u ∧ IssueReady u ∧
      u.pc = s.pc+(linearWait d).length ∧ u.wallClock = s.wallClock+d ∧ WaitFrame s u := by
  have h := runNops (List.replicate (d/7) true ++ List.replicate (d%7) false) s q
  simp [linearWait,nopCycles,List.sum_replicate_nat,Nat.mul_comm] at h room ⊢
  rw [show 7 * (d/7) + d%7 = d by omega] at h
  exact h future room

theorem wait_linear_sound [BoardIO B] (s : NodeState (CohExt B)) (d : Nat)
    (q : Quiet s) (room : s.pc + (linearWait d).length < ichCapacity) :
    bodyAllowed (linearWait d) = true ∧ ∃ u, runBody s (linearWait d) = some u ∧ Quiet u ∧
      u.pc = s.pc+(linearWait d).length ∧ u.wallClock = s.wallClock+d ∧ WaitFrame s u := by
  obtain ⟨ok,u,run,ready,hp,ht,fr⟩ := wait_linear_before_event s d q.toIssueReady
    (by simp [q.idle]) room
  exact ⟨ok,u,run,⟨ready,by rw [fr.peripheral,q.idle]⟩,hp,ht,fr⟩

/-- A fixed gap never introduces a partial register load at a CALL boundary. -/
theorem fixed_low [BoardIO B] {s u : NodeState (CohExt B)} {n : Nat}
    (q : Quiet s) (low : s.gloStaged = none)
    (room : s.pc + (Gap.emit .fixed n).length < ichCapacity)
    (run : runBody s (Gap.emit .fixed n) = some u) : u.gloStaged = none := by
  unfold Gap.emit at room run
  split at run
  · change ((stepInstr s _).bind (fun a => (stepInstr a _).bind
      (fun b => (stepInstr b timerHold).bind some))) = some u at run
    obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨b,_,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,run,endEq⟩ := Option.bind_eq_some_iff.mp run
    cases endEq
    have clear := timerHold_clear run
    unfold stepInstr stepLocal at run
    obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨v,j⟩,hv,run⟩ := Option.bind_eq_some_iff.mp run
    rw [issue_timerHold b clear] at hv
    cases hv
    exact (settleView (finish b (timerArmed b) timerHold false) u run).2
  · rename_i no
    rw [ite_eq_right no] at room
    obtain ⟨_,v,h,_,_,_,f⟩ := wait_linear_sound s n q room
    rw [run] at h
    cases h
    exact f.low low

/-- Parse emitted words into timing primitives without consulting their
    allocator annotations. Holds are meaningful only in the timer triple. -/
inductive TimedWord where
  | issue (i : Instr)
  | timer (hi : BitVec 12) (lo : BitVec 20)

def TimedWord.words : TimedWord → List Instr
  | .issue i => [i]
  | .timer hi lo => timerWords hi lo

def TimedWord.cycles : TimedWord → Nat
  | .issue i => if i.flow == .pause then 7 else 1
  | .timer hi lo => 1 + (hi ++ lo).toNat

def parseTimedWords : List Instr → List TimedWord
  | .chi 15 hi :: .clo 15 lo .next :: timerHold :: xs =>
    .timer hi lo :: parseTimedWords xs
  | i :: xs => .issue i :: parseTimedWords xs
  | [] => []

theorem Gap.sound [BoardIO B] (s : NodeState (CohExt B)) (p : Policy)
    (n : Nat) (hi : n ≤ 2^32) (q : Quiet s) (room : s.pc + (emit p n).length < ichCapacity)
    (clear : s.pendingResume = false) :
    bodyAllowed (emit p n) ∧ ∃ u, runBody s (emit p n) = some u ∧ u.wallClock = s.wallClock+n := by
  unfold emit at room ⊢
  split at room <;> rename_i h
  · rw [ite_eq_left h]
    rw [timWait_length] at room
    obtain ⟨ok,u,run,_,clock,_⟩ := wait_tim_sound s n (legal h) hi q (by omega) clear
    exact ⟨ok,u,run,clock⟩
  · rw [ite_eq_right h]
    obtain ⟨ok,u,run,_,_,clock,_⟩ := wait_linear_sound s n q room
    exact ⟨ok,u,run,clock⟩

theorem parseTimedWords_exact (xs : List Instr) :
    (parseTimedWords xs).flatMap TimedWord.words = xs := by
  fun_induction parseTimedWords xs <;> simp_all [TimedWord.words,timerWords,timerHold]

def codeCycles (xs : List Instr) := ((parseTimedWords xs).map TimedWord.cycles).sum

private theorem linear_cons {xs : List Instr} (valid : bodyAllowed xs) (i : Instr) :
    bodyAllowed (i :: xs) = i.isLinearBody ∧
    parseTimedWords (i :: xs) = .issue i :: parseTimedWords xs := by
  have no : ∀ (a : CsrAddr) hi (b : CsrAddr) lo ys, i = .chi a hi →
      xs = .clo b lo .next :: timerHold :: ys → False := by
    rintro a hi b lo ys _ rfl
    change (_ && (false && bodyAllowed ys)) = true at valid
    simp at valid
  rw [bodyAllowed.eq_2 _ _ no,valid,Bool.and_true]
  exact ⟨rfl, parseTimedWords.eq_2 _ _ (fun hi lo => no _ hi _ lo)⟩

theorem groups_append {xs ys : List Instr} (left : bodyAllowed xs) (right : bodyAllowed ys) :
    bodyAllowed (xs ++ ys) ∧
    parseTimedWords (xs ++ ys) = parseTimedWords xs ++ parseTimedWords ys := by
  induction xs using bodyAllowed.induct with
  | case1 a hi b lo tail ih =>
    rw [bodyAllowed.eq_1] at left
    simp only [Bool.and_eq_true,beq_iff_eq] at left
    obtain ⟨⟨⟨rfl,rfl⟩,load⟩,ht⟩ := left
    obtain ⟨ok,eq⟩ := ih ht
    refine ⟨?_,?_⟩
    · simp only [List.cons_append,bodyAllowed.eq_1,beq_self_eq_true,load,ok,
        Bool.and_true]
    · change TimedWord.timer hi lo :: parseTimedWords (tail ++ ys) =
        TimedWord.timer hi lo :: (parseTimedWords tail ++ parseTimedWords ys)
      rw [eq]
  | case2 i tail no ih =>
    rw [bodyAllowed.eq_2 _ _ no] at left
    obtain ⟨hi,ht⟩ := Bool.and_eq_true_iff.mp left
    obtain ⟨ok,eq⟩ := ih ht
    rw [List.cons_append,(linear_cons ok i).1,(linear_cons ok i).2,(linear_cons ht i).2,eq]
    exact ⟨hi,rfl⟩
  | case3 => exact ⟨right,rfl⟩

theorem codeCycles_append {xs ys : List Instr} (left : bodyAllowed xs) (right : bodyAllowed ys) :
    codeCycles (xs ++ ys) = codeCycles xs + codeCycles ys := by
  simp only [codeCycles,(groups_append left right).2,List.map_append,List.sum_append]

theorem linearWait_allowed (n : Nat) : bodyAllowed (linearWait n) := by
  have rep (i : Instr) (hi : i.isLinearBody) (m : Nat) : bodyAllowed (List.replicate m i) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,(linear_cons ih i).1]; exact hi
  exact (groups_append (rep _ nop_body_flags.2.1 _) (rep _ nop_body_flags.1 _)).1

private def checkAtom [BoardIO B] (s : NodeState (CohExt B)) (a : TimedWord) :
    Option {u // runBody s a.words = some u ∧ u.wallClock = s.wallClock+a.cycles} :=
  match a with
  | .issue i => do
    if hi : i.isLinearBody then
      match h : stepInstr s i with
      | some u => return ⟨u,by simpa [TimedWord.words,runBody] using h,linear_step_clock s u i hi h⟩
      | none => none
    else none
  | .timer hi lo => do
    if h : s.holdAt = none ∧ s.resumeMisaligned = false ∧ s.wallClock = s.fetchAt ∧
        s.pc+2 < ichCapacity ∧ s.ext.deadline = none ∧ (s.rsm = 0 ∨ s.rsm = 4) ∧ s.pendingResume = false ∧
        timMinLoad ≤ (hi ++ lo).toNat then
      match hr : runBody s (timerWords hi lo) with
      | none => none
      | some u => return ⟨u,hr,by
          obtain ⟨free,aligned,clock,room,idle,_,clear,load⟩ := h
          obtain ⟨v,run,_,_,time,_⟩ := timer_wait_sound s hi lo ⟨free,aligned,clock,by omega⟩
            room idle clear load
          cases hr.symm.trans run
          exact time.trans (Nat.add_assoc ..)⟩
    else none

private def checkAtoms [BoardIO B] (s : NodeState (CohExt B)) (atoms : List TimedWord) :
    Option {u // runBody s (atoms.flatMap TimedWord.words) = some u ∧
      u.wallClock = s.wallClock+(atoms.map TimedWord.cycles).sum} :=
  match atoms with
  | [] => some ⟨s,rfl,rfl⟩
  | a::rest => do
    let ⟨v,step,time⟩ ← checkAtom s a
    let ⟨u,exec,endTime⟩ ← checkAtoms v rest
    return ⟨u,by
      change runBody s (a.words ++ rest.flatMap TimedWord.words) = some u
      simpa [runBody,List.foldlM_append] using
        (show (runBody s a.words).bind (runBody · (rest.flatMap TimedWord.words)) = some u by rw [step]; exact exec),
      by rw [endTime,time,Nat.add_assoc]; rfl⟩

def checkBodyClock [BoardIO B] (s u : NodeState (CohExt B)) (xs : List Instr)
    (run : runBody s xs = some u) : Option (PLift (u.wallClock = s.wallClock+codeCycles xs)) := do
  let ⟨v,exec,h⟩ ← checkAtoms s (parseTimedWords xs)
  return ⟨by rw [parseTimedWords_exact,run] at exec; cases exec; exact h⟩

end RTMQ.Lowering
