import Pipeline.RTMQ.Onboard.LinkedCall

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Preparation Straight CoreDefs
variable {s : Schema} {k : BoardKind} {p : Plan s} {b : Binding s} {args : List Reg}
variable {B : Type} [BoardIO B] {u : State B}

open ImageReplay CommitLog Host.Coherent
variable [Logged B] [Observer B] {im : Array Word}

/-- Before the first timer, only the inputs are live. At each return
the latest value is still in the result register, with one copy pending. -/
inductive Pending (u : State B) (payload : List Word) : List Word → List Instr → Prop
  | first (inputs : Caller u payload) : Pending u payload [] []
  | next {done value} (last : Caller u (payload ++ done))
      (answer : readTcs u.toCoreState (argReg 0) = some value) :
      Pending u payload (done ++ [value]) [copy (window (payload.length+done.length)) (argReg 0)]

theorem Pending.run {payload done code} (old : Pending u payload done code)
    (width : (payload ++ done).length ≤ RTMQ.RegisterWindow.driverWidth)
    (room : u.pc+code.length < ichCapacity)
    (placed : EncodedAt im u.pc code) :
    ∃ v, Silent im u v ∧ Caller v payload ∧ Protected u v ∧
      v.pc = u.pc+code.length ∧ v.wallClock = u.wallClock+code.length ∧
      Filled v.toCoreState (payload ++ done) (v.wallClock+1) := by
  cases old with
  | first q =>
    have step := Exec.nil (w := fun _ => False) q.quiet
    refine ⟨u,prep_silent step q.fresh placed,q,.straight step id id,rfl,rfl,?_⟩
    simp only [List.append_nil]
    intro i v hv
    exact ⟨(q.slots.cells i v hv).1,Nat.le.step (q.slots.cells i v hv).2⟩
  | @next prev value q ans =>
    rw [← List.append_assoc,List.length_append,List.length_singleton] at width
    rw [← List.length_append] at placed ⊢
    obtain ⟨v,step,filled⟩ := append_result q.quiet room q.slots.base q.sw width q.slots.cells ans
    have safe : Protected u v :=
      .straight step (by simp [slotAddr,slotBase];omega) (by simp [slotAddr,slotBase];omega)
    refine ⟨v,prep_silent step q.fresh placed,?_,safe,step.pc,step.clock,?_⟩
    · have slots := q.slots.prefix
      have live : Live v.toCoreState payload := by
        refine ⟨slots.room,step.stack.trans slots.base,by rw [step.read,step.clock];exact Nat.le_trans slots.switched (Nat.le_add_right ..),?_⟩
        intro i w mem
        have small := (List.getElem?_eq_some_iff.mp mem).choose
        exact step.preserve (slots.cells i w mem) (by simp [slotAddr];omega) (by rw [step.clock];omega)
      exact ⟨step.ready,q.fresh.after (congrArg CohExt.board step.ext) (by rw [step.clock];omega),
        exec_link step q.link,step.clean q.clean,live,by rw [step.write,step.clock];exact Nat.le_trans q.sw (Nat.le_add_right ..),
        by rw [step.mask];exact q.upper,step.pending.trans q.clear⟩
    · rw [← List.append_assoc]
      exact filled


variable {blocks : Array LinkBlock} {sym : SymTab}

theorem Pending.invoke {t : Timer s} {code done pending} (leaf : Leaf k p t args code)
    {idx dest back : Nat} (ok : linkProgram blocks = some (sym,im))
    (entry : sym.entryPc[idx]? = some u.pc)
    (atBlock : blocks[idx]? = some ⟨pending ++ moves 0 args,.call dest back⟩)
    (callee : blocks[dest]? = some ⟨code,.retLnk⟩)
    (old : Pending u (p.payload b) done pending)
    (width : (p.payload b ++ done).length ≤ RTMQ.RegisterWindow.driverWidth) :
    ∃ v, Silent im u v ∧ Protected u v ∧ sym.entryPc[back]? = some v.pc ∧
      v.wallClock = u.wallClock+pending.length+args.length+10+code.length+10 ∧
      Pending v (p.payload b) (done ++ [t.result b])
        [copy (window ((p.payload b).length+done.length)) (argReg 0)] := by
  obtain ⟨_,_,_,room,placed,_⟩ := linked_call ok entry atBlock
  obtain ⟨a,first,q,keep,pc,clock,filled⟩ := old.run width (by omega) placed
  obtain ⟨v,run,qv,frame,atBack,dt,res⟩ := leaf.linked ok entry atBlock callee pc q width filled
  exact ⟨v,first.trans run,keep.trans frame,atBack,by rw [dt,clock],.next qv res⟩

def enabled (u : State B) := finish u (rsm u 4) runningRsm false

theorem Pending.enable {payload done code} (old : Pending u payload done code)
    (width : (payload ++ done).length ≤ RTMQ.RegisterWindow.driverWidth)
    (room : u.pc+code.length+1 < ichCapacity)
    (placed : EncodedAt im u.pc (code ++ [runningRsm])) :
    ∃ v, Silent im u v ∧ Ready v ∧ Live v.toCoreState (payload ++ done) ∧
      v.pc = u.pc+code.length+1 ∧ v.wallClock = u.wallClock+code.length+1 ∧
      v.ext = u.ext ∧ v.cursor = u.cursor ∧
      v.tcsMem.getD 30 0 = u.tcsMem.getD 30 0 ∧ v.tcsReady.getD 30 0 = u.tcsReady.getD 30 0 ∧
      v.tcsReady.getD 1 0 = u.tcsReady.getD 1 0 := by
  obtain ⟨body,last⟩ := splitEncoded placed
  obtain ⟨a,first,q,frame,pc,clock,filled⟩ := old.run width (by omega) body
  have step : stepInstr a runningRsm = some (enabled a) :=
    mask_step a q.quiet q.clean q.clear q.upper 4 (by decide)
  rw [← pc] at last room
  have second := Silent.one q.fresh (firstWord last) q.quiet step rfl rfl
  refine ⟨enabled a,first.trans second,⟨⟨⟨rfl,q.quiet.aligned,rfl,room⟩,q.quiet.idle⟩,rfl,rfl,rfl⟩,
    ?_,by rw [← pc];rfl,by rw [← clock];rfl,frame.ext,frame.cursor,frame.link,frame.ready,frame.one⟩
  exact ⟨width,q.slots.base,Nat.le.step q.slots.switched,filled⟩


private theorem readback_list {u : CoreState} {xs : List Word} {is : List Nat}
    (h : xs.length = is.length) (reads : ∀ (j i : Nat) v, is[j]? = some i →
      xs[j]? = some v → readTcs u (window i) = some v) :
    is.mapM (fun i => readTcs u (window i)) = some xs := by
  induction is generalizing xs with
  | nil => simp at h; cases h; rfl
  | cons i is ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [List.mapM_cons,reads 0 i x rfl rfl]
      rw [ih (xs := xs) (by simpa using h) (fun j k v => reads (j+1) k v)]
      rfl

theorem Live.readback {u : CoreState} {xs} (h : Live u xs) :
    readyValues u xs.length = some xs := by
  apply readback_list (by simp)
  intro j i v hi hv
  have lt := (List.getElem?_eq_some_iff.mp hv).choose
  simp [lt] at hi
  subst i
  exact h.read hv

structure Prepared (u : State B) (xs : List Word) : Prop where
  slots : Live u.toCoreState xs
  enabled : u.rsm = 4
  idle : u.ext.deadline = none
  aligned : u.resumeMisaligned = false
  clear : u.pendingResume = false
  clean : u.chiStaged = none
  parked : u.holdAt = some (u.wallClock-1+holdArmCycles)
  valid : u.pc < ichCapacity

theorem Pending.hold {payload done code} (old : Pending u payload done code)
    (width : (payload ++ done).length ≤ RTMQ.RegisterWindow.driverWidth)
    (room : u.pc+code.length+2 < ichCapacity)
    (placed : EncodedAt im u.pc ((code ++ [runningRsm]) ++ [.nop .hold])) :
    ∃ v, Silent im u v ∧ Prepared v (payload ++ done) ∧
      v.pc = u.pc+code.length+2 ∧ v.wallClock = u.wallClock+code.length+2 ∧
      v.ext = u.ext ∧ v.cursor = u.cursor ∧
      v.tcsMem.getD 30 0 = u.tcsMem.getD 30 0 ∧ v.tcsReady.getD 30 0 = u.tcsReady.getD 30 0 ∧
      v.tcsReady.getD 1 0 = u.tcsReady.getD 1 0 := by
  obtain ⟨body,last⟩ := splitEncoded placed
  obtain ⟨a,first,q,live,pc,clock,h⟩ := old.enable width (by omega) body
  let v := finish a {a with gloStaged := none,chiStaged := none} (.nop .hold) false
  have step : stepInstr a (.nop .hold) = some v :=
    (step_of_issue q.toIssueReady (u := {a with gloStaged := none,chiStaged := none}) (j := false) rfl (by simp [q.clear])).trans
      (settle_idle v q.idle _)
  rw [List.length_append,List.length_singleton,← Nat.add_assoc,← pc] at last
  have second := Silent.one first.fresh (firstWord last) q.toQuiet step rfl rfl
  refine ⟨v,first.trans second,⟨?_,q.enabled,q.idle,q.aligned,?_,rfl,?_,?_⟩,
    by change a.pc+1 = _;omega,by change a.wallClock+1 = _;omega,h⟩
  · exact live.later ⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩ (Nat.le_succ _)
  · simp [v,finish,q.clear]
  · simp [v,finish,q.clear,Instr.flow]
  · change a.pc+1 < _; omega

end Pipeline.RTMQ.Onboard
