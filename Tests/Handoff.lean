import Tests.Reentry
namespace Tests.Reentry
open RTMQ RTMQ.Spec RTMQ.IR RTMQ.Lowering CatSeq RTMQ.Lowering.Reentry Call.Pulse
open RTMQ.Controller.Recovery
def off := Instr.amk ttlAddr (.xp 1 0) (.imm 0) .next
def plan : Plan rack where
  idle := target
  fabric := fab
  accepts := fun i s =>
    match i,s with
    | ⟨0,_⟩, x => x.wallClock == x.fetchAt && x.ext.board.dio.getD 0 0 == 0 &&
      x.ext.board.trace.head?.all fun e => e.cycle < x.wallClock
  image := fun _ => #[encode off]

def restore (s : Master.State) := RTMQ.Lowering.finish s (Master.write s 1 0) off false

def single (s : Master.State) : Snapshot rack
  | ⟨0,_⟩ => s

theorem recoverAll (s : Master.State) (q : quiet (k := .master) s) (pc : s.pc = 0)
    (ready : plan.accepts 0 s) :
    runImage (plan.image 0) 1 s = some (restore s) ∧ plan.admissible (single s) ∧
      (target.auditAt 0 (restore s)).isOk ∧ quiet (k := .master) (restore s) := by
  have accepted := ready
  change (_ == _ && _ == _ && _ ) = true at ready
  simp only [Bool.and_eq_true,beq_iff_eq,Option.all_eq_true,decide_eq_true_eq] at ready
  obtain ⟨⟨clk,dir⟩,past⟩ := ready
  have clear := q
  simp only [quiet,CoreState.excClean,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none,Bool.not_eq_true'] at clear
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨stk,mask⟩,halt⟩,pending⟩,align⟩,⟨en,flags⟩⟩,deadline⟩,lo⟩,hi⟩ := clear
  have r : Quiet s := ⟨⟨halt,align,clk,by rw [pc];decide⟩,deadline⟩
  have step : runImage (plan.image 0) 1 s = some (restore s) := fetchOne s _ off
    (by change (#[encode off])[s.pc]? = _;rw [pc];rfl) r.bound
    (Master.amk_masked_step (m := 1) (a := .xp 1 0) (b := .imm 0) (v := 0) s r (by rw [dir];simp) past (by decide) rfl rfl)
  have post : quiet (k := .master) (restore s) := by
    simp +ground [restore,RTMQ.Lowering.finish,Master.write,off,quiet,Instr.flow,stk,mask,pending,align,CoreState.excClean,en,flags,deadline]
  have matchLow : IdlePins.matches ⟨1,0⟩ (restore s).ext.board.ttl :=
    last [] 0 (p := ⟨0,0⟩) (q := ⟨1,0⟩) (m := 1) (v := 0) rfl rfl s.ext.board.ttl (by simp [IdlePins.matches])
  have ok : (target.auditAt 0 (restore s)).isOk := by
    change ((digital ⟨1,0⟩).audit .master (restore s)).isOk
    rw [audited]
    exact Bool.and_eq_true_iff.mpr ⟨matchLow,beq_iff_eq.mpr dir⟩
  refine ⟨step,?_,ok,post⟩
  have members : plan.fabric.members = [0] := rfl
  simp only [Plan.admissible,members,List.all_cons,List.all_nil,Bool.and_true]
  change (quiet (k := .master) s && s.pc == 0 && plan.accepts 0 s &&
    (runImage (plan.image 0) 1 s).any fun u => u.pc == 1 &&
      (quiet (k := .master) u && (target.auditAt 0 u).isOk)) = true
  rw [q,pc,step]
  have endPc : (restore s).pc = 1 := by change s.pc + 1 = 1; rw [pc]
  rw [accepted]
  change ((restore s).pc == 1 && (quiet (k := .master) (restore s) && (target.auditAt 0 (restore s)).isOk)) = true
  rw [endPc,post,ok];rfl


def receipts (stage : Stage) : List (Receipt rack) := [⟨0,12,stage,true⟩]
def advance := step (p := plan) abi 1

theorem return_to_idle (s : Master.State) (q : quiet (k := .master) s) (pc : s.pc = 0)
    (ready : plan.accepts 0 s) :
    advance (standby 11) (.failure .recoverable) = .fault 11 .recoverable ∧
    advance (.fault 11 .recoverable) .recover = .quiescing 12 ∧
    advance (.quiescing 12) (.ready (receipts .quiesced) (single s)) = .restoring 12 ∧
    runImage (plan.image 0) 1 s = some (restore s) ∧
    advance (.restoring 12) (.commit (receipts .restored) (single (restore s))) = standby 12 ∧
    quiet (k := .master) (restore s) ∧ (target.auditAt 0 (restore s)).isOk := by
  obtain ⟨run,ok,entry,post⟩ := recoverAll s q pc ready
  have all : plan.allIdle (single (restore s)) := by
    change ((quiet (k := .master) (restore s) && (target.auditAt 0 (restore s)).isOk) && true) = true
    rw [post,entry];rfl
  obtain ⟨fail,recover,start,done⟩ := cycle plan abi 1 11 ⟨{},.standby⟩ none (receipts .quiesced)
    (receipts .restored) _ _ (by decide +kernel) ok (by decide +kernel) all
  exact ⟨fail,recover,start,run,done,restored done 0 (by decide)⟩

def failure := (launch service 2 1).bind (runImage service 108)
def bad := failure.get (by decide +kernel)
def parked : Master.State := { bad with holdAt := none, pc := 0 }
/-- Fault detection and external quiescence are separate events. The
loader must clear HOLD and set PC, leaving the observed board intact. -/
theorem epoch_recovery :
    fault bad ∧ ¬ plan.admissible (single bad) ∧
    advance (.quiescing 12) (.ready (receipts .quiesced) (single parked)) = .restoring 12 ∧
    runImage (plan.image 0) 1 parked = some (restore parked) ∧
    advance (.restoring 12) (.commit (receipts .restored) (single (restore parked))) = standby 12 ∧
    quiet (k := .master) (restore parked) ∧ (target.auditAt 0 (restore parked)).isOk := by
  exact ⟨by decide +kernel,by decide +kernel,
    (return_to_idle parked (by decide +kernel) rfl (by decide +kernel)).2.2⟩

def table : TaskTable rack := ⟨#[("repump",pulse)]⟩
def afterBoot := (runImage bootWords 4 (reset 1)).get (by decide +kernel)
def dirty := {afterBoot with ext := {afterBoot.ext with board := {afterBoot.ext.board with ttl := 1}}}
/-- checkedEntry establishes only the core boundary. The nonempty task
table requires the observed pin state too. -/
theorem observed :
    (coldStart.handoff (receipts .bootExit) (single afterBoot) table).isOk ∧
    (coldStart.checkedEntry (receipts .bootExit) (single dirty)).isOk ∧
    ¬ (coldStart.handoff (receipts .bootExit) (single dirty) table).isOk := by
  decide +kernel

theorem actual :
    ∃ s, coldStart.checkedEntry (receipts .bootExit) (single afterBoot) = .ok s ∧
      Idle (s 0) ∧ ∃ u, runImage image 8 (s 0) = some u ∧ Idle u := by
  have a : (coldStart.checkedEntry (receipts .bootExit) (single afterBoot)).toOption.any
      (fun b => boundaryOk 0 (b 0)) := by decide +kernel
  cases h : coldStart.checkedEntry (receipts .bootExit) (single afterBoot) with
  | error e => rw [h] at a; contradiction
  | ok s =>
    rw [h] at a
    obtain ⟨x,eq,pc,_,_,idle⟩ := reachable (some (s 0)) 0 a
    cases eq
    obtain ⟨u,run,b,_⟩ := task idle pc
    exact ⟨s,rfl,idle,u,run,b⟩

end Tests.Reentry
