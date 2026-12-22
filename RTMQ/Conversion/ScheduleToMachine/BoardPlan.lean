import RTMQ.Conversion.ScheduleToMachine.IslandScheduler

namespace RTMQ.Lowering.IslandScheduler
open RTMQ.Spec RTMQ.IR

structure BoardPlan (mode : WaitMode) (m : RigidIsland r d) (i : BoardId r) (stk : Nat)
    (backedgeGap : Option Nat := none) where
  code : Scheduled r.boards[i].kind stk mode d.span
  functions : Array (RTFunc r.boards[i].kind)
  callerWidth : Nat
  generated : schedule mode m i functions stk callerWidth = some code
  backedge : ∀ gap ∈ backedgeGap,
    code.boundary.fitsAfter code.boundary d.span (later (anchor d m.duration) gap)

def diagnose (m : RigidIsland r d) (i : BoardId r) (err : ScheduleError) : String :=
  {err with stageLabel := (m.origin i err.sourceTick).getD err.stageLabel}.render

def checkBackedge (m : RigidIsland r d) (i : BoardId r)
    (code : Scheduled r.boards[i].kind stk mode d.span) (backedgeGap : Option Nat) :
    Except ScheduleError (PLift (∀ gap ∈ backedgeGap,
      code.boundary.fitsAfter code.boundary d.span (later (anchor d m.duration) gap))) := do
  if hb : backedgeGap.all (fun gap =>
      code.boundary.fitsAfter code.boundary d.span (later (anchor d m.duration) gap)) then
    return ⟨by
      intro gap hg
      change backedgeGap = some gap at hg
      simpa [hg] using hb⟩
  else throw ⟨⟨"island",i.val,"board",m.duration,anchor d m.duration⟩,
    "loop boundary port cooldown",0,1,none⟩

def prepareDetailed (mode : WaitMode) (m : RigidIsland r d) (i : BoardId r)
    (fs : Array (RTFunc r.boards[i].kind)) (stk callerF : Nat) (backedgeGap : Option Nat := none) :
    Except ScheduleError (BoardPlan mode m i stk backedgeGap) := do
  match hs : scheduleDetailed mode m i fs stk callerF with
  | .error err => throw err
  | .ok code =>
    let checked ← checkBackedge m i code backedgeGap
    return ⟨code,fs,callerF,by simp [schedule,hs,Except.toOption],checked.down⟩

def prepare (mode : WaitMode) (m : RigidIsland r d) (i : BoardId r)
    (fs : Array (RTFunc r.boards[i].kind)) (stk callerF : Nat) (backedgeGap : Option Nat := none) :=
  (prepareDetailed mode m i fs stk callerF backedgeGap).toOption

theorem BoardPlan.layout {m : RigidIsland r d} (p : BoardPlan .loopFixed3Word m i stk backedgeGap) (x y : d.Index) :
    buildSymTab (p.code.blocks x) = buildSymTab (p.code.blocks y) := by
  exact p.code.symTab x y

end RTMQ.Lowering.IslandScheduler
