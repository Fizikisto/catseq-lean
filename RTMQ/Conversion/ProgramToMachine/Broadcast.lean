import RTMQ.Conversion.ProgramToMachine.BarrierExecution
namespace RTMQ.Lowering.Barrier
open RTMQ.Spec RTMQ.IR
variable {B : Type} [BoardIO B] {route : BarrierRoute} {phase : BarrierPhase}

/-- A locally admitted RTLink wake. The arrival precedes the resumed
board's first issue by the route release time. The following RSM word
takes one further tick. Neither input is an observed successful run. -/
theorem Admission.fetched (a : Admission route phase .wake) (link : route.link = .rtlink)
    (tag : Fin 8192) (dest : Word) (small : dest.toNat < 65536)
    (base : Nat) (m : NodeState MasterExt) (s : Straight.State B)
    (early : s.wallClock ≤ base + route.receiverLag)
    (late : base + route.senderLead ≤ m.wallClock)
    (launch : Straight.Ready m) (q : Straight.Ready s)
    (space : m.pc+11 < ichCapacity) (room : s.pc+6 < ichCapacity)
    (sel : BoardIO.selector s.ext.board scpAddr = scpAddr)
    (tx rx : Array Word)
    (send : EncodedAt tx m.pc (sendRt dest tag .wake))
    (receive : EncodedAt rx s.pc (park tag))
    (post : EncodedAt rx (s.pc+5) (postWake tag.val .wake)) :
    ∃ y p v u, runImage tx 11 m = some y ∧ Straight.Ready y ∧
      y.pc = m.pc+11 ∧ y.wallClock = m.wallClock+11 ∧ y.ext.board = m.ext.board ∧ Straight.Frame m y ∧
      y.ext.sent = (m.wallClock+10,message dest tag)::m.ext.sent ∧
      runImage rx 5 s = some p ∧ Armed p tag ∧ p.holdAt = some (s.wallClock+6) ∧
      s.wallClock+6 ≤ m.wallClock+10+route.transit ∧
      ProgramCFG.deliverFrame tag dest route (m.wallClock+10,message dest tag) p = some v ∧
      runImage rx 1 v = some u ∧ Straight.Ready u ∧ u.pc = s.pc+6 ∧
      u.wallClock = wakeTime route (m.wallClock+10)+1 ∧ u.ext.board = s.ext.board ∧
      Straight.Frame s u ∧ u.ext.sent = s.ext.sent := by
  obtain ⟨y,r,ready,pc,t,b,f,out,_⟩ := send_run m tag dest small launch space
  obtain ⟨p,v,u,pre,delivery,resume,ok,pp,vp,up,ut,ub,frame,_,_,_,_,_,_,sent⟩ :=
    receive_run s tag dest route link a.valid base m.wallClock early late q room sel
  obtain ⟨z,go,armed,_,atTime,_⟩ := park_run s tag q (by omega) sel
  rw [pre] at go
  cases go
  refine ⟨y,p,v,u,runBody_fetch _ _ _ _ send ?_ ?_ r,ready,pc,t,b,f,out,
    runBody_fetch _ _ _ _ receive ?_ ?_ pre,armed,by rw [armed.held,atTime],
    a.armed early late,delivery,runBody_fetch (postWake tag.val .wake) rx v u
      (by rw [vp,pp];exact post) ?_ ?_ resume,ok,up,ut,ub,frame,sent⟩
  · change ∀ i ∈ ([.sfs frmAddr (.direct 3)] ++ writeWord frmAddr dest ++
      [.sfs frmAddr (.direct 2)] ++ writeWord frmAddr (0x100000 + BitVec.ofNat 32 tag.val) ++
      [.sfs frmAddr (.direct 1)] ++ writeWord frmAddr 0 ++
      [.sfs frmAddr (.direct 0),.amk frmAddr (.reg 1) (.imm 0) .next] : List Instr), i.pcIndependent = true
    simp +ground [writeWord,Instr.pcIndependent]
  · exact Nat.le_of_lt space
  · simp +ground [park,arm,monitorWords,tagMonitorWords,Instr.pcIndependent,Instr.nop]
  · change s.pc+5 ≤ _;omega
  · simp +ground [postWake,runningRsm,Instr.pcIndependent]
  · change v.pc+1 ≤ _;omega
