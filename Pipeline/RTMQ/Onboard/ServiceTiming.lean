import Conversion.CatSeqToRTMQ.Host.Width
import Pipeline.RTMQ.Onboard.ServicePlacement

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Conversion.CatSeqToRTMQ.Host
open Preparation Straight CoreDefs
variable {s : Schema} {p q : Plan s} {b : Binding s}
variable {words : Array Word} {sym : SymTab} {blocks : Array LinkBlock}
variable {r : Rig} {base j : Nat} {g : FetchGap s} {z : LinkBlock}
variable {u v : Master.State} {m : Word}

variable {c : Syscall.WidthCall r s} {high low : Packet r s}


namespace Invoke

theorem addCycles (a b : Duration) : (a+b).cycles = a.cycles+b.cycles := rfl
theorem subCycles (a b : Duration) : (a-b).cycles = a.cycles-b.cycles := rfl

theorem Located.interior (h : Located p b base j c high low)
    (rise : high.issue = c.risingIssue) (fall : low.issue = c.fallingIssue) :
    ((callInterior high low).delay.eval b).cycles + 1 = (c.width.eval b).cycles := by
  rw [callInterior,FetchGap.delay,Time.eval_sub]
  change (low.start.eval b).cycles - (high.stop.eval b).cycles + 1 = _
  have stop : (high.stop.eval b).cycles = (high.issue.eval b).cycles + 1 := by
    change ((high.issue + Time.fixed ⟨1⟩).eval b).cycles = _
    rw [Time.eval_add,Time.eval_fixed];rfl
  rw [Packet.start_cycle,stop,h.immediate.2,rise,fall]
  simp [Syscall.WidthCall.risingIssue,Syscall.WidthCall.fallingIssue,Syscall.WidthCall.window,
    MasterPulse.window,addCycles,subCycles]
  omega

variable {i : BoardId r} {a : Island r s} {im : Image s} {fab : SyncFabric r}
    {send : List Instr} {barrier calls lib : Array LinkBlock}

private theorem edge {e : Mono.Edit} (small : e.small) {ws : List Instr}
    (placed : ws = [(MasterOp.lower (.ttlWrite e.mask e.value) 19).issue]) :
    Edge e.mask e.value ws := by
  obtain ⟨ne,mask,src,plain⟩ := small
  obtain ⟨x,pos,rhs,issue,mv,sv⟩ := MasterOp.immediate mask src plain
  refine ⟨.xp x pos,rhs,by rw [placed,issue],ne,fun _ => ?_,fun _ => ?_⟩
  · exact congrArg some mv
  · rcases sv with ⟨_,_,rfl,val⟩|⟨_,rfl,val⟩ <;> exact congrArg some val

def observed (c : Syscall.WidthCall r s) (b : Binding s) (u : Master.State) : MasterState :=
  (Call.Pulse.edges c.profile.mask 10 (c.width.eval b).cycles.toNat).foldl
    (Call.Pulse.drive c.profile.mask u.wallClock) u.ext.board

theorem resumed {back} (h : Running u (p.values b) back)
    (ret : Call.Return im.words u v (c.timing b).completion)
    (bd : v.ext.board = observed c b u) (live : Live v.toCoreState (p.values b))
    (cost : 21 ≤ c.profile.overhead) : Running v (p.values b) back := by
  have later : u.wallClock ≤ v.wallClock := by rw [ret.clock];omega
  refine ⟨ret.next.toReady,?_,live,?_,?_⟩
  · change ImageReplay.Earlier v.ext.board.trace v.wallClock
    rw [bd,observed,Call.Pulse.levels,ret.clock]
    simp [ImageReplay.Earlier,Syscall.WidthCall.cost]
    omega
  · have h' := h.saved
    unfold Preparation.Cell at h' ⊢
    rw [ret.frame.values,ret.frame.ready]
    exact ⟨h'.1,Nat.le_trans h'.2 later⟩
  · rw [ret.frame.ready]
    exact Nat.le_trans h.ones later

theorem invoke (ok : layout a i = .ok p)
    {proof : PulsePlacement c high low} (cell : (a.stream i).1.steps[j]? = some (g,.invoke c high low proof))
    (l : Linked fab i p send im barrier calls lib sym)
    (atPc : sym.entryPc[6+p.timers.size+barrier.size+(2*j+1)]? = some u.pc)
    (input : Call.Pulse.Input c.profile.mask u)
    (live : Live u.toCoreState (p.values b)) :
    ∃ v, Call.Return im.words u v (c.timing b).completion ∧
      sym.entryPc[6+p.timers.size+barrier.size+(2*j+1+1)]? = some v.pc ∧
      v.ext.board = observed c b u ∧ Live v.toCoreState (p.values b) ∧
      (c.risingIssue.eval b).cycles = (c.issue.eval b).cycles + 10 ∧
      (c.fallingIssue.eval b).cycles = (c.issue.eval b).cycles + 10 + (c.width.eval b).cycles ∧
      (c.release.eval b).cycles = (c.issue.eval b).cycles + ((c.timing b).rearm c.reentry : Nat) ∧
      21 ≤ c.profile.overhead ∧
      ∃ k, ∃ target : BitVec 20, (c.profile.symbol,c.profile.contractId,k) ∈ p.imports ∧
        sym.entryPc[6+p.timers.size+barrier.size+k]? = some target.toNat ∧
        im.words[u.pc]? = some (encode (.clo ptrAddr target .pause)) := by
  have h := located ok cell b
  obtain ⟨up,down⟩ := Mono.single_pin c.profile
  obtain ⟨k,imported,site,d⟩ := h.mappedCall (edge up proof.rising) (edge down proof.falling) l
  obtain ⟨addr,target,_,_,_,_,word⟩ :=
    linked_call (args := []) (pending := []) l.image atPc (site_iff.mp site)
  obtain ⟨v,n,ret,back,delay,out,cells⟩ := d.roundtrip l.image atPc site input live
  have interior := h.interior proof.rise proof.fall
  have width : (c.width.eval b).cycles.toNat = 1+n := by omega
  have count : (c.timing b).completion = 20+(1+n+(1+pad c)) := by
    simp only [Syscall.WidthCall.cost,pad,Syscall.WidthCall.padding,width,CallABI.entry,CallABI.leave,ptrJumpCycles,ite_true]
    have := h.transfer
    omega
  have rise : (c.risingIssue.eval b).cycles = (c.issue.eval b).cycles + 10 := by
    rw [h.issue,Time.eval_add,Time.eval_fixed];rfl
  refine ⟨v,count.symm ▸ ret,back,by rw [observed,width];exact out,cells,rise,?_,
    c.release_agrees b (by omega),h.transfer,k,addr,imported,target,word⟩
  rw [← rise]
  simp [Syscall.WidthCall.risingIssue,Syscall.WidthCall.fallingIssue,Syscall.WidthCall.window,
    MasterPulse.window,addCycles,subCycles]
  omega


end Invoke
end Pipeline.RTMQ.Onboard
