import Pipeline.RTMQ.Host.Refinement
import Conversion.CatSeqToRTMQ.Host.Width

namespace Pipeline.RTMQ.Host
open CatSeq CatSeq.Template CatSeq.Source CatSeq.Source.Mono
open RTMQ.IR RTMQ.Spec RTMQ.Lowering RTMQ.Lowering.Master
variable {s : Schema}

/-- An explicit width service is materialized inline on Host. The
reference supplies both edges, the placement envelope supplies the
reservation, and the linked stream proof discharges execution. -/
theorem width_inline {fab : BroadcastPlan rack} {program : Builder rack {schema := s} α}
    {a : Binding s} {result : α} {old : Shot rack s} {entry : State}
    {tree block : UserBlock rack {schema := s}} {p : MasterPulse rack} {domain : Field}
    {width : Time s} {reentry : Nat} {atTime : Duration}
    (b : Binding s) (run : program.run = .ok (result,tree)) (epoch : tree.epochs = .last block)
    (src : (block.reference b 0 0).events = [(.widthCall p domain width reentry,atTime)])
    (compiled : compileTemplate fab program a = .ok (result,old)) (launch : Launch entry) :
    let x := (view entry).delay 2
    ∃ c : Syscall.WidthCall rack s,
      Syscall.WidthCall.ofTime p domain width c.start reentry = .ok c ∧
      c.profile = p ∧ c.width = width ∧ c.reentry = reentry ∧
      c.start.eval b = atTime ∧ 0 < (width.eval b).cycles ∧
      let origin := ((x.clock : Int) + Mono.lead c b).toNat
      let finish := drainAt c b (block.reference b 0 0).cursor.cycles
      (c.release.eval b).cycles ≤ finish ∧
      ∃ u, Complete (old.bind b).materialize.boards[0].2.data entry u
        (draw origin finish x [rise c b,fall c b]) := by
  obtain ⟨tree',plan,run',placed,code,_⟩ := compileTemplate_sound compiled
  rw [run] at run'
  cases run'
  rw [epoch] at placed
  obtain ⟨island,one,ok⟩ := Program.last_compiled placed
  obtain ⟨stamp,events,start,cursor⟩ := reference_call b ok src
  have place := (Block.compile_placed ok 0 b).2.1
  obtain ⟨up,down⟩ := single_pin p
  obtain ⟨c,high,low,proof,h,pair,res,_,_,safe,hi,lo,_,_,leadTime,endTime⟩ :=
    pair_delivery b place events up down
  obtain ⟨profile,wide,arm,atStart,pos,_⟩ := bound_width h b
  refine ⟨c,by rw [atStart];exact h,profile,wide,arm,by rw [atStart,start],pos,?_,?_⟩
  · rw [← cursor,← endTime];exact safe b
  have flow := (pair_inline pair res hi lo).1
  let x := (view entry).delay 2
  let o := ((x.clock : Int) + Mono.lead c b).toNat
  have startAt : (x.clock : Int) = o + (-(island.origin.eval b).cycles) := by
    rw [leadTime]
    unfold o Mono.lead
    omega
  have comm : IslandCommits island fab.master b x
      (draw o (island.finish.eval b).cycles x [rise c b,fall c b]) := by
    rw [show fab.master = 0 from only_board _]
    exact inline_commits flow o x startAt
  obtain ⟨u,done⟩ := compiled_stream (solo fab) one code launch comm
  rw [endTime,cursor] at done
  have image (i : BoardId rack) :
      (old.bind b).materialize.boards[i.val].2.data = (old.bind b).materialize.boards[0].2.data := by
    obtain rfl := only_board i
    rfl
  rw [image fab.master] at done
  exact ⟨u,done⟩

end Pipeline.RTMQ.Host
