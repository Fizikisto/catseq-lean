import Pipeline.RTMQ.Onboard.Master
import Pipeline.RTMQ.Onboard.ServiceTiming
import Conversion.CatSeqToRTMQ.Host.Width

open CatSeq
namespace Pipeline.RTMQ.Onboard.Invoke
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering
open Conversion.CatSeqToRTMQ.Host Preparation Straight CoreDefs
open CatSeq.Source.Mono ImageReplay CommitLog
variable {s : Schema} {p : Plan s} {b : Binding s} {a : Island rack s}
    {c : Syscall.WidthCall rack s} {high low : Packet rack s}
    {im : Image s} {sym : SymTab} {calls lib : Array LinkBlock}
    {u v : Master.State}

structure Single (a : Island rack s) (p : Plan s) (b : Binding s) (c : Syscall.WidthCall rack s) : Prop where
  inputs : p.inputs.size ≤ RTMQ.Controller.Onboard.liveLimit
  width : p.inputs.size+p.timers.size ≤ RTMQ.RegisterWindow.driverWidth
  count : p.blocks.size = 3
  first : ∃ z, p.blocks[0]? = some z ∧ Delay p b (callLead a c) 0 z
  last : ∃ z, p.blocks[2]? = some z ∧ Delay p b (callDrain a c) 2 z

theorem single (ok : layout a 0 = .ok p)
    {proof : PulsePlacement c high low} (res : a.reservations 0 = [.invoke c high low proof]) (b : Binding s) : Single a p b c := by
  unfold layout layoutStreams at ok
  simp only [List.foldl_nil,List.map_nil,List.sum_nil,Nat.add_zero,placeStreams] at ok
  obtain ⟨timers,_,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨⟨inputs,packets⟩,collect,ok⟩ := Block.bind_ok ok
  obtain ⟨_,width,ok⟩ := Block.bind_ok ok
  obtain ⟨mid,placed,done⟩ := Block.bind_ok ok
  rw [pair_streams res,← Array.foldlM_toList] at collect placed
  rw [pair_streams res] at done
  simp [collectRow] at collect
  have hp : packets = #[(callLead a c,Reservation.invoke c high low proof,[])] :=
    congrArg Prod.snd (Except.ok.inj collect).symm
  rw [hp] at placed
  simp only [List.foldlM_cons,List.foldlM_nil,bind_pure] at placed
  change placeRow 4 (emptyPlan inputs timers) (callLead a c,.invoke c high low proof,[]) = .ok mid at placed
  unfold placeRow at placed
  obtain ⟨first,hg,h⟩ := Block.bind_ok placed
  obtain ⟨ex,_⟩ := emitted h b
  obtain ⟨x,t,z,start,early⟩ := allocated_gap (g := callLead a c) hg b
  obtain ⟨y,t',w,endAt,late⟩ := allocated_gap (g := callDrain a c) done b
  have count : mid.blocks.size = 2 := by rw [ex.count,start];rfl
  have args : p.inputs = inputs := y.trans (ex.inputs.trans x)
  have ts : p.timers = timers := t'.trans (ex.timers.trans t)
  unfold RTMQ.Controller.Onboard.checkWidth at width
  split at width <;> try contradiction
  rename_i size
  simp only [Bool.and_eq_true,decide_eq_true_eq] at size
  refine ⟨by rw [args];exact size.1,by rw [args,ts];exact size.2,by simp [endAt,count],
    ⟨z,?_,early.same args ts⟩,⟨w,?_,?_⟩⟩
  · rw [endAt,Array.getElem?_push,ite_eq_right (by omega),ex.client _ (by rw [start];simp),start]
    rfl
  · rw [endAt,← count,Array.getElem?_push_size]
  · rw [count] at late
    exact late.same y t'

open Host.Coherent

def pulsed (board : MasterState) (m : Word) (tick width : Nat) : MasterState :=
  {board with ttl := board.ttl &&& ~~~m, trace :=
    ⟨tick+width,ttlAddr,m,board.ttl &&& ~~~m,none⟩ ::
    ⟨tick,ttlAddr,m,board.ttl ||| m,none⟩ :: board.trace}

theorem finish_gap (c : Syscall.WidthCall rack s) (a : Island rack s) (b : Binding s)
    (pos : 0 < (c.width.eval b).cycles) :
    (c.issue.eval b).cycles + (c.timing b).completion + ((callDrain a c).delay.eval b).cycles =
      (a.finish.eval b).cycles := by
  simp [callDrain,FetchGap.delay,Syscall.WidthCall.cost,Syscall.WidthCall.completion,
    Syscall.WidthCall.issue,Syscall.WidthCall.window,MasterPulse.window,addCycles,subCycles]
  omega

structure Finished (im : Image s) (u v : Master.State) (finish : Int) (y : MasterState) : Prop where
  run : ∃ n, runImage im.words n u = some v
  milestone : ∃ w k, runImage im.words k u = some w ∧ w.pc = im.finish ∧
    (w.wallClock : Int) = finish ∧ Silent im.words w v
  clock : (v.wallClock : Int) = finish + 28
  stop : Stopped v
  parked : v.pc = 2
  bank : bankReady v.toCoreState 0
  ones : v.tcsReady.getD 1 0 ≤ v.wallClock
  board : v.ext.board = y
  sent : v.ext.sent = u.ext.sent
  read : linkReadable v

theorem Single.run {retPc}
    (d : Single a p b c) (ok : layout a 0 = .ok p)
    {proof : PulsePlacement c high low} (res : a.reservations 0 = [.invoke c high low proof])
    (leadTime : (a.origin.eval b).cycles = Mono.lead c b)
    (safe : (c.release.eval b).cycles ≤ (a.finish.eval b).cycles)
    (positive : 0 < (c.width.eval b).cycles)
    (l : Linked (r := Mono.rack) (.single 0) 0 p [] im #[] calls lib sym)
    (target : sym.entryPc[3]? = some retPc) (cap : retPc < ichCapacity)
    (pos : u.pc = im.start)
    (h : Running u (p.values b) (BitVec.ofNat 32 retPc))
    (read : linkReadable u) (out : u.ext.board.dio.getD 0 0 &&& c.profile.mask = 0) :
    let origin := (u.wallClock : Int)+(a.origin.eval b).cycles
    ∃ v, Finished im u v (origin + (a.finish.eval b).cycles)
      (pulsed u.ext.board c.profile.mask (origin+(c.risingIssue.eval b).cycles).toNat
        (c.width.eval b).cycles.toNat) := by
  obtain ⟨z,slot,wait⟩ := d.first
  have site := l.mapped 0 z (by simpa using slot)
  obtain ⟨x,adv,addr,clock⟩ := wait.advance h l.image site (by rw [pos];exact l.start)
  simp [callLead,FetchGap.delay,subCycles] at clock
  have zero : Duration.cycles 0 = 0 := rfl
  have later : u.wallClock ≤ x.wallClock := by unfold Mono.lead at leadTime;omega
  have rd := LinkClock.readable (fun _ => rfl) (LinkClock.run adv.run.run) later read
  have cell : (a.stream 0).1.steps[0]? = some (callLead a c,.invoke c high low proof) := by
    rw [pair_streams res];rfl
  obtain ⟨y,ret,atLow,post,live,rise,_,release,cost,_⟩ :=
    invoke ok cell l addr ⟨⟨adv.next.ready,rd⟩,by rw [adv.board,out],adv.next.fresh⟩
      adv.next.live
  have q := resumed adv.next ret post live cost
  obtain ⟨z',slot',wait'⟩ := d.last
  have site' := l.mapped 2 z' (by simpa using slot')
  obtain ⟨w,tailRun,endPc,fin⟩ := wait'.advance q l.image site' atLow
  have endAt := l.finish
  rw [d.count] at endAt
  have pc := Option.some.inj (endPc.symm.trans endAt)
  obtain ⟨v,park,stop,parked,duration,bd,sent,bank,ones⟩ :=
    l.park target cap pc tailRun.next
  obtain ⟨k,run⟩ := ret.fetched
  obtain ⟨n,last,_⟩ := park.trace
  have body : runImage im.words (x.pc-u.pc+k+(w.pc-y.pc)) u = some w := by
    rw [runImage_add,runImage_add,adv.run.run,Option.bind_some,run];exact tailRun.run.run
  have fetch : runImage im.words (x.pc-u.pc+k+(w.pc-y.pc)+n) u = some v := by
    rw [runImage_add,body];exact last
  refine ⟨v,⟨_,fetch⟩,⟨w,_,body,pc,?_,park⟩,?_,stop,parked,bank,ones,?_,?_,?_⟩
  · have gap := finish_gap c a b positive
    have := ret.clock
    omega
  · have gap := finish_gap c a b positive
    have := ret.clock
    omega
  · rw [bd,tailRun.board,post,observed,Call.Pulse.levels,adv.board]
    rw [show ((u.wallClock : Int)+(a.origin.eval b).cycles+(c.risingIssue.eval b).cycles).toNat =
      x.wallClock+10 by omega]
    rfl
  · rw [sent,tailRun.sent,ret.frame.sent,adv.sent]
  · refine LinkClock.readable (fun _ => rfl) (LinkClock.run fetch) ?_ read
    have gap := finish_gap c a b positive
    have := ret.clock
    unfold Scheduling.CallTiming.rearm at release
    omega

theorem start_time (c : Syscall.WidthCall rack s) (b : Binding s) :
    (c.risingIssue.eval b).cycles = (c.start.eval b).cycles := by
  simp [Syscall.WidthCall.risingIssue,Syscall.WidthCall.window,MasterPulse.window,subCycles]
  exact Int.sub_zero _

variable {installation : Installation rack s} {request : Shot installation}
    {ticket : RTMQ.Controller.Onboard.Ticket} {args}

theorem dispatched (d : Single a p b c) (ok : layout a 0 = .ok p)
    {proof : PulsePlacement c high low} (res : a.reservations 0 = [.invoke c high low proof])
    (leadTime : (a.origin.eval b).cycles = Mono.lead c b)
    (safe : (c.release.eval b).cycles ≤ (a.finish.eval b).cycles)
    (positive : 0 < (c.width.eval b).cycles)
    (l : Linked (r := rack) (.single 0) 0 p [] im #[] calls lib sym)
    (ingress : Ingress sym u (p.payload b)) (out : u.ext.board.dio.getD 0 0 &&& c.profile.mask = 0) :
    ∃ v, Dispatch im u v b ∧
      ∀ t, v.wallClock+holdArmCycles ≤ t →
        let origin := (t : Int)+(a.origin.eval b).cycles
        ∃ w z, resumeAt v t = some w ∧ w.pc = im.start ∧ w.wallClock = t ∧
          Finished im w z (origin + (a.finish.eval b).cycles)
            (pulsed u.ext.board c.profile.mask (origin+(c.start.eval b).cycles).toNat
              (c.width.eval b).cycles.toNat) := by
  obtain ⟨v,stage,retPc,cap⟩ := l.stage ingress d.inputs d.width
  refine ⟨v,stage,?_⟩
  intro t after
  have armed := stage.ready
  rw [l.plan] at armed
  obtain ⟨w,wake,q,addr,bd,time⟩ := armed.wake after
  have loc := addr.trans (stage.pc.trans (Option.some.inj (l.ready.symm.trans l.start)))
  have rd : linkReadable w := by
    have later := stage.clock
    obtain ⟨_,first,_⟩ := stage.prepare.trace
    refine LinkClock.readable (fun _ => rfl) ?_ (by omega) ingress.link
    have clock : LinkClock.deadlines w = LinkClock.deadlines v :=
      post_resume v t 0 (fun x => LinkClock.deadlines x = LinkClock.deadlines v) rfl w wake
    rw [clock,LinkClock.run first]
  obtain ⟨z,done⟩ := d.run ok res leadTime safe positive l retPc cap loc q rd
    (by rw [bd,stage.ext,out])
  rw [time,bd,stage.ext,start_time] at done
  exact ⟨w,z,wake,loc,time,done⟩

/-- The installed image and the bound vector suffice for both edges,
the entire reservation and the return to the supervisor. No sampled
bindings or assumptions about the contents of the service are needed. -/
theorem width_linked {fab : BroadcastPlan rack} {program : Builder rack {schema := s} α}
    {id addr result} {tree block : UserBlock rack {schema := s}}
    {pulse : MasterPulse rack} {domain : Field} {width : Time s} {reentry : Nat}
    {atTime : Duration}
    (run : program.run = .ok (result,tree)) (epoch : tree.epochs = .last block)
    (src : (block.reference request.binding 0 0).events =
      [(.widthCall pulse domain width reentry,atTime)])
    (compiled : compileTemplate id fab addr program = .ok (result,installation))
    (bind : installation.bind ticket args = .ok request) :
    let b := request.binding
    ∃ im sym c, installation.image 0 = .ok im ∧
      request.vectors = [(0,im.plan.payload b,im.plan.values b)] ∧
      sym.entryPc[2]? = some 3 ∧ im.words[2]? = some (encode (.nop .hold)) ∧
      im.plan.inputs.size ≤ RTMQ.Controller.Onboard.liveLimit ∧
      Syscall.WidthCall.ofTime pulse domain width c.start reentry = .ok c ∧
      c.start.eval b = atTime ∧ 0 < (width.eval b).cycles ∧
      request.cursor = (block.reference b 0 0).cursor ∧
      request.origin.cycles = Mono.lead c b ∧
      request.duration.cycles = request.origin.cycles + drainAt c b request.cursor.cycles ∧
      request.origin.cycles + (c.release.eval b).cycles ≤ request.duration.cycles ∧
      ∀ u : Master.State, u.ext.board.dio.getD 0 0 &&& pulse.mask = 0 →
      Ingress sym u (im.plan.payload b) →
      ∃ v, Dispatch im u v b ∧
        ∀ t, v.wallClock+holdArmCycles ≤ t →
        ∃ w z, resumeAt v t = some w ∧ w.pc = im.start ∧ w.wallClock = t ∧
          Finished im w z ((t : Int)+request.duration.cycles)
            (pulsed u.ext.board pulse.mask ((t : Int)+request.origin.cycles+atTime.cycles).toNat
              (width.eval b).cycles.toNat) := by
  obtain ⟨_,_,solo,tree',q,built,planned,_,d⟩ := installed_template compiled
  unfold domainOf at solo
  split at solo <;> try contradiction
  rw [Host.solo,Host.only_board fab.master] at solo
  have eq : installation.fabric = .single 0 := (Except.ok.inj solo).symm
  rw [eq] at d
  rw [run] at built
  cases built
  rw [epoch] at planned
  obtain ⟨a,one,ok⟩ := Program.last_compiled planned
  rw [one] at d
  obtain ⟨stamp,events,start,cursor⟩ := reference_call request.binding ok src
  have place := (Block.compile_placed ok 0 request.binding).2.1
  obtain ⟨up,down⟩ := single_pin pulse
  obtain ⟨c,high,low,proof,h,_,res,_,_,safe,_,_,_,_,leadTime,endTime⟩ :=
    pair_delivery request.binding place events up down
  obtain ⟨profile,wide,_,atStart,pos,_⟩ := bound_width h request.binding
  obtain ⟨im,sym,calls,lib,img,vs,plan,link⟩ := Installed.linkedPlan d bind
  have desc := single plan res request.binding
  have one : (assembled im.plan [] calls #[] lib)[0]? =
      some ⟨[.clo rsmAddr 0 .next],.barrierHold 1⟩ := prologue_at (by decide)
  have two : (assembled im.plan [] calls #[] lib)[1]? =
      some ⟨[],.barrierHold 2⟩ := prologue_at (by decide)
  have mid := (placed_hold link.image one (entry_zero link.image one)).2.1
  have hold := placed_hold link.image two mid
  obtain ⟨_,_,_,_,o,cur,len⟩ := bound bind
  rw [d.island] at o cur len
  have drain : (c.release.eval request.binding).cycles ≤ (a.finish.eval request.binding).cycles :=
    safe request.binding
  refine ⟨im,sym,c,img,vs,hold.2.1,hold.1 0 (by decide),desc.inputs,by rw [atStart];exact h,
    by rw [atStart,start],pos,cur.trans cursor,by rw [o,leadTime],?_,?_,?_⟩
  · rw [len,addCycles,endTime,cur]
  · rw [len,addCycles];omega
  intro u out ingress
  obtain ⟨v,prep,wake⟩ := dispatched desc plan res leadTime drain
    (by rw [wide];exact pos) link ingress (by rw [profile];exact out)
  refine ⟨v,prep,?_⟩
  intro t after
  obtain ⟨w,z,go,pc,clock,done⟩ := wake t after
  refine ⟨w,z,go,pc,clock,?_⟩
  rw [profile,wide,atStart,start] at done
  rw [len,addCycles,o,← Int.add_assoc]
  exact done

end Pipeline.RTMQ.Onboard.Invoke
