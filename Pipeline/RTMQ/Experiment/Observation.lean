import Pipeline.RTMQ.Experiment
import Pipeline.RTMQ.Host.Refinement

namespace CatSeq.Experiment
open Source Observation RTMQ.Spec RTMQ.IR RTMQ.Lowering
open Pipeline.RTMQ.Host (observed raw)
variable {r : Rig} {o : Object r} {im : Array Word} {bindings : List (Binding r)}
  {base width j epoch wall finish : Nat}

/-- One live entry. Later calls obtain these premises from actual returns. -/
structure Live (s : Master.State) (base : Nat) : Prop where
  ready : Call.Ready s
  low : s.gloStaged = none
  stack : s.stk.toNat = base
  outputs : s.ext.board.dio.getD 0 0 = 0
  past : ∀ e ∈ s.ext.board.trace.head?, e.cycle < s.wallClock

variable {s u v : Master.State}

private theorem Live.accept (live : Live s base) (p : MasterPulse r)
    (room : s.pc+1 < ichCapacity) (space : base+32+width ≤ tcsCapacity) :
    p.acceptsEntry s width := by
  have q := live.ready
  simp only [MasterPulse.acceptsEntry,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true',
    beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨q.free,q.aligned⟩,q.clock.symm⟩,q.idle⟩,room⟩,
    by rw [live.stack];exact space⟩,q.enabled⟩,q.clear⟩,q.clean⟩,live.low⟩,
    by rw [live.outputs];simp⟩,?_⟩,q.link⟩
  have h := live.past
  cases g : s.ext.board.trace.head? <;> simp [g] at h ⊢
  exact h

private theorem Live.delay (live : Live s base) (n : Nat) (fit : n ≤ 2^32)
    (room : s.pc+(Gap.emit .fixed n).length < ichCapacity) :
    ∃ u, Call.Delay s u (Gap.emit .fixed n) n ∧ Live u base := by
  obtain ⟨u,d⟩ := live.ready.fixed n fit room
  refine ⟨u,d,d.next,fixed_low live.ready.toQuiet live.low room d.run,
    by rw [d.held.stack,live.stack],by rw [d.board,live.outputs],?_⟩
  rw [d.board,d.time]
  exact fun e he => Nat.lt_of_lt_of_le (live.past e he) (Nat.le_add_right ..)

private theorem pulse_latch (p : MasterPulse r) (valid : p.calibrated)
    (live : Live s base) (seen : Word)
    (fresh : s.ext.board.trace = [] → seen = 0)
    (out : v.ext.board = p.resultBoard s) :
    let t := s.wallClock + p.first
    let edits : List PinWrite := [⟨t,p.pin,true⟩,⟨t+p.width,p.pin,false⟩]
    edits.foldlM Latch.apply ⟨s.ext.board.ttl,seen,raw (Master.view s)⟩ =
      some ⟨v.ext.board.ttl,p.mask,raw (Master.view v)⟩ := by
  have pos : 0 < p.width := by
    simp only [MasterPulse.calibrated,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact valid.1.1
  have lt : s.wallClock + p.first < s.wallClock + p.first + p.width := by omega
  have duration : p.timing.duration = p.width := rfl
  have past := live.past
  have clear (x m : Word) : (x ||| m) &&& ~~~m = x &&& ~~~m := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases h : m[i] <;> simp [hi,h]
  cases h : s.ext.board.trace with
  | nil =>
    simp [List.foldlM_cons,Latch.apply,raw,Master.view,out,MasterPulse.resultBoard,
      MasterPulse.expected,MasterPulse.mask,duration,h,clear,fresh h,guard,Nat.le_of_lt lt,Nat.ne_of_gt pos]
  | cons e es =>
    have before : e.cycle < s.wallClock+p.first :=
      Nat.lt_of_lt_of_le (past e (by simp [h])) (Nat.le_add_right ..)
    simp [List.foldlM_cons,Latch.apply,raw,Master.view,out,MasterPulse.resultBoard,
      MasterPulse.expected,MasterPulse.mask,duration,h,clear,guard,Nat.le_of_lt lt,Nat.ne_of_gt pos,Nat.le_of_lt before,Nat.ne_of_lt before]

private theorem hold (live : Live s base) (word : im[s.pc]? = some (encode (.nop .hold))) :
    ∃ v, runImage im 1 s = some v ∧ Straight.Suspended v 4 ∧
      v.wallClock = s.wallClock+1 ∧ v.ext.board = s.ext.board := by
  let v := finish s {s with gloStaged := none,chiStaged := none} (.nop .hold) false
  have q := live.ready
  have step : stepInstr s (.nop .hold) = some v :=
    (step_of_issue q.toIssueReady (u := {s with gloStaged := none,chiStaged := none})
      (j := false) rfl (by simp [q.clear])).trans (settle_idle v q.idle _)
  refine ⟨v,?_,⟨q.enabled,q.clear,q.aligned,q.idle,?_,rfl,rfl,rfl⟩,rfl,rfl⟩
  · apply runBody_fetch [.nop .hold] _ _ _ _ (by simp [Instr.pcIndependent,Instr.nop])
      (by exact q.bound)
    · change (stepInstr _ _).bind some = _
      rw [step]; rfl
    · intro i hi
      have eq : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst i
      exact word
  · simp [v,RTMQ.Lowering.finish,Instr.flow,q.clear,holdArmCycles]

private theorem Placed.fetch {rows edits}
    (plan : Placed o epoch finish j wall rows edits)
    (link : o.link bindings base width = .ok im)
    (space : base+32+width ≤ tcsCapacity) (live : Live s base)
    (start : (buildSymTab o.client).entryPc[j]? = some s.pc)
    (clock : s.wallClock = wall) (seen : Word) (fresh : s.ext.board.trace = [] → seen = 0) :
    ∃ n v mask, runImage im n s = some v ∧ Straight.Suspended v 4 ∧ v.wallClock = finish+1 ∧
      edits.foldlM Latch.apply ⟨s.ext.board.ttl,seen,raw (Master.view s)⟩ =
        some ⟨v.ext.board.ttl,mask,raw (Master.view v)⟩ := by
  induction plan generalizing s seen with
  | done gap fit block last _ time =>
    obtain ⟨room,word⟩ := Object.boundHalt link block last start
    obtain ⟨u,d,q⟩ := live.delay gap fit room
    have fetch := Object.fetchBlock link block start (Nat.le_of_lt room) d.run
    rw [← d.pc] at word
    obtain ⟨v,h,stop,exit,out⟩ := hold q word
    refine ⟨(Gap.emit .fixed gap).length+1,v,seen,?_,stop,?_,?_⟩
    · rw [runImage_add,fetch];exact h
    · rw [exit,d.time,clock,time]
    · simp [raw,Master.view,out,d.board]
  | @call j wall e t rest edits p k gap ref slot fit block back issue _ ih =>
    obtain ⟨pc,_,addr,cont,bound,word,provider⟩ := Object.boundCall link block back slot
    simp only [Object.site,start,Option.map_some,Option.some.injEq] at addr
    subst pc
    have room := Nat.lt_of_succ_lt bound
    obtain ⟨u,d,q⟩ := live.delay gap fit room
    have fetch := Object.fetchBlock link block start (Nat.le_of_lt room) d.run
    rw [← d.pc] at word bound cont
    have site : (u.wallClock : Int) = (p.window id (epoch+t.cycles) p.width 0).issue := by
      simp only [MasterPulse.window,id_eq,d.time,clock]
      omega
    obtain ⟨v,ret,out,hi,_,_,past⟩ :=
      provider.window p (q.accept p bound space) word _ 0 site
    have tick : (issueTick epoch t 0 (r.boards[p.board].issueDelay p.pin.val)).toNat =
        u.wallClock + p.first := by
      change (↑epoch+t.cycles-0-↑_ : Int).toNat = _
      rw [Int.sub_zero]
      simp only [MasterPulse.window,id_eq] at hi
      rw [hi];omega
    have next : Live v base :=
      ⟨ret.next,ret.cleanLow,by rw [ret.frame.stack,q.stack],
        by rw [out];exact q.outputs,past⟩
    obtain ⟨n,body⟩ := ret.fetched
    obtain ⟨m,z,mask,run,stop,exit,trace⟩ := ih next (by rw [ret.resume];exact cont)
      (by rw [ret.clock,d.time,clock];rfl) p.mask (by simp [out,MasterPulse.resultBoard,MasterPulse.expected])
    refine ⟨(Gap.emit .fixed gap).length+(n+m),z,mask,?_,stop,exit,?_⟩
    · rw [runImage_add,fetch,Option.bind_some,runImage_add,body];exact run
    · have step := pulse_latch p provider.calibrated q seen (by rw [d.board];exact fresh) out
      dsimp only at step ⊢
      rw [tick]
      rw [← d.board,show raw (Master.view s) = raw (Master.view u) by simp [raw,Master.view,d.board]]
      change ([_ , _] ++ edits).foldlM Latch.apply ⟨u.ext.board.ttl,seen,raw (Master.view u)⟩ = _
      rw [List.foldlM_append,step]
      exact trace

/-- The specification only sees original calls and board calibration. -/
inductive PulseTrace (r : Rig) (epoch : Nat) :
    List (ProgramM.PointEvent r × Duration) → List PinWrite → Prop where
  | nil : PulseTrace r epoch [] []
  | cons {t : Duration} {rest edits : List _} {dt use}
      (p : MasterPulse r) (site : (Invocation.imported (Γ := arguments []) p).Checked)
      (tail : PulseTrace r epoch rest edits) :
      PulseTrace r epoch ((.external (.invoke (.imported p) site) dt use,t)::rest)
        (let tick := (issueTick epoch t 0 (r.boards[p.board].issueDelay p.pin.val)).toNat
         ⟨tick,p.pin,true⟩ :: ⟨tick+p.width,p.pin,false⟩ :: edits)

theorem Placed.source {rows edits} (plan : Placed o epoch finish j wall rows edits) :
    PulseTrace r epoch rows edits := by
  induction plan with
  | done => exact .nil
  | @call j wall e t rest edits p k gap ref slot fit block back issue _ ih =>
    cases e <;> try contradiction
    case device => simp [publicCall] at ref
    case stamp => simp [publicCall] at ref
    case external effect dt use =>
      cases effect with
      | word => contradiction
      | compound => contradiction
      | invoke q site =>
        rw [publicCall] at ref
        obtain ⟨arg,selected,eq⟩ := Block.bind_ok ref
        cases arg with | external a =>
          have same : a = p := Option.some.inj (Except.ok.inj eq)
          subst a
          have h := (Transport.detached_exact q site p).mp selected
          subst q
          exact .cons _ site ih

/-- Static scheduling premises are permutations of actual source rows and
facts about relocatable blocks. No assumption on an emitted word, CALL
entry, return, replay trace or provider implementation is needed. -/
theorem detached {program : ProgramM r Unit} {board : BoardId r}
    {region : UserBlock r (arguments [])} {rows edits}
    (ok : compile program board = .ok o) (src : program.run = .ok ((),region))
    (free : region.LoopFree)
    (order : (region.reference Template.Schema.empty.lowerBinding 0 0).events.Perm rows)
    (plan : Placed o s.wallClock finish 0 s.wallClock rows edits)
    (link : o.link bindings base width = .ok im)
    (live : Live s base) (start : (buildSymTab o.client).entryPc[0]? = some s.pc)
    (clean : s.ext.board.trace = []) :
    o.board = board ∧ Catalog board o.imports ∧ References rows o.imports ∧
      PulseTrace r s.wallClock rows edits ∧
      ∃ n v, runImage im n s = some v ∧ Straight.Suspended v 4 ∧ v.wallClock = finish+1 ∧
        latchTrace s.ext.board.ttl edits = some (observed (Master.view v)) := by
  obtain ⟨boardEq,catalog,x,planned,refs,_⟩ := compiled ok
  cases Build.planned_stable planned src free
  have space : base+32+width ≤ tcsCapacity := by
    by_cases h : base+32+width ≤ tcsCapacity
    · exact h
    simp [Object.link,h,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at link
  obtain ⟨n,v,mask,run,stop,time,trace⟩ := plan.fetch link space live start rfl 0 (by simp)
  have legal := refs Template.Schema.empty.lowerBinding
  have admitted : References rows o.imports := by
    unfold References at *
    simpa only [order.mem_iff] using legal
  refine ⟨boardEq,catalog,admitted,plan.source,n,v,run,stop,time,?_⟩
  rw [show raw (Master.view s) = [] by simp [raw,Master.view,clean]] at trace
  unfold latchTrace
  rw [trace]
  rfl

end CatSeq.Experiment
