import Conversion.CatSeqToRTMQ.Observation.Epoch
import Pipeline.RTMQ.Host.Refinement
import Pipeline.RTMQ.Onboard.Timing
import CatSeq.DSL.Builder
import RTMQ.Checker.IslandChecker

namespace Tests.Parametric
open RTMQ.Spec RTMQ.IR RTMQ.Lowering IslandScheduler

private abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
private abbrev widths : ParamDomain := ⟨12,1000000000⟩
private def pulse : RigidIsland rack widths where
  logicalDuration := ⟨1,1⟩
  sites := fun
    | ⟨0,_⟩ => [⟨.fixed 0,0,.peripheral (.ttlWrite 1 1)⟩,⟨⟨1,0⟩,0,.peripheral (.ttlWrite 1 0)⟩]

private def plan := (schedule .loopFixed3Word pulse 0 #[] 0 0).get (by decide +kernel)
private def high := (MasterOp.lower (.ttlWrite 1 1) 19).issue
private def low := (MasterOp.lower (.ttlWrite 1 0) 19).issue
private def body (w : Nat) := [high] ++ timWait (w-1) ++ [low]
private def image (w : Nat) := ((body w ++ [Instr.nop .hold]).map encode).toArray

private theorem layout : plan.segments = [⟨[.linear 0,.words [high],
    .timer ⟨0,1⟩ ⟨1,12⟩ (by decide), .words [low],.linear 0],none⟩] := by rfl'
private theorem lib : plan.library.blocks = #[] := by rfl'
private theorem assemble (a b c d e : Instr) (ok : bodyAllowed [a,b,c,d,e]) :
    (linkProgram #[⟨[a,b,c,d,e],.fallthrough 1⟩,⟨[],.haltHold⟩]).map Prod.snd =
      some (([a,b,c,d,e,Instr.nop .hold].map encode).toArray) := by
  unfold linkProgram
  simp only [linkerEmit,ok]
  rfl'

private theorem linked (j : widths.Index) :
    (linkProgram (plan.blocks j)).map Prod.snd = some (image (widths.param j)) := by
  unfold Scheduled.blocks
  rw [layout,lib]
  have hw : widths.param j = 1*j.val+12 := by
    change 12 + j.val = _
    omega
  rw [hw]
  simp only [Segment.block, List.zipIdx, List.map, Piece.emit, List.flatMap, Scheduling.CycleExpr.eval,Nat.zero_mul,Nat.zero_add]
  apply assemble high (.chi timAddr _) (.clo timAddr _ .next) timerHold low
  change bodyAllowed (body (1*j.val+12))
  unfold body
  change bodyAllowed (timWait (1*j.val+12-1) ++ [low])
  have h : 1*j.val+12-1 ≤ 2^32 := by have : j.val < 1000000001 := j.isLt; omega
  have parts := timParts _ h
  unfold timWait
  rw [timerWords_allowed]
  · decide
  · rw [parts]; change 10 ≤ _; omega

private def entry : NodeState MasterExt := {rsm := 4,ext.board.ttl := 4}
private def raised := (stepInstr entry high).get (by decide +kernel)

private def dropped (s : NodeState MasterExt) :=
  {s with
    chiStaged := none, gloStaged := none,
    csrReady := s.csrReady.set! ttlAddr.toNat (s.wallClock+1+csrGap),
    ext.board.ttl := 4, ext.board.trace := ⟨s.wallClock,ttlAddr,1,4,none⟩ :: s.ext.board.trace}

private theorem falling (s : NodeState MasterExt) (q : Quiet s)
    (board : s.ext.board = raised.ext.board) (late : 0 < s.wallClock) :
    stepInstr s low = some (finish s (dropped s) low false) := by
  rw [step_of_issue q.toIssueReady (u := dropped s) (j := false)]
  · exact settle_idle (finish s (dropped s) low false) q.idle _
  · have distinct : (some 0 != some s.wallClock) = true := by simp [Nat.ne_of_lt late]
    have gpio (c : CoreState) (clock : c.wallClock = s.wallClock) :
        gpioPut c s.ext.board.toGpio ttlAddr 1 4 (-1) 0 =
        some {s.ext.board.toGpio with ttl := 4, trace := ⟨s.wallClock,ttlAddr,1,4,none⟩ :: s.ext.board.trace} := by
      rw [board]
      simp only [gpioPut, recordCommit]
      have ne : ((raised.ext.board.trace.head?.map ObsEvent.cycle) != some c.wallClock) = true := by
        rw [clock]; exact distinct
      rw [ne,clock]
      rfl'
    change CoreDefs.issue s (.amk ttlAddr (.xp 1 0) (.imm 0) .next) = _
    simp +ground [CoreDefs.issue,CoreDefs.writeCsr,csrClass,CoreDefs.commit,Peripherals.put,
      CoreDefs.cohPut, csrValue, Peripherals.get,CoreDefs.cohGet,Peripherals.kind,
      BoardIO.kind,BoardIO.get,BoardIO.put, gpioGet,CoreDefs.xpVal]
    erw [show masked s.ext.board.ttl 1 0 = 4 by rw [board]; rfl', gpio]
    · rfl
    · rfl

private theorem execute (w : Nat) (lo : 12 ≤ w) (hi : w ≤ 1000000012) :
    ∃ u, runImage (image w) 5 entry = some u ∧
      u.wallClock = w+1 ∧ u.pc = 5 ∧ u.holdAt = none ∧ u.resumeMisaligned = false ∧
      u.pendingResume = false ∧ u.rsm = 4 ∧ u.stk = entry.stk ∧ u.ext.board.ttl = 4 ∧
      u.ext.board.trace = [⟨w,ttlAddr,1,4,none⟩,⟨0,ttlAddr,1,5,none⟩] := by
  have ready : Quiet raised := ⟨⟨by rfl',by rfl',by rfl',by decide +kernel⟩,by rfl'⟩
  obtain ⟨_,s,waited,pc,clock,free,fetch,idle,view,aligned,clear,mask,_⟩ :=
    wait_tim_sound raised (w-1) (by omega) (by omega) ready (by decide +kernel) (by rfl')
  have clock' : s.wallClock = w := by change s.wallClock = 1+(w-1) at clock; omega
  have board : s.ext.board = raised.ext.board :=
    congrArg (fun (_,_,_,_,_,_,ext) => ext.board) view
  have stack : s.stk = raised.stk := congrArg (fun x => x.2.2.1) view
  have pc' : s.pc = 4 := pc
  have q : Quiet s := ⟨⟨free,aligned,fetch.symm,by rw [pc']; decide⟩,idle⟩
  let out := finish s (dropped s) low false
  have step : stepInstr s low = some out := falling s q board (by omega)
  have run : runBody entry (body w) = some out := by
    change ((stepInstr entry high).bind fun u => runBody u (timWait (w-1) ++ [low])) = _
    have up : stepInstr entry high = some raised := (Option.some_get _).symm
    rw [up,Option.bind_some]
    unfold runBody at waited ⊢
    rw [List.foldlM_append, waited]
    exact (show (stepInstr s low).bind some = some out by rw [step]; rfl)
  have encoded : EncodedAt (image w) entry.pc (body w) := by
    intro j hj
    rw [show entry.pc = 0 by rfl,Nat.zero_add]
    unfold image
    simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_append_left hj,
      List.getElem?_eq_getElem hj, Option.map_some]
  have independent : ∀ i ∈ body w, i.pcIndependent = true := by
    simp [body, timWait,timerWords]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨out,runBody_fetch _ _ _ _ encoded independent (by change 0+5 ≤ ichCapacity; decide) run,
    ?_,?_,rfl,aligned,?_,mask,stack,rfl,?_⟩
  · change s.wallClock+1 = _; rw [clock']
  · change s.pc+1 = _; rw [pc']
  · simp [out,finish,dropped,clear]
  · change ⟨s.wallClock,ttlAddr,1,4,none⟩ :: s.ext.board.trace = _
    rw [clock',board]; rfl'

/-- One scheduled and linked pulse over a billion widths, observed at the
    island boundary just before its standalone halt. -/
theorem affinePulse (j : widths.Index) :
    ∃ sym im u, schedule .loopFixed3Word pulse 0 #[] 0 0 = some plan ∧
      linkProgram (plan.blocks j) = some (sym,im) ∧ runImage im 5 entry = some u ∧
      u.wallClock = pulse.duration.eval (widths.param j) ∧ u.pc = 5 ∧
      u.holdAt = none ∧ u.resumeMisaligned = false ∧ u.pendingResume = false ∧
      u.rsm = 4 ∧ u.stk = entry.stk ∧ u.ext.board.ttl = 4 ∧
      u.ext.board.trace = [⟨widths.param j,ttlAddr,1,4,none⟩,⟨0,ttlAddr,1,5,none⟩] := by
  have h : j.val < 1000000001 := j.isLt
  obtain ⟨⟨sym,im⟩,link,eq⟩ := Option.map_eq_some_iff.mp (linked j)
  change im = image _ at eq
  subst im
  obtain ⟨u,run,clock,rest⟩ := execute (widths.param j) (by change 12 ≤ 12+j.val; omega)
    (by change 12+j.val ≤ _; omega)
  refine ⟨sym,_,u,(Option.some_get _).symm,link,run,?_,rest⟩
  rw [clock]
  change _ = 1 * widths.param j + 1
  rw [Nat.one_mul]

end Tests.Parametric

namespace Tests.Parametric.Host
open CatSeq CatSeq.Template CatSeq.Source Pipeline.RTMQ.Host
open RTMQ.IR RTMQ.Lowering RTMQ.Spec
private abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
private def fabric : BroadcastPlan rack := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
private def schema := (Schema.create [⟨"width",.duration ⟨12⟩,.duration ⟨1000000012⟩⟩,
  ⟨"delay",.duration ⟨11⟩,.duration ⟨1011⟩⟩]).toOption.get (by decide +kernel)
private def gate : TtlOut rack := .master 0 rfl 0
private abbrev scope : Scope := {schema}

private def width : Time schema := .input ⟨0,by decide +kernel⟩ (by rfl')
private def delay : Time schema := .input ⟨1,by decide +kernel⟩ (by rfl')
private def program : Builder rack scope Unit := do
  Build.add (.wait delay)
  Builder.stamp "rise"
  Build.add (.pulse gate width)
  Builder.stamp "fall"

private def compiled := compileTemplate fabric program schema.lowerBinding
private theorem okGet (z : Except String (Unit × α)) (h : z.toOption.isSome) :
    z = .ok ((), (z.toOption.get h).2) := by
  cases z <;> first | rfl | contradiction

private def shot := (compiled.toOption.get (by decide +kernel)).2

private def ticks (b : Binding schema) (i : Fin 2) : Duration :=
  ⟨b.values[i].scalar⟩

/-- The two independent field lengths have product > 10^12. Both stamps
    are recomputed from the typed inputs, with no source execution per row. -/
theorem binding (b : Binding schema) :
    let next := (shot.bind b).materialize
    let d := ticks b 1
    let e := d + ticks b 0
    next.timing.map Timing.logical = .last (e,[("rise",d),("fall",e)]) ∧
      ∀ i : BoardId rack, shot.boards[i].1.reference b =
        some (shot.boards[i].1.sym, next.boards[i.val].2.data) := by
  have ok : compileTemplate fabric program schema.lowerBinding = .ok ((),shot) :=
    okGet compiled (by decide +kernel)
  obtain ⟨tree,_,built,_,_,_,_,all⟩ := compileTemplate_sound ok
  obtain ⟨_,_,logical,link⟩ := all b
  refine ⟨logical.trans ?_,link⟩
  have eq : program.run = .ok ((), .seq (.wait delay) (.seq (.emit (.stamp "rise"))
      (.seq (.pulse gate width) (.emit (.stamp "fall"))))) := by rfl'
  rw [eq] at built
  cases built
  let rise := (0 : Duration) + delay.eval b
  let fall := rise + width.eval b
  change Epochs.last (fall + (Time.fixed 0).eval b, [("rise",rise), ("fall",fall)]) = _
  have er : rise = ticks b 1 := by
    unfold rise delay
    simp only [Time.eval,Time.input,Affine.eval_input]
    change Duration.mk (0 + _) = _
    rw [Int.zero_add]
    rfl'
  have ew : width.eval b = ticks b 0 := by
    simp only [width,Time.eval,Time.input,Affine.eval_input]
    rfl'
  unfold fall
  rw [er,ew,Time.eval_fixed]
  have zero (t : Duration) : t + 0 = t := by
    change Duration.mk (t.cycles + 0) = _
    rw [Int.add_zero]
  rw [zero]

open RTMQ.Lowering.Master

private def expected (base delay width : Nat) (initial : Word) : View :=
  let rise := base+2+delay
  let high := masked initial 1 1
  let low := masked high 1 0
  ⟨rise+width+1,low,[⟨rise+width,ttlAddr,1,low,none⟩,⟨rise,ttlAddr,1,high,none⟩]⟩

open CatSeq.Observation
private def epoch : UserBlock rack scope :=
  .seq (.wait delay) (.seq (.emit (.stamp "rise"))
    (.seq (.pulse gate width) (.seq (.emit (.stamp "fall")) (.wait (.fixed 0)))))
private def region (d t : Nat) : Region rack :=
  ⟨⟨d+t⟩,[⟨⟨d⟩,gate,true⟩,⟨⟨d+t⟩,gate,false⟩]⟩

private theorem active (b : Binding schema) :
    CatSeq.Observation.execute b {} 0 [] 0 0 epoch =
      some (region (delay.eval b).cycles.toNat (width.eval b).cycles.toNat) := by
  have interval : 11 ≤ (delay.eval b).cycles ∧ (delay.eval b).cycles ≤ 1011 := delay.eval_bounds b
  have wide : 12 ≤ (width.eval b).cycles ∧ (width.eval b).cycles ≤ 1000000012 := width.eval_bounds b
  have pos : 0 < (width.eval b).cycles := by omega
  have nn : 0 ≤ (delay.eval b).cycles := by omega
  have zero (u : Duration) : 0 + u = u ∧ u + 0 = u := by
    change Duration.mk (0 + u.cycles) = u ∧ Duration.mk (u.cycles+0) = u
    rw [Int.zero_add, Int.add_zero]
    exact ⟨rfl,rfl⟩
  simp [show (0 : Duration).cycles = 0 by rfl,fun x => (zero x).1,fun x => (zero x).2,epoch,CatSeq.Observation.execute,Time.eval_fixed,guard,nn,pos,region,Region.append,
    Int.toNat_of_nonneg nn,Int.toNat_of_nonneg (Int.le_of_lt pos)]
  <;> rfl

private def edits (d t : Nat) : List Mono.Edit := [⟨d,1,1⟩,⟨(d:Int)+t,1,0⟩]

private theorem groups (d t : Nat) (ht : 0 < t) :
    Mono.Bursts ((region d t).ordered pinOffset) (edits d t) := by
  have lt : (d:Int) < d+t := by omega
  have ord : (region d t).ordered pinOffset = (region d t).commands := by
    simp +ground [Region.ordered,Region.ordered.insert,region,pinOffset,gate,
      TtlPin.index,BoardDescriptor.issueOffset,BoardDescriptor.issueDelay,Int.le_of_lt lt]
  rw [ord]
  have up : Mono.Burst d 0 [Mono.cmd d 0 true] 1 1 := .first rfl
  have down : Mono.Burst (d+t) 0 [Mono.cmd (d+t) 0 false] 1 0 := .first rfl
  exact .cons up (by unfold withinNibble; decide) (by unfold withinNibble; decide)
    (.cons down (by unfold withinNibble; decide) (by unfold withinNibble; decide) .nil)

theorem execution {old : Shot rack schema} (a b : Binding schema)
    (built : compileTemplate fabric program a = .ok ((),old))
    (s : State) (launch : Launch s) :
    let d := (delay.eval b).cycles.toNat
    let w := (width.eval b).cycles.toNat
    ∃ u, Complete (old.bind b).materialize.boards[0].2.data s u
      (expected s.wallClock d w s.ext.board.ttl) := by
  have interval : 11 ≤ (delay.eval b).cycles ∧ (delay.eval b).cycles ≤ 1011 := delay.eval_bounds b
  have wide : 12 ≤ (width.eval b).cycles ∧ (width.eval b).cycles ≤ 1000000012 := width.eval_bounds b
  let d := (delay.eval b).cycles.toNat
  let w := (width.eval b).cycles.toNat
  have pos : 0 < w := by unfold w; omega
  have lt : (d:Int) < d+w := by omega
  have valid : ((region d w).exit (masterLevels 0 s.ext.board.ttl)).isSome := by
    simp +ground [Region.exit,Region.ordered,Region.ordered.insert,region,gate,guard,
      Int.ne_of_lt lt,Int.le_of_lt lt]
  have eq : program.run = .ok ((), .seq (.wait delay) (.seq (.emit (.stamp "rise"))
      (.seq (.pulse gate width) (.emit (.stamp "fall"))))) := by rfl'
  have split : (Block.epochs (Γ := scope) (r := rack)
      (.seq (.wait delay) (.seq (.emit (.stamp "rise"))
      (.seq (.pulse gate width) (.emit (.stamp "fall")))))) = .last epoch := by rfl'
  have shape : Mono.Straight _ epoch := .seq .wait (.seq .stamp (.seq .pulse (.seq .stamp .wait)))
  have order : Mono.Chronological (edits d w) := by simp [Mono.Chronological,edits,lt]
  obtain ⟨u,y,done,ey,_⟩ := realize eq split shape (active b) valid (groups d w pos) order built launch
  have clk : clock (.shot s.wallClock) (region d w).cursor (Mono.demand (edits d w) 0).reverse =
      ⟨s.wallClock+2,s.wallClock+3+d+w,s.wallClock+3+d+w⟩ := by
    simp [region,Mono.demand,edits,clock,Start.ready]
    <;> omega
  rw [ey,clk] at done
  have rise : ((s.wallClock+2 : Nat) + (d : Int)).toNat = s.wallClock+2+d := by omega
  have fall : ((s.wallClock+2 : Nat) + ((d:Int)+w)).toNat = s.wallClock+2+d+w := by omega
  have finish : s.wallClock+3+d+w = s.wallClock+2+d+w+1 := by omega
  simp only [draw,edits,view,View.delay,View.edit,launch.empty,rise,fall,finish] at done
  exact ⟨u,done⟩

private theorem latches (a b : Nat) (ab : a < b) :
    latchTrace 4 [⟨a,0,true⟩,⟨b,0,false⟩] = some [⟨a,.ttl 5⟩,⟨b,.ttl 4⟩] := by
  let one : Latch := ⟨5,1,[⟨a,.ttl 5⟩]⟩
  have first : Latch.apply {level := 4} ⟨a,0,true⟩ = some one := by rfl'
  have last : one.apply ⟨b,0,false⟩ = some ⟨4,1,⟨b,.ttl 4⟩ :: one.out⟩ := by
    simp +ground [one,Latch.apply,guard,Nat.le_of_lt ab,Nat.ne_of_lt ab]
  simp only [latchTrace,List.foldlM_cons,first,Option.bind_eq_bind,Option.bind_some,last,
    List.foldlM_nil,Option.pure_def]
  rfl

private theorem project (d t base : Nat) (lo : 11 ≤ d) (wide : 12 ≤ t) :
    projectMaster (r := rack) 0 (.shot base) 4 (region d t) =
      some ⟨⟨base+2,base+3+d+t,base+3+d+t⟩,
        [⟨base+2+d,.ttl 5⟩,⟨base+2+d+t,.ttl 4⟩]⟩ := by
  have lt : (d:Int) < d+t := by omega
  have ord : (region d t).ordered pinOffset = (region d t).commands := by
    simp +ground [Region.ordered,Region.ordered.insert,region,pinOffset,gate,
      TtlPin.index,BoardDescriptor.issueOffset,BoardDescriptor.issueDelay,Int.le_of_lt lt]
  unfold projectMaster
  rw [ord]
  simp +ground [MasterScan.add,region,gate,pinOffset,BoardDescriptor.issueOffset,BoardDescriptor.issueDelay,
    TtlPin.index,guard,Int.ne_of_gt lt]

  have clk : clock (.shot base) ⟨(d:Int)+t⟩ [⟨(d:Int)+t,1,(d:Int)+t+1⟩,⟨d,0,(d:Int)+1⟩] =
      ⟨base+2,base+3+d+t,base+3+d+t⟩ := by
    simp [clock,Start.ready]
    <;> omega
  rw [clk]
  simp
  have h : base+2+d < base+2+d+t := by omega
  rw [show ((base : Int)+2+d).toNat = base+2+d by omega,
    show ((base : Int)+2+(d+t : Int)).toNat = base+2+d+t by omega]
  exact congrArg (fun xs => xs.bind (fun ys => some (Exposure.mk ⟨base+2,base+3+d+t,base+3+d+t⟩ ys)))
    (latches _ _ h)

theorem two_refines {old : Shot rack schema} (a b : Binding schema)
    (built : compileTemplate fabric program a = .ok ((),old))
    (s : State) (launch : Launch s) (ttl : s.ext.board.ttl = 4) :
    let d := (delay.eval b).cycles.toNat
    let t := (width.eval b).cycles.toNat
    ∃ u, Complete (old.bind b).materialize.boards[0].2.data s u (expected s.wallClock d t 4) ∧
      masterExposure program b {} 0 (.shot s.wallClock) 4 =
        some ⟨⟨s.wallClock+2,s.wallClock+3+d+t,s.wallClock+3+d+t⟩,
          (view u).trace.reverse.map fun e => ⟨e.cycle,.ttl e.value⟩⟩ := by
  obtain ⟨u,h⟩ := execution a b built s launch
  rw [ttl] at h
  refine ⟨u,h,?_⟩
  have interval : 11 ≤ (delay.eval b).cycles ∧ (delay.eval b).cycles ≤ 1011 := delay.eval_bounds b
  have wide : 12 ≤ (width.eval b).cycles ∧ (width.eval b).cycles ≤ 1000000012 := width.eval_bounds b
  have valid (d t : Nat) (ht : 12 ≤ t) :
      ∃ levels, (region d t).exit (masterLevels 0 4) = some levels := by
    have lt : (d:Int) < d+t := by omega
    simp +ground [Region.exit,Region.ordered,Region.ordered.insert,region,gate,guard,
      Int.ne_of_lt lt,Int.le_of_lt lt]
  have eq : program.run = .ok ((), .seq (.wait delay) (.seq (.emit (.stamp "rise"))
      (.seq (.pulse gate width) (.emit (.stamp "fall"))))) := by rfl'
  have split : (Block.epochs (Γ := scope) (r := rack)
      (.seq (.wait delay) (.seq (.emit (.stamp "rise"))
      (.seq (.pulse gate width) (.emit (.stamp "fall")))))) = .last epoch := by rfl'
  obtain ⟨_,he⟩ := valid (delay.eval b).cycles.toNat (width.eval b).cycles.toNat (by omega)
  unfold masterExposure
  rw [h.visible, observe_run eq,split,history,active]
  simp only [Option.bind_eq_bind,Option.bind_some,he,Option.pure_def,Option.map_some]
  exact project _ _ _ (by omega) (by omega)

end Tests.Parametric.Host

namespace Tests.Parametric.Onboard
open CatSeq CatSeq.Template Pipeline.RTMQ.Onboard
open RTMQ.Spec RTMQ.Lowering

private abbrev s := Schema.ticks 750 1250
private def width : Time s := .input ⟨0,by decide⟩ rfl
private def residual := width - Time.fixed ⟨501⟩
private def gap := (timer residual).toOption.get (by decide +kernel)

/-- The inner pulse falls at 500. At 501 the register timer must cover
    exactly the remaining distance to the variable outer falling edge. -/
theorem outerFall (b : Binding s) :
    let load := calculate b (BitVec.ofInt 32 residual.ticks.bias) (terms residual)
    timMinLoad ≤ load.toNat ∧ 501 + (load.toNat : Int) = b.values[0].scalar := by
  change timMinLoad ≤ (calculate b (BitVec.ofInt 32 gap.delay.ticks.bias) (terms gap.delay)).toNat ∧
    501 + ((calculate b (BitVec.ofInt 32 gap.delay.ticks.bias) (terms gap.delay)).toNat : Int) = _
  rw [gap.arithmetic_agrees]
  obtain ⟨lo,eq⟩ := gap.exact b
  refine ⟨lo,?_⟩
  rw [eq]
  change 501 + ((width - Time.fixed ⟨501⟩).eval b).cycles = _
  rw [Time.eval_sub,Time.eval_fixed]
  have hw : (width.eval b).cycles = b.values[0].scalar := by
    simp only [width,Time.input,Time.eval,Affine.eval_input]
    rfl
  change 501 + ((width.eval b).cycles - 501) = _
  omega

end Tests.Parametric.Onboard
