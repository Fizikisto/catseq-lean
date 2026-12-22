import RTMQ.Replay.ImageReplay
import Tests.Entry.Fixture
import CatSeq.DSL.Buffer
import CatSeq.DSL.RTDef
import Tests.Flex

namespace Tests.FlexCall
open RTMQ RTMQ.Spec RTMQ.IR CatSeq

private abbrev rack : Rig := ⟨#[⟨.flex Spec.Flex.installed,0,fun _ => 0⟩,⟨.master,0,fun _ => 0⟩]⟩

private def channel (n : Fin 16) : DA8Out rack := ⟨0,n,rfl⟩

rtdef load (ch : DA8Out r) := fun (x : .index) => do
  ch.load (.encode .dacLow x)
  return x

rtdef pair (a b : DA8Out r) := fun (x : .index, y : .index) => do
  a.load (.encode .dacLow x)
  b.load (.encode .dacLow y)
  return (y,x)

private def program (dt : Duration) : ProgramM rack Unit := do
  let x ← wordVar 0 "x" 0xfed12345
  let y ← wordVar 0 "y" 0xabcde
  let z ← wordVar 0 "z"
  callInto (load (channel 0)) x z
  callInto (load (channel 1)) y z
  callInto (load (channel 0)) y z
  callInto (pair (channel 2) (channel 3)) (x,y) (x,y)
  wait dt

private def direct : Except String (Array Spec.Flex.Code) := do
  let (_,d) ← (do
    for (i,x) in [(0,0x12345),(1,0xabcde),(0,0xabcde),(2,0x12345),(3,0xabcde)] do
      RTMQ.Flex.emit Spec.Flex.installed (.control i.val DA8.spiControl)
      DA8.load i (.literal (AD5791.dataFrame x))
      Assembly.emit (Lowering.linearWait 240) : Assembly.Code Unit).run {}
  let final ← Tests.Flex.replay Tests.Flex.entry (d.pending.map encode)
  return final.ext.node.board.spi.map (·.input)

private def replay : Except String Unit := do
  let c ← Tests.installed (program 20·us) 0
  let im := c.image
  unless im.symbols.length == 3 && im.peak > RegisterWindow.taskFloor do throw "lost CALL specialization"
  let mut s := Tests.Flex.entry
  let mut calls := 0
  let mut launches := #[]
  for _ in [:6000] do
    if s.holdAt.isSome then break
    let some u := Spec.Flex.fetch im.words s | throw s!"Flex CALL failed at {s.pc}/{s.wallClock}"
    if s.stk == 0 && u.stk != 0 then calls := calls + 1
    if u.ext.node.board.trace.size > s.ext.node.board.trace.size then
      if let some (t,.launch lane frame bits) := u.ext.node.board.trace.back? then
        unless s.stk != 0 && bits == 24 do throw "launch outside callee window"
        launches := launches.push (t,lane,frame)
    s := u
  unless s.holdAt.isSome && s.stk == 0 && calls == 4 && s.wallClock == 5002 do
    throw s!"wrong return or deadline {s.pc}/{s.wallClock}/{calls}"
  let board := s.ext.node.board
  let done := board.trace.filterMap fun (t,e) => match e with
    | .complete i w => some (t,i,w)
    | _ => none
  unless launches.map (fun (_,i,w) => (i,w)) ==
      #[(0,0x11234500),(1,0x1abcde00),(0,0x1abcde00),(2,0x11234500),(3,0x1abcde00)] &&
      done == launches.map (fun (t,i,w) => (t+240,i,w)) && board.spi.all (·.active.isNone) &&
      board.spi.map (·.input) == (← direct) do throw "DA8 transfer, release or reference mismatch"
  for (name,w) in [("x",0xabcde),("y",0xfed12345),("z",0xabcde)] do
    let some v := c.locals.lookup ⟨0,name⟩ | throw "missing local"
    unless s.tcsMem[v.toNat]! == w do throw "corrupt result or frame"
  let repeated : ProgramM rack Unit := do
    let x ← wordVar 0 "x" 15
    forRT 3 (callInto (load (channel 4)) x x) (some 5·us)
  let periodic ← Tests.installed repeated 0
  let mut p := Tests.Flex.entry
  for _ in [:2000] do
    if p.holdAt.isSome then break
    let some u := Spec.Flex.fetch periodic.image.words p | throw "periodic Flex fetch"
    p := u
  let starts := p.ext.node.board.trace.filterMap fun (t,e) =>
    if e matches .launch .. then some t else none
  let #[a,b,c] := starts | throw "wrong repetition count"
  unless b - a == 1250 && c - b == 1250 && p.holdAt.isSome do throw "launch drift"
  let bad (alias : Bool) : ProgramM rack Unit := do
    let x ← wordVar 0 "x"
    let y ← wordVar 0 "y"
    callInto (pair (channel 1) (channel (if alias then 1 else 2))) (x,y) (x,if alias then y else x)
  for candidate in [program 1·us,bad true,bad false] do
    if (Tests.installed candidate 0).isOk then throw "accepted lane, result or budget conflict"
  let wrong : ProgramM rack Unit := do
    let x ← wordVar 1 "x"
    callInto (load (channel 1)) x x
  if (Tests.installed wrong 1).isOk then throw "Flex load on Master"

private def untilHold (words : Array Word) (s : NodeState Spec.Flex.Ext) (fuel := words.size) :
    Except String (NodeState Spec.Flex.Ext) := do
  let mut u := s
  for _ in [:fuel] do
    if u.holdAt.isSome then return u
    let some v := Spec.Flex.fetch words u | throw s!"edge fetch at {u.pc}/{u.wallClock}"
    u := v
  unless u.holdAt.isSome do throw "entry did not reach hold"
  return u

private def codes : Source.Buffer rack .mutable 1 .dac := ⟨0,41⟩
private def offsets : Source.Buffer rack .input 1 .index := ⟨0,42⟩

rtdef mixed (a b : DA8Out rack) := fun (delta : .index) => do
  let old ← codes.load 0
  a.load old
  let index ← offsets.load 0
  let sum := Source.Expr.binary .addIndex index delta
  codes.store 0 (.encode .dacLow sum)
  b.load (← codes.load 0)
  return (old,sum)

rtdef directLoad (a : DA8Out rack) := do
  a.load (← codes.load 0)

rtdef unsupported (a : DA8Out rack) := do
  let x ← offsets.load 0
  a.load (.encode .dacLow (.select x x (.lit 0)))

private def mixedReplay : Except String Unit := do
  let ps : List (Source.Memory.Placement rack) := [⟨codes.object,.dch 0⟩,⟨offsets.object,.scp 12⟩]
  let program (dt : Duration) : ProgramM rack Unit := do
    let x ← wordVar 0 "x" 7
    let y ← wordVar 0 "y"
    callInto (directLoad (channel 4)) () ()
    callInto (mixed (channel 5) (channel 6)) x (x,y)
    wait dt
  let c ← Tests.installed (program 10·us) 0 [] ps
  let initial := {Tests.Flex.entry with
    ext.node.cache.words := ({} : Std.TreeMap Nat Word).insert 0 0xabcde
    ext.node.scratch := Tests.Flex.entry.ext.node.scratch.set! 24 0xaffffffe}
  let u ← untilHold c.image.words initial
  let frames := u.ext.node.board.trace.filterMap fun (_,e) => match e with
    | .complete i w => some (i,w)
    | _ => none
  let some x := c.locals.lookup ⟨0,"x"⟩ | throw "missing old"
  let some y := c.locals.lookup ⟨0,"y"⟩ | throw "missing sum"
  unless frames == #[(4,0x1abcde00),(5,0x1abcde00),(6,0x10000500)] &&
      u.tcsMem[x.toNat]! == 0xabcde && u.tcsMem[y.toNat]! == 0xb0000005 &&
      u.ext.node.cache.word 0 == 5 && u.wallClock == 2502 && u.stk == 0 do
    throw s!"mixed CALL {frames} at {u.wallClock}, memory {u.ext.node.cache.word 0}"
  -- Two immediate calls have equal source ticks. A serial successor
  -- waits for release. A fork sibling must keep the same launch slot.
  let a : ProgramM rack Unit := call (directLoad (channel 4)) ()
  let b : ProgramM rack Unit := call (directLoad (channel 5)) ()
  let serial := MonadProgram.stage "launch" (a *> Source.Builder.stamp "second" *> b)
  let words ← Tests.installed (serial *> wait 10·us) 0 [] ps
  let state ← untilHold words.image.words initial
  let sent := state.ext.node.board.trace.filterMap fun (_,e) => match e with
    | .complete i w => some (i,w)
    | _ => none
  unless sent == #[(4,0x1abcde00),(5,0x1abcde00)] && state.wallClock == 2502 &&
      state.stk == 0 do throw s!"serial launch {sent} at {state.wallClock}"
  let third : ProgramM rack Unit := call (directLoad (channel 6)) ()
  for nested in [parAll [serial,wait 0·us],parAll [wait 0·us,serial]] do
    let image ← Tests.installed (nested *> third *> wait 10·us) 0 [] ps
    let out ← untilHold image.image.words initial
    let order := out.ext.node.board.trace.filterMap fun (_,e) => match e with
      | .complete i w => some (i,w)
      | _ => none
    unless order == sent.push (6,0x1abcde00) && out.wallClock == 2502 && out.stk == 0 do
      throw "lost serial release at fork join"
  let .error msg := Tests.installed (parAll [a,b] *> wait 10·us) 0 [] ps
    | throw "serialized simultaneous calls"
  unless msg.contains "exclusive CALL interval" do throw msg
  for bad in [program 1·us,callInto (unsupported (channel 1)) () ()] do
    if (Tests.installed bad 0 [] ps).isOk then throw "invalid mixed CALL accepted"

rtdef invalidReturn := do
  let x ← offsets.load 0
  return Source.Expr.binary .addIndex x (.result ⟨0,99⟩)

private def localFlow : Except String Unit := do
  let read : CatSeq.Entry.Region rack := .emit (.memory (.load offsets.object (.fixed 0) 7))
  let output : CatSeq.Entry.Region rack :=
    .emit (.loadDA8 (channel 0) (.encode .dacLow (.binary .addIndex (.lit 2) (.result ⟨0,7⟩))))
  let otherType : CatSeq.Entry.Region rack := .emit (.loadDA8 (channel 0) (.result ⟨0,7⟩))
  let skip : CatSeq.Entry.Region rack := .wait (.fixed 0)
  let branch : CatSeq.Entry.Region rack := .choice .path (.flag (.lit true)) read skip
  let loop := Source.Block.loop (.counted 2) none skip read
  let valid := Source.Block.seq read output
  let checked (b : CatSeq.Entry.Region rack) (i : BoardId rack) := do
    CatSeq.Entry.checkLocalReads (← Source.ControlIR.prepare CatSeq.Entry.needs b) i
  checked valid 0
  checked (.loop (.counted 2) none skip valid) 0
  for invalid in [output, .seq read read, .seq read otherType, .seq output read,
      .seq branch output, .seq loop output, .par read output] do
    if (checked invalid 0).isOk then throw "invalid local snapshot scope"
  if (checked valid 1).isOk then throw "remote region"
  if (invalidReturn.checkLocalReads 0).isOk then throw "nested missing return"
  let hidden := Source.define (r := rack) "strict" [] (pure
    (Source.Expr.select (.lit 1) (.lit 0) (.result ⟨0,9⟩) : Source.Expr (Source.arguments []) .index))
  let .error "[strict] snapshot has no dominating local definition" := hidden.body
    | throw "unselected operand bypassed dominance"
  let bad : ProgramM rack Unit := do
    let x ← wordVar 0 "x"
    callInto invalidReturn () x
  let .error "[invalidReturn] snapshot has no dominating local definition" := invalidReturn.body
    | throw "definition accepted an unbound nested operand"
  let .error "[invalidReturn] snapshot has no dominating local definition" := Tests.installed bad 0
    | throw "target placement masked the source error"

private def entryLoads : Except String Unit := do
  let ps : List (Source.Memory.Placement rack) := [⟨codes.object,.dch 0⟩,⟨offsets.object,.scp 12⟩]
  let program (dt : Duration) : ProgramM rack Unit := do
    codes.forEachIndex (fun i => do
      let x ← codes.loadAt i
      let y ← offsets.load 0
      (channel 4).load x
      (channel 5).load x
      (channel 6).load (.encode .dacLow (.binary .addIndex y (.lit 7)))) (some dt)
  let c ← Tests.installed (program 5·us) 0 [] ps
  let initial := {Tests.Flex.entry with
    ext.node.cache.words := ({} : Std.TreeMap Nat Word).insert 0 0xabcde
    ext.node.scratch := Tests.Flex.entry.ext.node.scratch.set! 24 0xaffffffe}
  let u ← untilHold c.image.words initial
  let launches := u.ext.node.board.trace.filterMap fun (t,e) => match e with
    | .launch i w _ => some (t,i,w.toNat)
    | _ => none
  let #[(a,4,0x1abcde00),(b,5,0x1abcde00),(d,6,0x10000500)] := launches
    | throw s!"entry DA8 frames {launches}"
  unless b-a == 7 && d-b == 7 && c.locals.isEmpty && u.stk == 0 do throw "entry DA8 burst"
  let ordered : ProgramM rack Unit := do
    (channel 0).load (← codes.load 0)
    codes.store 0 (.lit 3)
    (channel 0).load (← codes.load 0)
    wait 5·us
  let c ← Tests.installed ordered 0 [] ps
  let v ← untilHold c.image.words initial 1252
  let frames := v.ext.node.board.trace.filterMap fun (_,e) => match e with
    | .complete 0 w => some w
    | _ => none
  unless frames == #[0x1abcde00,0x10000300] && v.wallClock == 1252 do
    throw "entry launch crossed a memory effect or deadline"
  let alias : ProgramM rack Unit := do
    (channel 3).load (.lit 1)
    (channel 3).load (.lit 2)
  for bad in [alias,program 1·us] do
    if (Tests.installed bad 0 [] ps).isOk then throw "invalid entry DA8 burst"

private def transparentBursts : Except String Unit := do
  let a : ProgramM rack Unit := (channel 0).load (.lit 1)
  let b : ProgramM rack Unit := (channel 1).load (.lit 2)
  let variants (x : ProgramM rack Unit) : List (ProgramM rack Unit) :=
    [do a; x, do a; wait 0·us; x, do a; Source.Builder.stamp "pending"; x,
     do a; MonadProgram.stage "inner" x,
     do MonadProgram.stage "first" a; x, do (do a; pure ()); x,
     do a; Source.Build.scope (.located ⟨"probe.lean",1,4⟩) x]
  let reference ← Tests.installed (do a; b; wait 2·us) 0
  for body in variants b do
    let p : ProgramM rack Unit := do body; wait 2·us
    let (_,region) ← p.run
    let trace ← region.schedule (.fixed 0) (.fixed 0)
    let times := trace.events.filterMap fun (e,d) =>
      match e with | .loadDA8 out _ => some (out.lane.val,d.lower.cycles) | _ => none
    unless times == [(0,0),(1,0)] && trace.cursor.lower.cycles == 500 do throw "burst source trace"
    let c ← Tests.installed p 0
    unless c.image.words == reference.image.words do throw "wrapper changed a DA8 burst"
  let u ← untilHold reference.image.words Tests.Flex.entry 500
  let events := u.ext.node.board.trace
  let launches := events.filterMap fun (t,e) => match e with
    | .launch i .. => some (i,t)
    | _ => none
  let done := events.filterMap fun (t,e) => match e with
    | .complete i _ => some (i,t)
    | _ => none
  let latched := events.filterMap fun (t,e) => match e with
    | .latch i _ => some (i,t)
    | _ => none
  unless launches == #[(0,61),(1,68)] && done == #[(0,301),(1,308)] &&
      latched == done && u.wallClock == 502 do throw "burst replay drift"
  let board := Tests.Flex.entry.ext.node.board
  let held := {Tests.Flex.entry with
    ext.node.board.cou := board.cou.set! 2 (DA8.ldacMask 2 [0,1])}
  let high ← untilHold reference.image.words held 500
  let state := high.ext.node.board
  unless state.spi[0]!.input == 1 && state.spi[1]!.input == 2 &&
      state.spi[0]!.output == 0 && state.spi[1]!.output == 0 &&
      !(state.trace.any fun (_,e) => e matches .latch ..) do throw "completion bypassed high LDAC"
  for body in variants a do
    let .error "DA8 lane reused before SPI completion" :=
      Tests.installed (do body; wait 5·us) 0 | throw "wrapper hid a DA8 conflict"
  let inbox : Source.Inbox rack := ⟨0,7⟩
  let empty : ProgramM rack Unit := do
    a
    Source.Builder.stamp "pending"
    wait 0·us
    inbox.arrived.await
    inbox.arrived.await
  let c ← Tests.installed empty 0
  let first ← untilHold c.image.words Tests.Flex.entry
  unless first.ext.node.board.spi[0]!.output == 1 && first.rsm == 2 do
    throw "cut stranded a pending load"
  let some resume := Spec.Flex.receive first (first.wallClock+40) 7 0 0 | throw "first cut"
  let second ← untilHold c.image.words resume
  unless second.rsm == 2 && second.ext.node.board.trace == first.ext.node.board.trace do
    throw "load crossed an empty epoch"
  let split ← Tests.installed (do a; wait 2·us; a; wait 2·us) 0
  let v ← untilHold split.image.words Tests.Flex.entry 1000
  let starts := v.ext.node.board.trace.filterMap fun (t,e) =>
    if e matches .launch .. then some t else none
  unless starts == #[50,550] && v.wallClock == 1002 do throw "lost a real wait"

private def edges : Except String Unit := do
  let pin : TrigIn rack := {board := 0, source := .gpio 1}
  for rising in [true,false] do
    let event := if rising then pin.rising else pin.falling
    let program : ProgramM rack Unit := do
      let t ← wordVar 0 "stamp"
      event.awaitStamp t
      wait 1·us
    let c ← Tests.installed program 0
    let some reg := c.locals.lookup ⟨0,"stamp"⟩ | throw "no stamp"
    let input (t : Nat) : Word :=
      (if t ≥ 100 then 1 else 0) ||| (if decide (t ≥ 200) == rising then 2 else 0)
    let start := {Tests.Flex.entry with
      ext.node.board.tags := .replicate 1024 (42,1)
      ext.node.board.stampOffset := 0xffff80
      ext.node.board.gpio := {extTtlIn := input, ttl := 9, dio := #v[1,2,3,3]}}
    let parked ← untilHold c.image.words start
    unless parked.ext.node.board.tags.isEmpty && parked.ext.node.board.gpio.ttl == 10 do
      throw "stale FIFO or changed GPIO output"
    let some quiet := Spec.Flex.gpioArrival parked 100 | throw "unselected edge"
    unless quiet.holdAt.isSome && quiet.ext.node.board.tags.isEmpty do throw "wrong input"
    let some awake := Spec.Flex.gpioArrival quiet 200 3 | throw "missing selected edge"
    unless awake.wallClock == 203 && awake.ext.node.board.tags == #[(72,2)] do
      throw "edge stamp or release latency"
    let done ← untilHold c.image.words awake
    unless done.tcsMem[reg.toNat]! == 72 && done.ext.node.board.tags.isEmpty &&
        done.ext.node.board.gpio.ttl == 8 && done.wallClock == 455 do
      throw s!"edge exit {done.wallClock}, stamp {done.tcsMem[reg.toNat]!}"
  let other : TrigIn rack := {board := 1, source := .gpio 0}
  let short : ProgramM rack Unit := do pin.rising.await; wait 4·ns
  for bad in [other.rising.await, short, pin.rising.awaitStamp ⟨0,"missing"⟩] do
    if (Tests.installed bad 0).isOk then throw "invalid GPIO event accepted"

private def gpioTimer : Except String Unit := do
  let pin : TrigIn rack := {board := 0, source := .gpio 1}
  let c ← Tests.installed (do pin.rising.await; wait 10·ms; pin.rising.await) 0
  let words := c.image.words
  unless words.size < 100 do throw "expanded GPIO delay"
  let initial := {Tests.Flex.entry with
    ext.node.board.gpio.extTtlIn := fun t => if t ≥ 100 then 2 else 0}
  let armed ← untilHold words initial
  unless armed.rsm == 0x80 do throw "non-exclusive GPIO wake"
  let some awake := Spec.Flex.gpioArrival armed 100 3 | throw "GPIO wake"
  let some first := Spec.Flex.fetch words awake | throw "GPIO cleanup"
  unless first.rsm == 4 && !first.pendingResume do throw "GPIO did not restore TIM"
  let done ← untilHold words first
  unless done.wallClock == awake.wallClock + 2500000 + armed.wallClock &&
      done.rsm == 0x80 && done.ext.node.deadline.isNone && !done.pendingResume &&
      !done.resumeMisaligned && done.ext.node.board.tags.isEmpty do
    throw "Flex GPIO did not rearm on time"

private def mail : Except String Unit := do
  let inbox : Source.Mailbox.In rack Source.Mailbox.Pair := ⟨⟨0,255⟩⟩
  let reply : Source.Mailbox.Out rack Source.Mailbox.Pair := ⟨0,⟨⟨1,512⟩⟩⟩
  let program : ProgramM rack Unit := do
    inbox.arrived.await
    reply.send (← inbox.read)
  let c ← Tests.installed program 0 [(1,77)]
  let parked ← untilHold c.image.words Tests.Flex.entry
  let some silent := Spec.Flex.receive parked (parked.wallClock+40) 254 8 9 | throw "silent"
  unless silent.holdAt.isSome do throw "wrong Flex wake"
  let some awake := Spec.Flex.receive silent (silent.wallClock+40) 255 8 9 | throw "wake"
  let some clear := Spec.Flex.fetch c.image.words awake | throw "restore RSM"
  unless clear.rsm == 4 && !clear.pendingResume do throw "Flex mailbox did not restore TIM"
  let some newer := Spec.Flex.receive clear clear.wallClock 255 17 19 | throw "overwrite"
  let done ← untilHold c.image.words newer
  unless done.ext.node.sent.map Prod.snd == [#v[19,17,512,77]] do throw "wrong Flex reply"
  let bad : Source.Mailbox.In rack Source.Mailbox.Pair := ⟨⟨0,256⟩⟩
  if (Tests.installed bad.arrived.await 0).isOk then throw "wrapped tag"
  let invalid : Source.Mailbox.Out rack Source.Mailbox.Pair := ⟨1,bad⟩
  if (Tests.installed (invalid.send ⟨.lit 1,.lit 2⟩) 1 [(0,8)]).isOk then throw "wrong target"

private def samples : Source.Buffer rack .constant 20 .dac := ⟨0,44⟩

rtdef timedSamples (a : DA8Out rack) := fun (x : .index) => do
  samples.forEachIndex (fun i => do
    a.load (← samples.loadAt i)
    (channel 1).load (.encode .dacLow x)) (some 50·us)
  return x

rtdef delayed (a : DA8Out rack) := fun (x : .index) => do
  wait 5·us
  a.load (.encode .dacLow x)
  return x

rtdef blocking (pin : TrigIn rack) := do
  pin.rising.await

rtdef endless (a : DA8Out rack) := do
  foreverRT (a.load (.lit 0))

private def quadrature : Source.Buffer rack .constant 20 .dac := ⟨0,45⟩

rtdef rotate := fun (x : .index) => do
  samples.forEachIndex (fun i => do
    let a ← samples.loadAt i
    let b ← quadrature.loadAt i
    DA8Out.commitAfter 49·us [(channel 0,a),(channel 3,b)]) (some 50·us)
  return x

private def rotation : Except String Unit := do
  let pin : TrigIn rack := {board := 0, source := .gpio 0}
  let driver : ProgramM rack Unit := do
    let v ← wordVar 0 "input" 12
    foreverRT do
      pin.rising.await
      callInto rotate v v
  let ps : List (Source.Memory.Placement rack) :=
    [⟨samples.object,.dch 0⟩,⟨quadrature.object,.dch 80⟩]
  let c ← Tests.installed driver 0 [] ps
  let wave : Array Word := #[100,131,159,181,195,200,195,181,159,131,
    100,69,41,19,5,0,5,19,41,69]
  let mut data : Std.TreeMap Nat Word := {}
  for j in [:20] do
    data := (data.insert j wave[j]!).insert (20+j) wave[(j+5)%20]!
  -- Compile two independent domains on the same physical rig. Only
  -- replayed pin levels cross the boundary. No common PC or time origin.
  let gate : TtlOut rack := .master 1 rfl 0
  let tx : ProgramM rack Unit := do
    wait 2·us
    gate.pulse 10·us
  let (_,master) ← CatSeq.compile (.single (1 : BoardId rack)) tx
  let trace ← Lowering.ImageReplay.replay .master master.primary {ext.board := {}} 100
  let #[⟨rise,.ttl 1⟩,⟨fall,.ttl 0⟩] := trace.events | throw "wrong trigger shape"
  unless rise == 502 && fall == 3002 do throw "shifted trigger"
  let level (t : Nat) : Word := if rise ≤ t && t < fall then 1 else 0
  let init := {Tests.Flex.entry with
    ext.node.cache.words := data
    ext.node.board.gpio.extTtlIn := level}
  let armed ← untilHold c.image.words init
  let some missed := Spec.Flex.gpioArrival armed fall | throw "falling edge"
  unless missed.holdAt.isSome && missed.ext.node.board.tags.isEmpty do throw "fall woke rising wait"
  for release in [0,3] do
    let some awake := Spec.Flex.gpioArrival armed rise release | throw "missing GPIO release"
    let done ← untilHold c.image.words awake 60000
    let edges := done.ext.node.board.trace.filterMap fun (t,e) => match e with
      | .latch i value => some (t,i,value)
      | _ => none
    unless edges.size == 40 && done.stk == 0 && done.rsm == 0x80 do
      throw s!"rotation did not rearm {edges.size} {done.stk} {done.rsm}"
    for j in [:20] do
      -- Wake, argument, CALL, prologue, argument copy and loop setup.
      let entryTicks := 4 + 1 + 10 + 5 + 2 + 2
      let t := rise + release + entryTicks + 12250 + j*12500
      unless edges[2*j]! == (t,0,wave[j]!.truncate 20) &&
          edges[2*j+1]! == (t+2,3,wave[(j+5)%20]!.truncate 20) do
        throw s!"rotation point {j} at {edges[2*j]!} and {edges[2*j+1]!}"

private def contracts : Except String Unit := do
  let pin : TrigIn rack := {board := 0, source := .gpio 0}
  let loop := timedSamples (channel 0)
  unless (← loop.localDuration) == 250000 &&
      (← (delayed (channel 0)).localDuration) == 1250 do throw "wrong callable duration"
  if loop.fixedTrace.isOk then throw "loop flattened by rigid projection"
  for c in [blocking pin, endless (channel 0)] do
    discard c.body
    if c.localDuration.isOk then throw "nonreturning CALL accepted"

open RTMQ.Assembly in
private def frames : Except String Unit := do
  let (group,cost,()) ← returningGroup "nested" 2 fun args => do
    let dst ← slot
    let nested ← CatSeq.Entry.issue (r := rack) [] 0
      (fun cell => pure (if cell.name == "src" then args[0]! else dst))
      (load (channel 4)) ⟨0,"src"⟩ ⟨0,"dst"⟩
    return (#[args[1]!,dst,args[0]!,args[1]!],nested.toCallTiming.release,())
  let (_,cache) ← (do
    for candidate in [group,group,{group with peak := group.peak + 1}] do
      discard (CatSeq.Entry.LocalCall.issueGroup candidate cost [2,3] [4,5,6,7])).run {}
  unless cache.localGroups.size == 2 do throw "CALL cache ignored resource contract"
  let ((regs,elapsed),image) ← assemble rack.boards[0].kind do
    let x ← variableReg 17
    let y ← variableReg 29
    let outputs ← (List.range 4).mapM fun _ => slot
    let cycles ← CatSeq.Entry.LocalCall.issueGroup group cost [x,y] outputs
    return (x :: y :: outputs,cycles)
  let s ← untilHold image.words Tests.Flex.entry (image.words.size + 10)
  unless s.stk == 0 && s.wallClock == 4 + elapsed + 2 &&
      regs.map (fun r => s.tcsMem[r.toNat]!) == [17,29,29,17,17,29] &&
      s.ext.node.board.spi[4]!.input == 17 && image.peak > RegisterWindow.taskFloor do
    throw s!"returning window failed at {s.wallClock} for {elapsed} cycles"
  let overflow := returningGroup "overflow" 0 fun _ => do
    for _ in [:RegisterWindow.driverWidth] do discard slot
    return (#[],0,())
  if overflow.isOk then throw "frame overwrote the saved link"

rtdef chooseDelay (a : DA8Out rack) := fun (flag : .bit) => do
  ifRT (.flag flag) (do a.load (.lit 7); wait 3·us) (do a.load (.lit 9); wait 5·us)

rtdef variableDelay (a : DA8Out rack) := do
  ifRT (.nonzero ⟨a.board,"flag"⟩) (wait 1·us) (wait 2·us) .path

rtdef anchored (a : DA8Out rack) := do
  wait 1·us
  at 5·us do a.load (.lit 1)

private def sourceClock : Except String Unit := do
  let loop := timedSamples (channel 0)
  let x : Source.Cell rack := ⟨0,"input"⟩
  let duration (p : ProgramM rack Unit) := do
    let (t,_) ← (p *> currentCursor).run
    return t
  let ordinary := call loop 7 (m := ProgramM rack)
  let localCall := callInto loop x x
  for p in [ordinary, localCall] do
    unless (← duration p) == 1·ms &&
        (← duration (parAll [p,wait 2·ms])) == 2·ms &&
        (← duration (parAll [wait 1·us,p])) == 1·ms &&
        (← duration (wait 4·us *> withLead 2·us p *> withLag 3·us p)) == 4·us do
      throw "structured call changed cursor"
  let branch := chooseDelay (channel 1)
  unless (← duration (call branch true)) == 5·us &&
      (← duration (callInto branch x ())) == 5·us do throw "wrong join time"
  let pin : TrigIn rack := {board := 0,source := .gpio 0}
  unless (← duration (call (anchored (channel 1)) ())) == 5·us do throw "double-counted anchor"
  for bad in [blocking pin,endless (channel 0),variableDelay (channel 0)] do
    if (duration (call bad ())).isOk || (duration (callInto bad () ())).isOk then
      throw "accepted nonreturning invocation"

private def timedCalls : Except String Unit := do
  let ps : List (Source.Memory.Placement rack) := [⟨samples.object,.dch 0⟩]
  let action : ProgramM rack Unit := do
    let src ← wordVar 0 "src" 51
    let dst ← wordVar 0 "dst"
    callInto (timedSamples (channel 0)) src dst
  let (t,_) ← (do action; currentCursor).run
  unless t == 1·ms do throw "CALL cursor drift"
  let image ← Tests.installed action 0 [] ps
  let cache := (List.range 20).foldl (fun m j => m.insert j (BitVec.ofNat 32 (j+11)))
    ({} : Std.TreeMap Nat Word)
  let init := {Tests.Flex.entry with ext.node.cache.words := cache}
  let done ← untilHold image.image.words init 50000
  let events := done.ext.node.board.trace.filterMap fun (tick,e) => match e with
    | .complete lane w => some (tick,lane,w)
    | _ => none
  let some reg := image.locals.lookup ⟨0,"dst"⟩ | throw "missing returned index"
  unless image.image.words.size < 3000 && image.image.symbols.length == 1 &&
      image.contract.time == .fixed 250000 && events.size == 40 &&
      done.stk == 0 && done.tcsMem[reg.toNat]! == 51 do throw "invalid timed CALL"
  let inline : ProgramM rack Unit :=
    samples.forEachIndex (fun i => do
      (channel 0).load (← samples.loadAt i)
      (channel 1).load (.lit 51)) (some 50·us)
  let directImage ← Tests.installed inline 0 [] ps
  let directState ← untilHold directImage.image.words init 50000
  let relative (s : NodeState Spec.Flex.Ext) := Id.run do
    let points := s.ext.node.board.trace.filterMap fun (t,e) => match e with
      | .complete lane w => some (t,lane,w)
      | _ => none
    let some (origin,_) := points[0]? | return #[]
    return points.map fun (t,p) => (t-origin,p)
  unless relative directState == relative done do throw "entry and function disagree"
  let first := events[0]!.1
  for j in [:20] do
    let tick := first + j*12500
    unless events[2*j]! == (tick,0,AD5791.msbWord (AD5791.dataFrame (BitVec.ofNat 20 (11+j)))) &&
        events[2*j+1]! == (tick+7,1,AD5791.msbWord (AD5791.dataFrame 51)) do
      throw s!"CALL iteration {j}"
  let timing : Scheduling.CallTiming := {origin := 10, duration := 50, completion := 68, peripheral := 71}
  unless timing.effect 23 == 33 && timing.tail == 11 && timing.rearm 2 == 71 &&
      timing.rearm 5 == 73 && Scheduling.TimeBoundary.deadline.plan 70 timing.release 0 == none &&
      Scheduling.TimeBoundary.drain.plan timing.duration timing.release 0 == some 0 do
    throw "incorrect return or peripheral occupancy"
  let exact := done.wallClock - 2 - 250000
  let budget (n : Nat) : ProgramM rack Unit := do action; wait ⟨n⟩
  let fit ← Tests.installed (budget exact) 0 [] ps
  let tight ← untilHold fit.image.words init 50000
  unless tight.wallClock == done.wallClock do throw "incorrect machine CALL cost"
  if (Tests.installed (budget (exact-1)) 0 [] ps).isOk then throw "late return accepted"
  let mut endTime := none
  for b in [0,1] do
    let branch : ProgramM rack Unit := do
      let flag ← wordVar 0 "condition" b
      callInto (chooseDelay (channel 1)) flag ()
    let c ← Tests.installed branch 0
    let u ← untilHold c.image.words init 3000
    if let some prev := endTime then
      unless u.wallClock == prev do throw "different fixed branch costs"
    endTime := some u.wallClock
    unless u.ext.node.board.spi[1]!.input == (if b == 0 then 9 else 7) do throw "branch output"
  let pin : TrigIn rack := {board := 0, source := .gpio 0}
  for bad in [blocking pin, endless (channel 0)] do
    if (Tests.installed (callInto bad () ()) 0).isOk then throw "blocking function"

rtdef truncateCode (a : DA8Out rack) := fun (x : .dac) => do
  a.load x
  return x

private def narrowArgument : Except String Unit := do
  let program : ProgramM rack Unit := do
    let input ← wordVar 0 "full" 0xfaf12345
    let result ← wordVar 0 "code"
    callInto (truncateCode (channel 0)) input result
  let c ← Tests.installed program 0
  let s ← untilHold c.image.words Tests.Flex.entry
  let some result := c.locals.lookup ⟨0,"code"⟩ | throw "missing DAC result"
  unless s.tcsMem[result.toNat]! == 0x12345 && s.ext.node.board.spi[0]!.input == 0x12345 do
    throw "word argument escaped the DAC width"

def check : IO Unit := IO.ofExcept (sourceClock *> rotation *> narrowArgument *> timedCalls *> frames *> contracts *> mail *> edges *> gpioTimer *> replay *> mixedReplay *> localFlow *> entryLoads *> transparentBursts)
end Tests.FlexCall
