import Pipeline.RTMQ.Experiment.Run
import Tests.Host

namespace Tests.Onboard
open CatSeq CatSeq.Template Pipeline.RTMQ.Onboard
open RTMQ.IR RTMQ.Spec RTMQ.Lowering RTMQ.Controller.Onboard

-- Fixed transport and bridge limits. A zero GHI still occupies PL1.
example : loadImm 2 0 = [.glo 2 0] ∧ loadPair 2 0 = (.glo 2 0,.ghi 2 0) := by decide
example : liveLimit = 26 ∧ slotBase = 192 ∧ (checkWidth 26 94).isOk ∧
    ¬ (checkWidth 27 0).isOk ∧ ¬ (checkWidth 26 95).isOk := by decide

example (a : CsrAddr) (v : CatSeq.Template.Operand s Word) (n : Nat) :
    (materialize n [.wide a v]).2 = [.nop .next,amkWriteSubfile a (.reg (window n))] := rfl

/-- The high slot of a wide relocation is the ISA zero-mask AMK. -/
example : packetWord (.nop .next) = true := by decide +kernel

private def addresses : AddressMap Host.rack :=
  ⟨fun i => ⟨0,if i.val == 0 then 0 else 2⟩,by decide⟩

private def key : Session := ⟨37,9⟩

private def ticket (epoch count : Nat) : Ticket :=
  {session := key, run := 42, epoch := BitVec.ofNat 32 epoch, count}

private def entry : Replay.Fleet Host.rack
  | ⟨0,_⟩ => {ext.board := {}}
  | ⟨1,_⟩ => {ext.board.markOwned := 0}

private def idle : IdleInvariant Host.rack := {board := fun _ => {pins := ⟨-1,0⟩}}

private def comparePoint (m : RigidIsland Host.rack pointDomain)
    (host : Pipeline.RTMQ.Host.Shot Host.rack s) : Except String Unit := do
  let .last t := host.timing | throw "unexpected epoch"
  unless t.duration.value.cycles == m.duration.eval 0 do throw "completion time"
  for i in List.finRange Host.rack.boards.size do
    Host.compare m i {entry i with rsm := 4} host.boards[i].2.data

private def compareSubmission (host : Pipeline.RTMQ.Host.Shot Host.rack s)
    (traces : Array (Array Replay.Trace)) : Except String Unit := do
  for i in List.finRange Host.rack.boards.size do
    let u := {entry i with rsm := 4}
    let words := host.boards[i].2.data
    let expected ← ImageReplay.replay _ words u words.size
    for batch in traces do
      let some obs := batch[i.val]? | throw "missing response"
      unless obs.events == expected.events && obs.elapsed+2 == expected.parkedAt do
        throw s!"board {i.val} differs from installed Host image"

private def mixed : Except String Unit := do
  let s ← Host.schema
  let schedule ← Host.program s true
  let im ← compile key.installation Host.fabric addresses schedule
  let original := [(← im.image 0).words,(← im.image 1).words]
  -- Versioned footprint for ADR 13. The transport width above is fixed.
  unless original.map Array.size == [401,127] do throw "Onboard image sizes (ADR 13)"
  let first ← s.bind (Host.args 3·us 2·us 0·MHz 0·FS)
  let mut host ← Pipeline.RTMQ.Host.compile schedule first
  for (en,flags) in [(2#32,0#32),(0,2)] do
    let bad : Replay.Fleet Host.rack := fun i => {entry i with excEnable := en, excFlags := flags}
    if (Replay.install im key idle bad).isOk then throw "EXC at loading hold"
  let mut rt ← Replay.install im key idle entry
  let mut epoch := 0
  for (w,d,f,a) in [(3·us,2·us,0·MHz,0·FS), (8·us,2·us,60·MHz,0.5·FS),
      (5·us,1.5·us,3·MHz,0.15·FS), (5·us,1.5·us,60·MHz,0.5·FS),
      (3·us,2·us,0·MHz,0·FS), (3·us,2·us,0·MHz,0·FS)] do
    epoch := epoch+1
    let args := Host.args w d f a
    let (next,result) := Replay.submit rt (ticket epoch 2) args
    let (shot,traces) ← result
    rt := next
    unless traces.size == 2 && rt.phase = .idle epoch &&
        shot.positions == [("marker",⟨0,w+d⟩)] do throw "repeat or logical stamp"
    host := (host.bind shot.binding).materialize
    let .last clocks := host.timing | throw "unexpected epoch"
    unless clocks.duration.value == shot.duration && clocks.origin.value == shot.origin &&
        clocks.cursor.value == shot.cursor && shot.cursor == w+d+3·us &&
        clocks.stamps.map (fun (name,t) => (name,(⟨0,t.value⟩ : LogicalPosition))) == shot.positions do
      throw "Host clock mismatch"
    compareSubmission host traces
    for i in List.finRange Host.rack.boards.size do
      unless original[i.val]? == some (← im.image i).words do throw "ICH changed"
  comparePoint (← Host.concrete 3·us 2·us 0·MHz 0·FS true) host
  let valid := Host.args 4·us 1·us 1·MHz 0.1·FS
  let (stopped,ok) := Replay.submit rt (ticket 7 4) valid (some 1)
  let (_,xs) ← ok
  unless xs.size == 1 && stopped.phase = .idle 7 do throw "silent stop ignored"
  for bad in [[],valid ++ valid,Host.args 9·us 1·us 0·MHz 0·FS] do
    let (blocked,x) := Replay.submit stopped (ticket 8 1) bad
    if x.isOk || (Replay.submit blocked (ticket 8 1) valid).2.isOk then throw "stale release"

  if (Replay.submit stopped (ticket 8 1) valid none (some 1)).2.isOk then
    throw "short preparation budget accepted"
  for bad in [ticket 7 1, ticket 9 1, ticket 8 0, {ticket 8 1 with version := 1}, {ticket 8 1 with run := 0},
      {ticket 8 1 with session := ⟨38,9⟩}, {ticket 8 1 with session := ⟨37,10⟩}] do
    if (Replay.submit stopped bad valid).2.isOk then throw "invalid header"
  let split ← AddressMap.check (r := Host.rack) fun i => ⟨i.val,0⟩
  if (compile key.installation Host.fabric split schedule).isOk then throw "unreachable worker"

/-- The original two-board example has no trailing RF park. The logical
    cursor must move with the gate even when the physical origin is nonzero. -/
private def endpoints : Except String Unit := do
  let s ← Schema.create [⟨"width",.duration 3·us,.duration 8·us⟩]
  let width ← Source.Expr.parameter {schema := s} "width" .duration
  let gate : TtlOut Host.rack := .rwg 1 .full rfl 0
  let marker : TtlOut Host.rack := .master 0 rfl 8
  let p : Source.Builder Host.rack {schema := s} Unit := do
    gate.pulseFor width
    Source.Builder.stamp "fall"
    wait 2·us
    Source.Builder.stamp "rise"
    marker.pulse 1·us
  let (_,im) ← compileTemplate key.installation Host.fabric addresses p
  let mut rt ← Replay.install im key idle entry
  let (_,schedule) ← Source.Builder.prepare p 0 rfl
  let mut host ← Pipeline.RTMQ.Host.compile schedule s.lowerBinding
  for (w,j) in [3·us,8·us].zipIdx do
    let (next,result) := Replay.submit rt (ticket (j+1) 1) [("width",.duration w)]
    let (shot,#[batch]) ← result | throw "missing gate trace"
    unless shot.positions == [("fall",⟨0,w⟩),("rise",⟨0,w+2·us⟩)] &&
        shot.cursor == w+3·us do throw "padded logical timeline"
    let island := im.island.bind shot.binding
    host := (host.bind shot.binding).materialize
    unless island.duration == shot.duration do throw "gate duration mismatch"
    compareSubmission host #[batch]
    rt := next
  let point : CompileM Host.rack Unit := ProgramM.lower do
    gate.pulse 8·us
    wait 2·us
    marker.pulse 1·us
  let (_, .island m, _) ← point.runRTProgram | throw "unexpected concrete synchronization"
  comparePoint m host

private def protocol : Except String Unit := do
  let q : Request := ⟨ticket 1 2,[(0,[0],[0]),(1,[7],[7,11])]⟩
  let loading := step key (.idle 0) (.prepare q)
  let [a,b] := q.expected 0 | throw "participant count"
  for batch in [[],[a],[a,a],[b,a],[a,b,b],[a,{b with ingress := []}],
      [a,{b with ingress := [6]}],[a,{b with slot := [7,10]}],
      [a,{b with ticket := {ticket 1 2 with run := 43}}],[a,{b with ticket := ticket 2 2}],[a,{b with serial := 1}]] do
    unless step key loading (.commit batch) = .blocked do throw "mixed or incomplete snapshot"
  let running := step key loading (.commit [a,b])
  unless running = .running q 0 && step key running (.prepare q) = .blocked &&
      step key running (.complete [a] false) = .blocked &&
      step key (step key loading .abort) (.commit [a,b]) = .blocked &&
      step key (step key running (.complete [a,b] false)) (.commit [a,b]) = .blocked &&
      step key (.idle (2^32-1)) (.prepare q) = .blocked &&
      step {key with generation := 10} (.idle 0) (.prepare q) = .blocked do
    throw "epoch, abort, restart or repeat isolation"

private abbrev solo : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
private def bus : BroadcastPlan solo := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
private def initial : Replay.Fleet solo | ⟨0,_⟩ => {ext.board := {}}
private def allLow : IdleInvariant solo := {board := fun _ => {pins := ⟨-1,0⟩}}

private def transport : Except String Unit := do
  let parked : ImageReplay.Machine .master := {ext.board := {},pc := 2,holdAt := some 2}
  let frame (r : Reg) (v : Word) : Frame :=
    #v[encode (.ghi r (v.extractLsb' 20 12)),encode (.glo r (v.extractLsb' 0 20)),0x400000,2]
  let a := frame 32 0xabcdefff
  let b := frame 33 0
  let xs := [0xabcdefff,0]
  let _ ← Replay.receive parked 2 20 xs [(5,a),(10,b)]
  for frames in [[(5,a)],[(5,b),(10,a)],[(5,a),(10,frame 33 1)],[(5,a),(10,a)],
      [(5,a.set 3 3),(10,b)],[(5,a),(10,b.set 2 7)],[(5,a),(10,b),(11,b)]] do
    if (Replay.receive parked 2 20 xs frames).isOk then throw "accepted malformed frames"
  if (Replay.receive {parked with holdAt := none} 2 20 xs [(5,a),(10,b)]).isOk then
    throw "delivery into active slot"

private def limits : Except String Unit := do
  if (Duration.checkedNs 5).isOk || (checkWidth 27 0).isOk || (checkWidth 1 120).isOk ||
      bodyAllowed [.nop .hold] || bodyAllowed [.amk timAddr (.xp 2 0) (.reg 32) .next,.nop .hold] then
    throw "off-grid, unallocated TCS or unchecked hold"
  for (lo,hi,ok) in [(9,11,false),(10,11,true),(10,2^32-1,true),(10,2^32,false)] do
    let s ← Schema.create [⟨"ticks",.duration ⟨lo⟩,.duration ⟨hi⟩⟩]
    let t ← s.duration "ticks"
    let p : Source.UserBlock solo {schema := s} := .wait t
    let result := compile key.installation bus ⟨fun _ => ⟨0,0⟩,by decide⟩ (← Source.Program.compile (r := solo) 0 rfl (.last p))
    unless result.isOk == ok do throw s!"wrong admission for {lo}..{hi}"
    if let .ok im := result then
      let image ← im.image 0
      let #[arm] := image.arms | throw "missing prepared wait"
      let op := Instr.amk timAddr (.xp 2 0) (.reg (window arm.use.slot)) .next
      unless image.words[arm.pc]? == some (encode op) &&
          image.words[arm.pc+1]? == some 0x02e30104 do throw "wrong timer pair"
      let split := image.words.set! (arm.pc+1) (encode (.nop .hold))
      if (placeArm split arm.use arm.pc).isOk then throw "accepted bare HOLD"
      let mut rt ← Replay.install im key allLow initial
      for (d,j) in [lo,hi].zipIdx do
        let (next,x) := Replay.submit rt (ticket (j+1) 1) [("ticks",.duration ⟨d⟩)]
        let (_,#[#[obs]]) ← x | throw "missing trace"
        unless obs.elapsed == d do throw "timer bound drift"
        rt := next
  let schema ← Schema.create [⟨"x",.duration ⟨10⟩,.duration ⟨20⟩⟩,
    ⟨"y",.duration ⟨100⟩,.duration ⟨120⟩⟩]
  let x ← schema.duration "x"
  let y ← schema.duration "y"
  let crossing : Source.Builder solo {schema := schema} Unit := do
    par
    | Source.Build.add (.wait x)
    | wait 60·ns
  if (compileTemplate key.installation bus ⟨fun _ => ⟨0,0⟩,by decide⟩ crossing).isOk then
    throw "accepted crossing join"
  let d := (2 : Int) * y - x + x - x
  let p : Source.UserBlock solo {schema := schema} := .wait d
  let im ← compile key.installation bus ⟨fun _ => ⟨0,0⟩,by decide⟩ (← Source.Program.compile (r := solo) 0 rfl (.last p))
  let rt ← Replay.install im key allLow initial
  let (_,#[#[obs]]) ← (Replay.submit rt (ticket 1 1)
    [("x",.duration ⟨19⟩),("y",.duration ⟨120⟩)]).2 | throw "signed timing"
  unless obs.elapsed == 221 do throw "signed evaluation or cancellation"

private def nestedPulse : Except String Unit := do
  let s ← Schema.create [⟨"width",.duration 3·us,.duration 8·us⟩]
  let w ← Source.Expr.parameter {schema := s} "width" .duration
  let gate : TtlOut solo := .master 0 rfl 8
  let inner : TtlOut solo := .master 0 rfl 9
  let marker : TtlOut solo := .master 0 rfl 10
  let p : Source.Builder solo {schema := s} Unit := do
    par
    | gate.pulseFor w
    | at 1·us do inner.pulse 1·us
    wait 2·us
    marker.pulse 1·us
  let (_,im) ← compileTemplate key.installation bus ⟨fun _ => ⟨0,0⟩,by decide⟩ p
  -- Exercise the actual firmware and register windows with an independent
  -- interior case. The binding theorem for the timer is in Tests.Parametric.
  let rt ← Replay.install im key allLow initial
  let (next,result) := Replay.submit rt (ticket 1 1) [("width",.duration ⟨1234⟩)]
  let (_,#[#[obs]]) ← result | throw "missing nested pulse result"
  let u := next.fleet 0
  unless obs.events == #[⟨0,.ttl 256⟩,⟨250,.ttl 768⟩,⟨500,.ttl 256⟩,⟨1234,.ttl 0⟩,
      ⟨1734,.ttl 1024⟩,⟨1984,.ttl 0⟩] && u.tcsMem[32].toNat == 1234 &&
      u.tcsMem[224].toNat == 1234 && u.tcsMem[225].toNat == 733 do
    throw "nested pulse drift"

private def mixedCorners : Except String Unit := do
  let s ← Host.schema
  let w ← s.duration "width"
  let d ← s.duration "delay"
  let gap := w - d - 1.5·us
  for (x,y) in [(3·us,1·us),(8·us,2·us)] do
    let b ← s.bind (Host.args x y 0·MHz 0·FS)
    unless (gap.eval b).cycles ≥ timMinLoad do throw "bad diagonal fixture"
  let corner ← s.bind (Host.args 3·us 2·us 0·MHz 0·FS)
  unless (gap.eval corner).cycles == -125 && !((Time.fixed 0).precedes gap) &&
      !(timer gap).isOk do throw "accepted a negative mixed corner"
  let good ← timer (w - d - 960·ns)
  unless (good.result corner).toNat == timMinLoad do throw "lost inclusive TIM bound"
  let large := (List.replicate 17 w).foldl (· + ·) (Time.fixed 0)
  if (timer large).isOk then throw "unsupported timer expansion"

private def widthProgram (s : Schema) :
    Except String (Source.Schedule solo s × Syscall.WidthCall solo s) := do
  let w ← Source.Expr.parameter {schema := s} "width" .duration
  let p : Source.MasterPulse solo := ⟨`Lab.gate,0,rfl,8,10,100,124⟩
  let c ← Syscall.WidthCall.prepare p ⟨"width",.duration 400·ns,.duration 2·us⟩ w (.fixed 1·us)
  let gate : TtlOut solo := .master 0 rfl 8
  let marker : TtlOut solo := .master 0 rfl 9
  let program : Source.Builder solo {schema := s} Unit := do
    wait 200·ns
    gate.pulse 400·ns
    wait 400·ns
    p.callFor c.domain w
    wait 1·us
    Source.Builder.stamp "suffix"
    marker.pulse 1·us
  return ((← Source.Builder.prepare program 0 rfl).2,c)

private def advance (im : RTMQ.Assembly.Image) (u : NodeState MasterExt) (stop := false) :
    Except String (NodeState MasterExt) := do
  let mut v := u
  for _ in [:30000] do
    if v.holdAt.isSome && v.ext.deadline.isNone then return v
    let some next := fetchStep im.words v | throw s!"bad PC {v.pc}"
    if next.ext.sent.head? != v.ext.sent.head? then
      if let some (_,f) := next.ext.sent.head? then
        if f[3] == 0 then
          let some self := receiveData next next.wallClock (f[2].truncate 20) f[1] f[0]
            | throw "Controller receipt"
          v := self
          continue
        if stop && f[2] == 9 && f[0] == 2 then
          let some stopped := receiveData next next.wallClock 7 1 1 | throw "stop"
          v := stopped
          continue
    v := next
  throw "checkpoint timeout"

private def checkpoints {s : Schema} {inst : Installation solo s}
    (scan : LocalScan inst) (table : LocalScan.Table scan) : Except String Unit := do
  let fab : SyncFabric solo := .single 0
  let abi : RTMQ.Controller.Protocol := {
    command := 1,args := 2,status := 3,decision := 4,state := 6,stopTag := 7,
    capacity := 8,capacityFits := by decide}
  let live : IdleInvariant solo := {board := fun _ => {pins := ⟨-1,1024⟩}}
  let driver ← Primary.prepare fab allLow ⟨fun _ => ⟨0,0⟩,by decide⟩ abi
    (fun _ _ => ⟨1,11,12⟩) 30
  let entry (v : Word) : (i : BoardId solo) → IslandChecker.State solo.boards[i].kind
    | ⟨0,_⟩ => {ext.board.ttl := v,rsm := 4,stk := 256}
  let atoms : TtlOut solo := .master 0 rfl 10
  let load ← CheckedTransition.check allLow live "load" fab (entry 0)
    (atoms.high *> wait 1·us)
  let restore ← CheckedTransition.check live allLow "restore" fab (entry 1024)
    (atoms.low *> wait 1·us)
  -- A fixed two-pin AMK has separate preload and issue intervals.
  let left : TtlOut solo := .master 0 rfl 8
  let right : TtlOut solo := .master 0 rfl 9
  let batch (p : Sequence solo) := do
    let (_,s) ← Source.Builder.prepare (p : Source.Builder solo {schema := Schema.empty} Unit) 0 rfl
    let im ← compileDomain key.installation fab ⟨fun _ => ⟨0,0⟩,by decide⟩ s
    let job ← LocalScan.compile im (⟨0,1⟩ : Source.Buffer solo .input 2) 100
    discard (Experiment.compileScan abi 30 job load restore 9 false)
  batch do
    par
    | left.pulse 1·us
    | right.pulse 1·us
    wait 1·us
  let .error "scan needs declared outputs" := batch (atoms.pulse 1·us)
    | throw "scan could alter the live hold"
  let .error "scan failed to restore live state" := batch (do left.high; wait 1·us)
    | throw "unbalanced scan admitted"
  if (Experiment.compileScan abi 30 scan load restore 7 false).isOk then throw "result aliases stop"
  let launch (im : RTMQ.Assembly.Image) (stop : Bool) := do
    let mut u ← advance im (initial 0)
    for (v,j) in table.data.toList.zipIdx do
      u := {u with ext.scratch := u.ext.scratch.set! (scan.first+j) v}
    let some a := receiveData u (u.wallClock+30) 2 1 1 | throw "load command"
    let some b := receiveData a (a.wallClock+10) 1 1 0 | throw "start"
    advance im b stop
  let messages (u : NodeState MasterExt) := u.ext.sent.reverse.filterMap fun (_,f) =>
    if f[2] == 9 then some (f[1],f[0]) else none
  let foreign ← Experiment.compileScan abi 31 scan load restore 9 false
  if (foreign.link driver).isOk then throw "accepted wrong scan host"
  let normal ← (← Experiment.compileScan abi 30 scan load restore 9 false).link driver
  let done ← launch normal.image false
  let stopped ← launch normal.image true
  unless messages done == [(42,1),(42,2),(42,3)] && messages stopped == [(42,1),(42,2)] do
    throw "cooperative polling"
  let update ← (← Experiment.compileScan abi 30 scan load restore 9 true).link driver
  let held ← launch update.image false
  unless messages held == [(42,1)] && held.ext.board.ttl == 1024 && held.ext.scratch[6] == 0 do
    throw "lost atoms during request"
  let next ← inst.bind {session := key,run := 42,epoch := 2,count := 1} [("width",.duration 2·us)]
  let [(_,_,[w,d])] := next.vectors | throw "unexpected slot"
  if (Experiment.release scan update key next held).isOk then throw "stale row"
  let some staged := receiveData held (held.wallClock+20)
    (BitVec.ofNat 20 ((scan.first+scan.stride)/2)) w d | throw "row write"
  if (Experiment.release scan update key next {staged with pc := staged.pc+1}).isOk then
    throw "wrong request PC"
  if (Experiment.release scan update key next {staged with stk := 0}).isOk then
    throw "wrong slot base"
  if (Experiment.release scan update ⟨37,10⟩ next staged).isOk then throw "mixed session"
  for dirty in [{staged with excEnable := 2}, {staged with excFlags := 2}] do
    if (Experiment.release scan update key next dirty).isOk then throw "EXC at ParameterRequest"
  let second ← advance update.image (← Experiment.release scan update key next staged)
  let e :: f :: _ := second.ext.board.trace.filter (·.mask == 256) | throw "missing updated gate"
  unless e.cycle - f.cycle == 500 && second.ext.board.ttl == 1024 do throw "update timing"
  let some silent := receiveData second (second.wallClock+20) 7 1 1 | throw "silent stop"
  unless silent.holdAt.isSome do throw "stop interrupted request"
  let some third := table.rows[2]? | throw "missing release row"
  let exit ← advance update.image (← Experiment.release scan update key third silent)
  unless messages exit == [(42,1),(42,2)] do throw "stop silently restarted"
  for u in [done,stopped,exit] do
    allLow.auditAt 0 u
    unless u.ext.scratch[6] == 1 && u.ext.scratch[13] == 1 && u.stk == 0 do
      throw "unverified completion"

/-- Production witnesses for Host.width_inline and Invoke.width_linked.
Host adds two launch cycles, two shutdown cycles and a final HOLD arm tick. -/
private def singleService : Except String Unit := do
  let domain : Field := ⟨"width",.duration 400·ns,.duration 2·us⟩
  let s ← Schema.create [domain]
  let w ← Source.Expr.parameter {schema := s} "width" .duration
  let pulse : Source.MasterPulse solo := ⟨`Lab.gate,0,rfl,8,10,100,124⟩
  let p : Source.Builder solo {schema := s} Unit := do
    wait 1·us
    pulse.callFor domain w
    wait 1·us
  let addr : AddressMap solo := ⟨fun _ => ⟨0,0⟩,by decide⟩
  let build (lower : Duration) (overhead : Nat) : Except String Unit := do
    let range : Field := ⟨"width",.duration lower,.duration 2·us⟩
    let schema ← Schema.create [range]
    let v ← Source.Expr.parameter {schema := schema} "width" .duration
    let code : Source.Builder solo {schema := schema} Unit := do
      wait 1·us
      Source.MasterPulse.callFor {pulse with completion := pulse.width+overhead} range v
      wait 1·us
    discard (compileTemplate key.installation bus addr code)
  let .error "board 0: invalid pulse identity or calibration" := build 400·ns 20
    | throw "short overhead passed CALL placement"
  let .error "board 0: unsupported transfer calibration" := build 400·ns 32
    | throw "long overhead passed CALL placement"
  let .error msg := build ⟨10⟩ 24 | throw "9-tick dynamic TIM residual accepted"
  unless msg.contains "TIM residual [9," do throw msg
  build ⟨11⟩ 21
  build ⟨11⟩ 31
  let (_,inst) ← compileTemplate key.installation bus addr p
  let (_,host) ← Pipeline.RTMQ.Host.compileTemplate bus p s.lowerBinding
  let image ← inst.image 0
  let rt ← Replay.install inst key allLow initial
  let (next,result) := Replay.submit rt (ticket 1 1) [("width",.duration ⟨173⟩)]
  let (shot,#[#[obs]]) ← result | throw "missing width service"
  let words := (host.bind shot.binding).materialize.boards[0].2.data
  let inlineRun ← ImageReplay.replay .master words {initial 0 with rsm := 4} words.size
  unless image.plan.imports.size == 1 && image.plan.service.size == 3 &&
      (next.fleet 0).pc == 2 && obs.events == #[⟨250,.ttl 256⟩,⟨423,.ttl 0⟩] &&
      shot.duration.cycles == 673 && obs.elapsed == 673 &&
      inlineRun.events == #[⟨252,.ttl 256⟩,⟨425,.ttl 0⟩] && inlineRun.parkedAt == 673+2+2+1 do
    throw s!"single service drift {repr obs} {repr inlineRun.events} {inlineRun.parkedAt}"

private def syscall : Except String Unit := do
  let s ← Schema.create [⟨"width",.duration 400·ns,.duration 2·us⟩]
  let (schedule,c) ← widthProgram s
  let addr : AddressMap solo := ⟨fun _ => ⟨0,0⟩,by decide⟩
  let im ← compileDomain (r := solo) key.installation (.single 0) addr schedule
  let image ← im.image 0
  unless image.plan.service.size == 3 && image.arms.size == 1 do throw "missing variable CALL"
  let table : Source.Buffer solo .input 12 := ⟨0,1⟩
  let scan ← LocalScan.compile im table 100
  let argsOf (w : Duration) := [("width",Template.Value.duration w)]
  let widths := #[400·ns,800·ns,2·us]
  let rows := widths.map argsOf
  let bound ← scan.bind key 42 rows
  checkpoints scan bound
  let localRun ← scan.replay bound key (allLow.board 0) (initial 0)
  let other ← scan.bind key 43 rows.reverse
  let second ← scan.replay other key (allLow.board 0) (initial 0)
  if (scan.bind key 42 (rows.set! 2 (argsOf 3·us))).isOk ||
      (scan.bind key 42 rows.pop).isOk || (scan.replay bound ⟨37,10⟩ {} (initial 0)).isOk ||
      (LocalScan.compile im table 8191).isOk then throw "invalid scan"
  let mut host ← Pipeline.RTMQ.Host.compile schedule s.lowerBinding
  let mut rt ← Replay.install im key allLow initial
  for (args,n) in rows.toList.zipIdx do
    let some w := widths[n]? | throw "width"
    let (next,result) := Replay.submit rt (ticket (n+1) 1) args
    let (shot,#[#[obs]]) ← result | throw "missing syscall observations"
    let some row := localRun[n]? | throw "missing local result"
    let some rev := second[2-n]? | throw "missing opposite scan"
    unless row.ticket == shot.ticket && row.positions == shot.positions &&
        row.trace.events == obs.events && row.trace.elapsed == obs.elapsed &&
        rev.ticket.run == 43 && rev.ticket.epoch.toNat == 3-n && rev.trace.events == obs.events do throw "scan difference"
    host := (host.bind shot.binding).materialize
    let words := host.boards[0].2.data
    let expected ← ImageReplay.replay .master words {initial 0 with rsm := 4} words.size
    unless obs.events == expected.events && obs.elapsed+2 == expected.parkedAt &&
        shot.positions == [("suffix",⟨0,w+2·us⟩)] && image.words == (← im.image 0).words do
      throw s!"syscall differs at {w.cycles}: {repr obs}"
    rt := next
  let #[(name,id,_)] := image.plan.imports | throw "ordinary prefix became a service"
  unless name == c.profile.symbol && id == c.profile.contractId do throw "lost service ABI"
  let w ← Source.Expr.parameter {schema := s} "width" .duration
  let gate : TtlOut solo := .master 0 rfl 8
  let plain : Source.Builder solo {schema := s} Unit := do
    wait 1·us
    gate.pulseFor w
    wait 1·us
  let normal ← compileDomain (r := solo) key.installation (.single 0) addr (← Source.Builder.prepare plain 0 rfl).2
  unless (← normal.image 0).plan.service.isEmpty do throw "ordinary pulse became a CALL"
  let wrong : Source.Builder solo {schema := s} Unit := do
    wait 1·us
    Source.MasterPulse.callFor {c.profile with origin := 11} c.domain w
    wait 1·us
  if (compileDomain (r := solo) key.installation (.single 0) addr (← Source.Builder.prepare wrong 0 rfl).2).isOk then
    throw "wrong issue accepted"
  let collision : Source.Builder solo {schema := s} Unit := do
    wait 1·us
    c.profile.callFor c.domain w 10
    wait 40·ns
    gate.high
  if (Source.Builder.prepare collision 0 rfl).isOk then throw "unpaid CALL release"
  -- The first call needs 24 ticks outside its width plus 10 to rearm.
  -- The next call owns its transfer before the next visible edge.
  let pair (delay : Nat) : Source.Builder solo {schema := s} Unit := do
    wait 1·us
    c.profile.callFor c.domain w 10
    wait ⟨delay⟩
    c.profile.callFor c.domain w
    wait 1·us
  let .error "CALL release or rearm crosses next deadline" := Source.Builder.prepare (pair 33) 0 rfl
    | throw "admitted a one-tick CALL reentry violation"
  let (_,good) ← Source.Builder.prepare (pair 34) 0 rfl
  let paired ← compileDomain (r := solo) key.installation (.single 0) addr good
  unless (← paired.image 0).plan.imports.size == 2 do throw "lost explicit invocation"
  let mut pairHost ← Pipeline.RTMQ.Host.compile good s.lowerBinding
  let mut pairRun ← Replay.install paired key allLow initial
  for (args,n) in rows.toList.zipIdx do
    let (next,result) := Replay.submit pairRun (ticket (n+1) 1) args
    let (shot,#[#[obs]]) ← result | throw "missing paired CALL observations"
    pairHost := (pairHost.bind shot.binding).materialize
    let words := pairHost.boards[0].2.data
    let ref ← ImageReplay.replay .master words {initial 0 with rsm := 4} words.size
    unless obs.events.size == 4 && obs.events == ref.events && obs.elapsed+2 == ref.parkedAt do
      throw "paired CALL reentry shifted an edge or the drain"
    pairRun := next
  let prog : Source.Builder Host.rack {schema := s} Unit := wait 1·us
  let sparse ← compileDomain (r := Host.rack) key.installation (.single 0) addresses
    (← Source.Builder.prepare prog 0 rfl).2
  let inactive : TtlOut Host.rack := .rwg 1 .full rfl 0
  let wrong : Source.Builder Host.rack {schema := s} Unit := inactive.high
  let attempt := compileDomain (r := Host.rack) key.installation (.single 0) addresses (← Source.Builder.prepare wrong 0 rfl).2
  let .error "inactive Onboard target" := attempt | throw "accepted work on an inactive board"
  let u ← Replay.install sparse key idle entry
  let (v,res) := Replay.submit u (ticket 1 1) [("width",.duration 1·us)]
  let (_,#[#[_]]) ← res | throw "inactive response"
  if (sparse.image 1).isOk || (v.fleet 1).wallClock != 0 then throw "inactive board executed"

private def ramp : Except String Unit := do
  let s ← Host.schema
  let Γ : Source.Scope := {schema := s}
  let f ← Source.Expr.parameter Γ "f" .frequency
  let a ← Source.Expr.parameter Γ "a" .amplitude
  let dt ← Source.Expr.parameter Γ "width" .duration
  let rf : RfChan Host.rack := .onPort 1 .full 0
  let pin : TtlOut Host.rack := .master 0 rfl 8
  let p : Source.Builder Host.rack Γ Unit := do
    wait 1·us
    rf.set 10·MHz 0.25·FS
    wait 1·us
    rf.rampFor f a dt
    Source.Builder.stamp "end"
    pin.pulse 1·us
    rf.set 0·MHz 0·FS
    wait 1·us
  let (_,schedule) ← Source.Builder.prepare p 0 rfl
  let im ← compile key.installation Host.fabric addresses schedule
  let mut rt ← Replay.install im key idle entry
  let mut host ← Pipeline.RTMQ.Host.compile schedule (← s.bind (Host.args 3·us 1·us 0·MHz 0·FS))
  for ((w,freq,amp),j) in [(3·us,0·MHz,0·FS),(8·us,60·MHz,0.5·FS),
      (4·us,9·MHz,0.2·FS),(5·us,10·MHz,0.25·FS),(3·us,0·MHz,0·FS)].zipIdx do
    let args := Host.args w 1·us freq amp
    let (next,res) := Replay.submit rt (ticket (j+1) 1) args
    let (shot,traces) ← res
    rt := next
    unless shot.positions == [("end",⟨0,2·us+w⟩)] do throw "lost ramp suffix"
    host := (host.bind shot.binding).materialize
    compareSubmission host traces
  let point : ProgramM Host.rack Unit := do
    wait 1·us
    rf.set 10·MHz 0.25·FS
    wait 1·us
    rf.ramp 9·MHz 0.2·FS 4·us
    pin.pulse 1·us
    rf.set 0·MHz 0·FS
    wait 1·us
  let (_, .island m,_) ← (ProgramM.lower point).runRTProgram
    | throw "missing ramp point"
  comparePoint m (host.bind (← s.bind (Host.args 4·us 1·us 9·MHz 0.2·FS))).materialize
  for width in [0,1] do
    let bad : Source.Builder Host.rack Γ Unit := do
      rf.set 10·MHz 0.25·FS
      wait 1·us
      rf.rampFor f a (.lit ⟨width⟩)
    if (Source.Builder.prepare bad 0 rfl).isOk then throw "invalid ramp duration or range"

private abbrev routed : Rig :=
  ⟨#[⟨.master,0,fun _ => 0⟩,⟨.rwg .f1,0,fun _ => 0⟩,⟨.rwg .f1,0,fun _ => 0⟩]⟩

private def routeOrder (first second : BoardId routed) : Except String Unit := do
  let workers := [first,second]
  let addr : AddressMap routed := ⟨fun i => ⟨0,Fin.ofNat _ (20+i.val)⟩,by decide⟩
  let fab ← SyncFabric.ofRoutes (r := routed) 0 (workers.map fun i => (i,⟨.rtlink,{},0,0,20,0⟩)) 65535 7 16
  let s ← Schema.create [⟨"a",.amplitude 0·FS,.amplitude 0.5·FS⟩,
    ⟨"b",.amplitude 0·FS,.amplitude 0.5·FS⟩]
  let a ← Source.Expr.parameter {schema := s} "a" .amplitude
  let b ← Source.Expr.parameter {schema := s} "b" .amplitude
  let x : RfChan routed := .onPort 1 .f1 0
  let y : RfChan routed := .onPort 2 .f1 0
  let p : Source.Builder routed {schema := s} Unit := do
    wait 1·us
    x.set 1·MHz a
    y.set 1·MHz b
    wait 1·us
    x.set 1·MHz 0·FS
    y.set 1·MHz 0·FS
    wait 1·us
  let inst ← compileDomain key.installation fab addr (← Source.Builder.prepare p 0 rfl).2
  let fleet : Replay.Fleet routed := fun
    | ⟨0,_⟩ => {ext.board := {}}
    | ⟨1,_⟩ | ⟨2,_⟩ => {ext.board.markOwned := 0}
  let inv : IdleInvariant routed := {board := fun _ => {pins := ⟨-1,0⟩}}
  let rt ← Replay.install inst key inv fleet
  let (next,res) := Replay.submit rt (ticket 1 1) [("a",.amplitude 0.125·FS),("b",.amplitude 0.25·FS)]
  let (shot,_) ← res
  let read (i : BoardId routed) (n : Nat) :=
    (List.range n).map fun j => (next.fleet i).tcsMem.getD (32+j) 0
  let frames := (next.fleet 0).ext.sent.reverse.filter (fun f => f.2[2] == 0x400000)
  -- Compute the wire layout independently of header, members, distribution and receipt code.
  let inputs (i : BoardId routed) : List Word := [if i == 1 then 0x10000 else 0x20000,0x11000000]
  let block (i : BoardId routed) := inputs i ++ [2,37,9,42,1,0,1,0,BitVec.ofNat 32 i.val,2]
  let master : List Word := [2,37,9,42,1,0,1,0,0,0]
  let expected := master ++ block first ++ block second
  unless shot.vectors == [(0,[],[]),(first.val,inputs first,inputs first),
      (second.val,inputs second,inputs second)] && read 0 34 == expected do
    throw "wrong Master projections at offsets 0, 10 and 22"
  let packets (i : BoardId routed) : List Frame := (block i).zipIdx.map fun (v,j) =>
    let reg := BitVec.ofNat 8 (32+j)
    (#v[encode (.ghi reg (v.extractLsb' 20 12)),encode (.glo reg (v.extractLsb' 0 20)),
      0x400000,BitVec.ofNat 32 (20+i.val)] : Frame)
  unless frames.map Prod.snd == (packets first ++ packets second) &&
      read 1 12 == block 1 && read 2 12 == block 2 do
    throw "wrong linked fan-out or receiver TCS readback"

private def broadcastAddress : Except String Unit := do
  let localBus : AddressMap routed := ⟨fun i => ⟨0,Fin.ofNat _ (20+i.val)⟩,by decide⟩
  let splitBus : AddressMap routed :=
    ⟨fun i => ⟨if i == 2 then 1 else 0,Fin.ofNat _ (20+i.val)⟩,by decide⟩
  let p : Source.Builder routed {schema := Schema.empty} Unit := wait 1·us
  let (_,schedule) ← Source.Builder.prepare p 0 rfl
  let install := fun (addr : AddressMap routed) (dst : Fin 65536) => do
    let fab ← SyncFabric.ofRoutes (r := routed) 0 [(1,⟨.rtlink,{},0,0,20,0⟩)] dst 7 16
    compileDomain key.installation fab addr schedule
  for dst in [20,21,22] do
    let .error "aliased broadcast destination" := install localBus dst
      | throw "wrong broadcast rejection"
  discard (install localBus 65535)
  discard (install splitBus 22)

/-- The Host three-epoch fixture with either one shared width or a separate
final operand. External inputs are absolute ticks, independent of the binding. -/
private def synchronized (shared : Bool) : Except String Unit := do
  let s ← Schema.create ([⟨"width", .duration 3·us, .duration 8·us⟩,
    ⟨"delay", .duration 1·us, .duration 2·us⟩] ++
    if shared then [] else [⟨"last", .duration 3·us, .duration 8·us⟩])
  let Γ : Source.Scope := {schema := s}
  let first ← Source.Expr.parameter Γ "width" .duration
  let last ← Source.Expr.parameter Γ (if shared then "width" else "last") .duration
  let delay ← Source.Expr.parameter Γ "delay" .duration
  let gate := {(TtlOut.rwg 1 .full rfl 0 : TtlOut Host.rack) with lead := 12·ns}
  let marker : TtlOut Host.rack := .master 0 rfl 8
  let pin : TrigIn Host.rack := {board := 0, source := .trg1}
  let box := Source.Inbox.mk (0 : BoardId Host.rack) 13
  let p : Source.Builder Host.rack Γ Unit := do
    gate.pulseFor first
    Source.Builder.stamp "first"
    waitTrigger pin
    Source.Builder.waitFor delay
    Source.Builder.stamp "second"
    marker.pulse 1·us
    box.arrived.await
    gate.pulseFor last
    Source.Builder.stamp "third"
  let (_,im) ← compileTemplate key.installation Host.fabric addresses p
  let bad := {Host.fabric with route := fun _ _ => ⟨.rtlink,{steadyBudget := 6},0,0,20,0⟩}
  if (compileTemplate key.installation bad addresses p).isOk ||
      (compileTemplate key.installation {Host.fabric with tag := 13} addresses p).isOk then
    throw "accepted unready worker or aliased tag"
  let original := im.images.map (·.2.words)
  let rt ← Replay.install im key idle entry
  let args (a d z : Duration) := [("width",Template.Value.duration a),("delay",.duration d)] ++
    if shared then [] else [("last",.duration z)]
  let valid := args 3·us 1·us 8·us
  for bad in [[],[.trigger 5000 1],[.trigger 5000 2,.message 10000 13 0 0],
      [.trigger 5000 1,.message 10000 12 0 0],[.trigger 1 1,.message 10000 13 0 0]] do
    if (Replay.submit rt (ticket 1 1) valid (arrivals := fun _ => bad)).2.isOk then
      throw "accepted missing, wrong or early cut input"
  unless (im.bind (ticket 1 1) (args 3·us 1·us 9·us)).isOk == shared do throw "late operand validation"
  let (_,runs) ← (Replay.submit rt (ticket 1 2) valid (arrivals := fun n =>
    [.trigger (5000+15000*n) 1,.message (10000+15000*n) 13 0 0])).2
  unless runs.size == 2 && runs.all (fun batch => batch.all (·.epochs.size == 3)) do
    throw "cut advanced repeat serial"
  for (w,d,final,t,m) in [(3·us,1·us,8·us,5000,10000),(6·us,2·us,4·us,8000,15000)] do
    let z := if shared then w else final
    let (done,result) := Replay.submit rt (ticket 1 1) (args w d z)
      (arrivals := fun _ => [.trigger t 1,.message m 13 9 8])
    let (shot,#[#[leader,worker]]) ← result | throw "missing three-epoch traces"
    unless shot.positions == [("first",⟨0,w⟩),("second",⟨1,d⟩),("third",⟨2,z⟩)] &&
        done.phase == .idle 1 && leader.wakes.length == 3 && im.images.map (·.2.words) == original do
      throw "wrong clocks, wakes or installation"
    let (_,host) ← Pipeline.RTMQ.Host.compileTemplate Host.fabric p shot.binding
    let .sync a _ (.sync b _ (.last c)) := host.timing | throw "Host cut mismatch"
    for trace in [leader,worker] do
      unless trace.epochs.toList.map (·.elapsed) == [a,b,c].map (·.duration.value.cycles.toNat) do
        throw "Host and Onboard local durations differ"
    let point : ProgramM Host.rack Unit := do
      gate.pulse w
      waitTrigger pin
      wait d
      marker.pulse 1·us
      box.arrived.await
      gate.pulse z
    let (_,k,env) ← (ProgramM.lower point).runRTProgram (master := some 0)
    let ref ← compileRTProgram Host.fabric env k 0
    let actualM := (done.fleet 0).ext.board
    let actualW := (done.fleet 1).ext.board
    for (xs,ys) in [(host.boards[0].2.data,host.boards[1].2.data),((ref 0).2,(ref 1).2)] do
      let (u,v,_) ← Host.replayBoards xs ys 2 t m
      -- Initial launch differs. The two subsequent origins use the same absolute arrivals.
      let adjust (e : ObsEvent) := if e.cycle < t then {e with cycle := e.cycle+worker.start-2} else e
      unless u.ext.board.trace == actualM.trace && v.ext.board.trace.map adjust == actualW.trace &&
          u.ext.board.ttl == actualM.ttl && v.ext.board.ttl == actualW.ttl &&
          v.ext.board.pdm == actualW.pdm && u.ext.sent.reverse.take 2 == leader.wakes.drop 1 do
        throw "cross-epoch commits or final levels differ"

private def cutCalls : Except String Unit := do
  let s ← Schema.create [⟨"width",.duration 400·ns,.duration 2·us⟩]
  let w ← Source.Expr.parameter {schema := s} "width" .duration
  let leaf : Source.MasterPulse solo := ⟨`Lab.gate,0,rfl,8,10,100,124⟩
  let pulse : Source.Builder solo {schema := s} Unit := do
    wait 1·us
    leaf.callFor ⟨"width",.duration 400·ns,.duration 2·us⟩ w
    wait 1·us
  let p := do pulse; waitTrigger {board := 0, source := .trg1}; pulse
  let (_,im) ← compileTemplate key.installation bus ⟨fun _ => ⟨0,0⟩,by decide⟩ p
  let rt ← Replay.install im key allLow initial
  let (_,#[#[t]]) ← (Replay.submit rt (ticket 1 1) [("width",.duration 1·us)]
    (arrivals := fun _ => [.trigger 5000 1])).2 | throw "singleton cut with CALL"
  let #[a,b] := t.epochs | throw "missing CALL"
  unless a.events == b.events && a.events.size == 2 && t.wakes.isEmpty do throw "relocated leaf"

private def cutRF : Except String Unit := do
  let ch : RfChan Host.rack := .onPort 1 .full 0
  let other : RfChan Host.rack := .onPort 1 .full 1
  let p : Source.Builder Host.rack {schema := Schema.empty} Unit := do
    other.on
    wait 1·us
    ch.set 10·MHz 0.25·FS
    wait 1·us
    waitTrigger {board := 0, source := .trg1}
    ch.on
    wait 1·us
    ch.update {}
    wait 1·us
    ch.set 0·MHz 0·FS
    wait 1·us
    ch.off
    wait 1·us
    other.off
    wait 1·us
  let (_,im) ← compileTemplate key.installation Host.fabric addresses p
  let rt ← Replay.install im key idle entry
  let (_,#[#[_,w]]) ← (Replay.submit rt (ticket 1 1) []
    (arrivals := fun _ => [.trigger 5000 1])).2 | throw "missing RF cut"
  let #[_,b] := w.epochs | throw "RF boundaries"
  let masks := b.events.toList.filterMap fun e => match e.output with
    | .pdm v => some v
    | _ => none
  let captures := b.events.filter fun e => e.output matches .capture ..
  unless masks == [0x1100,0x1101,0x1111] && captures.size == 1 do
    throw s!"lost sibling gate or tone at cut {masks} {captures.size}"

private abbrev calibrated : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.rwg .full,0,fun _ => 0⟩]⟩

private def aligned (transit : Nat) : Except String Unit := do
  let route : BarrierRoute := ⟨.rtlink,{},0,0,transit,0⟩
  let fab : BroadcastPlan calibrated := ⟨0,rfl,fun _ _ => route,65535,7,16⟩
  let pin : TrigIn calibrated := {board := 0,source := .trg1}
  let marker : TtlOut calibrated := .master 0 rfl 8
  let gate : TtlOut calibrated := .rwg 1 .full rfl 0
  let pair {Γ : Source.Scope} : Source.Builder calibrated Γ Unit := do
    let delayed : Source.Builder calibrated Γ Unit := do
      wait 1·us
      gate.pulse 1·us
    par
    | marker.pulse 1·us
    | delayed
  let idle : IdleInvariant calibrated := {board := fun _ => {pins := ⟨-1,0⟩}}
  let fleet : Replay.Fleet calibrated := fun
    | ⟨0,_⟩ => {ext.board := {}}
    | ⟨1,_⟩ => {ext.board.markOwned := 0}
  let addr : AddressMap calibrated := ⟨fun i => ⟨0,if i.val == 0 then 0 else 2⟩,by decide⟩
  let check (t d : Nat) (xs ys : List ObsEvent) : Except String Unit := do
    unless xs.reverse.map (·.cycle) == [t+d,t+d+250] &&
        ys.reverse.map (·.cycle) == [t+d+250,t+d+500] do
      throw s!"bad edge-relative timing {d} {(xs.reverse.map (·.cycle))} {(ys.reverse.map (·.cycle))}"
  let replay (t d : Nat) (xs ys : Array Word) : Except String Unit := do
    let (m,w,_) ← Host.replayBoards xs ys 1 t (route := route)
    unless m.ext.sent.reverse.head?.map Prod.fst == some (t+11) do throw "changed release broadcast"
    check t d m.ext.board.trace w.ext.board.trace
  let b ← Schema.empty.bind []
  let asap : Source.Builder calibrated {schema := Schema.empty} Unit := do
    waitTrigger pin
    wait 1·us
    pair
  let (_,plain) ← Pipeline.RTMQ.Host.compileTemplate fab asap b
  replay 5000 (transit+262) plain.boards[0].2.data plain.boards[1].2.data
  let fixed (d : Duration) : Source.Builder calibrated {schema := Schema.empty} Unit := do
    waitTrigger pin (startAfter := d)
    wait 0
    pair
  let point (d : Duration) : ProgramM calibrated Unit := do
    waitTrigger pin (startAfter := d)
    pair
  let earliest := transit + 12
  let reject (d : Duration) : Except String Unit := do
    if (compileSeqLinked fab (point d)).isOk ||
        (Pipeline.RTMQ.Host.compileTemplate fab (fixed d) b).isOk ||
        (compileTemplate key.installation fab addr (fixed d)).isOk then throw "accepted early trigger"
  reject 0
  reject ⟨earliest-1⟩
  let bound : Duration := ⟨earliest⟩
  let ref := (← compileSeqLinked fab (point bound)).imagesAt 0
  replay 5000 earliest (ref 0) (ref 1)
  let (_,exact) ← Pipeline.RTMQ.Host.compileTemplate fab (fixed bound) b
  replay 5000 earliest exact.boards[0].2.data exact.boards[1].2.data
  let (_,first) ← compileTemplate key.installation fab addr (fixed bound)
  let rt ← Replay.install first key idle fleet
  let (done,result) := Replay.submit rt (ticket 1 1) [] (arrivals := fun _ => [.trigger 5000 1])
  discard result
  check 5000 earliest (done.fleet 0).ext.board.trace (done.fleet 1).ext.board.trace
  let dynamic (s : Schema) : Except String (Source.Builder calibrated {schema := s} Unit) := do
    let offset ← Source.Expr.parameter {schema := s} "delay" .duration
    return do
      waitTriggerFor pin offset
      Source.Builder.stamp "origin"
      pair
  let args (d : Duration) := [("delay",Template.Value.duration d)]
  let bad ← Schema.create [⟨"delay",.duration ⟨earliest-1⟩,.duration 2·us⟩]
  let unsafeStart ← dynamic bad
  if (Pipeline.RTMQ.Host.compileTemplate fab unsafeStart (← bad.bind (args 1·us))).isOk ||
      (compileTemplate key.installation fab addr unsafeStart).isOk then throw "checked just one binding"
  let s ← Schema.create [⟨"delay",.duration 1·us,.duration 2·us⟩]
  let p ← dynamic s
  let (_,host) ← Pipeline.RTMQ.Host.compileTemplate fab p (← s.bind (args 1·us))
  let (_,image) ← compileTemplate key.installation fab addr p
  let installed ← Replay.install image key idle fleet
  for missing in [[],[.trigger 5000 2],[.trigger 5000 1 1]] do
    if (Replay.submit installed (ticket 1 1) (args 1·us) (arrivals := fun _ => missing)).2.isOk then
      throw "missing, wrong or miscalibrated event"
  for (d,t) in [(1·us,5000),(1.5·us,8200)] do
    let n := d.cycles.toNat
    let linked := (← compileSeqLinked fab (point d)).imagesAt 0
    replay t n (linked 0) (linked 1)
    let updated := (host.bind (← s.bind (args d))).materialize
    replay t n updated.boards[0].2.data updated.boards[1].2.data
    let (endState,runs) := Replay.submit installed (ticket 1 1) (args d)
      (arrivals := fun _ => [.trigger t 1])
    let (shot,_) ← runs
    unless shot.positions == [("origin",⟨1,0⟩)] do throw "changed logical origin"
    check t n (endState.fleet 0).ext.board.trace (endState.fleet 1).ext.board.trace

/-- Master skew/output 1/2, receiver 4/3, three extra ticks of channel lead.
The observed CSR writes plus physical path delay recover the same edge. -/
private def skewedTrigger : Except String Unit := do
  let gate := {(TtlOut.rwg 1 .full rfl 0 : TtlOut Host.rack) with lead := 12·ns}
  let marker : TtlOut Host.rack := .master 0 rfl 8
  let pin : TrigIn Host.rack := {board := 0,source := .trg1,release := some 5}
  let route : BarrierRoute := ⟨.rtlink,{},0,0,20,7⟩
  let fab := {Host.fabric with route := fun _ _ => route}
  let p {Γ : Source.Scope} (wire : TrigIn Host.rack) : Source.Builder Host.rack Γ Unit := do
    waitTrigger wire (startAfter := 1·us)
    par
    | marker.pulse 1·us
    | gate.pulse 1·us
  let prog := fun w => p (Γ := {schema := Schema.empty}) w
  let b ← Schema.empty.bind []
  for invalid in [{pin with release := none},{pin with source := .gpio 0}] do
    if (compileSeqLinked fab (p invalid)).isOk ||
        (Pipeline.RTMQ.Host.compileTemplate fab (prog invalid) b).isOk ||
        (compileTemplate key.installation fab addresses (prog invalid)).isOk then
      throw "missing edge evidence"
  let check (m w : List ObsEvent) : Except String Unit := do
    unless m.reverse.map (·.cycle+2) == [5250,5500] && w.reverse.map (·.cycle+6) == [5250,5500] do
      throw s!"skewed trigger {m.reverse.map (·.cycle)} {w.reverse.map (·.cycle)}"
  let linked := (← compileSeqLinked fab (p pin)).imagesAt 0
  let (_,host) ← Pipeline.RTMQ.Host.compileTemplate fab (prog pin) b
  for (xs,ys) in [(linked 0,linked 1),(host.boards[0].2.data,host.boards[1].2.data)] do
    let (m,w,_) ← Host.replayBoards xs ys 1 (route := route) (release := 5)
    check m.ext.board.trace w.ext.board.trace
  let (_,image) ← compileTemplate key.installation fab addresses (prog pin)
  let rt ← Replay.install image key idle entry
  let (done,result) := Replay.submit rt (ticket 1 1) [] (arrivals := fun _ => [.trigger 5000 1 5])
  discard result
  check (done.fleet 0).ext.board.trace (done.fleet 1).ext.board.trace

private def triggerPreRoll : Except String Unit := do
  let pin : TrigIn solo := {board := 0,source := .trg1}
  let marker : TtlOut solo := .master 0 rfl 8
  let p {Γ : Source.Scope} (d : Duration) : Source.Builder solo Γ Unit := do
    waitTrigger pin (startAfter := d)
    stage "negative offset" do
      lead 40·ns do marker.pulse 20·ns
  let prog := fun d => p (Γ := {schema := Schema.empty}) d
  let b ← Schema.empty.bind []
  let addr : AddressMap solo := ⟨fun _ => ⟨0,0⟩,by decide⟩
  if (compileSeqLinked bus (p 40·ns)).isOk ||
      (Pipeline.RTMQ.Host.compileTemplate bus (prog 40·ns) b).isOk ||
      (compileTemplate key.installation bus addr (prog 40·ns)).isOk then throw "lost pre-roll"
  let (_,image) ← compileTemplate key.installation bus addr (prog 44·ns)
  let rt ← Replay.install image key allLow initial
  let (done,result) := Replay.submit rt (ticket 1 1) [] (arrivals := fun _ => [.trigger 5000 1])
  discard result
  unless (done.fleet 0).ext.board.trace.reverse.map (·.cycle) == [5001,5006] do
    throw "singleton pre-roll"

def check : Except String Unit := do
  aligned 20
  aligned 40
  skewedTrigger
  triggerPreRoll
  cutCalls
  cutRF
  synchronized true
  synchronized false
  broadcastAddress
  routeOrder 2 1
  routeOrder 1 2
  ramp
  syscall
  singleService
  mixedCorners
  protocol
  transport
  limits
  endpoints
  mixed
  nestedPulse

end Tests.Onboard
