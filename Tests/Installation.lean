import Tests.Entry.Fixture
import Tests.Flex
import Pipeline.RTMQ.Installation.Admission
import CatSeq.DSL.Buffer
import CatSeq.DSL.RTDef

namespace Tests.Installation
open RTMQ.IR RTMQ.Spec CatSeq CatSeq.Source CatSeq.Install

private abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.flex Flex.installed,0,fun _ => 0⟩]⟩
private def src : Buffer rack .input 3 := ⟨0,1⟩
private def dst : Buffer rack .mutable 1 := ⟨0,2⟩
private def dac : Buffer rack .constant 1 .dac := ⟨1,1⟩
private def box : Mailbox.In rack Mailbox.Pair := ⟨⟨1,10⟩⟩
private def out : Mailbox.Out rack Mailbox.Pair := ⟨0,box⟩

private def localEntry : ProgramM rack Unit := do
  let x ← src.load 2
  dst.store 0 x
  out.send ⟨x,.lit 3⟩

private def parts (x : Word) : List (Section rack) :=
  [Section.ofBuffer src (.scp 12) #v[1,2,x],Section.ofBuffer dst (.dch 64) #v[5],
    Section.ofBuffer dac (.dch 0) #v[0xabcde]]

private def addresses : AddressMap rack :=
  ⟨fun i => ⟨0,if i == 0 then 42 else 73⟩,by decide⟩

private def nodes : Except String (List (Entry.Compiled rack)) := do
  let ps := (parts 3).map Section.placement
  let controller ← Tests.installed localEntry 0 [(1,73)] ps
  let worker ← Tests.installed box.arrived.await 1 [] ps
  return [controller,worker]

private def artifact : Except String Unit := do
  let ns ← nodes
  let p ← link addresses ns (parts 3)
  let q ← link addresses ns.reverse (parts 3).reverse
  let u ← link addresses ns (parts 9)
  unless p.render.compress == q.render.compress && p.identity == u.identity &&
      inputDigest p.sections != inputDigest u.sections do throw "unstable installation"
  let [a,b,c] := parts 3 | throw "fixture"
  let different ← link addresses ns [a,b,{c with words := #[1]}]
  if different.identity == p.identity then throw "constant missing from identity"
  for invalid in [[a,b],[a,b,c,c],[{a with words := #[0]},b,c],
      [a,b,{c with words := #[0x100000]}],[{a with placement.location := .scp 11},b,c]] do
    if (link addresses ns invalid).isOk then throw "invalid section accepted"
  let [first,last] := ns | throw "nodes"
  let wrong ← AddressMap.check (r := rack) fun i => ⟨0,if i == 0 then 42 else 74⟩
  let split ← AddressMap.check (r := rack) fun i => ⟨i.val,(addresses.resolve i).node⟩
  if (link wrong ns (parts 3)).isOk || (link split ns (parts 3)).isOk then
    throw "mailbox crossed an address boundary"
  let _ ← addresses.routes 0 [1]
  if (addresses.routes 0 [1,1]).isOk || (split.routes 0 [1]).isOk then throw "invalid routes"
  for bad in [[first],[first,first],[last]] do
    if (link addresses bad (parts 3)).isOk then throw "invalid installation topology"
  let trivial : ProgramM rack Unit := do discard (wordVar 0 "x" 12)
  let e ← Tests.installed trivial 0
  let bare ← link addresses [e] []
  let [one] := bare.nodes | throw "code-only image"
  unless e.image.words == one.entry.image.words do throw "code-only drift"

open RTMQ.Controller.Loader

-- A small address still requires an explicit zero high word. Check the
-- wire banks independently of the constructor and the gap arithmetic.
example (dst : Fin 65535) :
    (copyHalf dst 0 4).size = 6 ∧
    (copyHalf dst 0 4)[0]![0] = encode (.clo scpAddr 0 .next) ∧
    (copyHalf dst 0 4)[1]![1] = encode (.chi dcaAddr 0) ∧
    (copyHalf dst 0 4)[1]![0] = encode (.clo dcaAddr 4 .next) ∧
    (copyHalf dst 0 4)[5]![1] = encode (.amk dcdAddr (.reg 1) (.csr scpAddr) .next) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private def initial (p : Package rack) : List (Snapshot rack) :=
  let master := Machine.master {holdAt := some 0, ext.board := {}}
  let flex := Machine.flex {
    holdAt := some 0,
    ext.node.scratch := (Vector.replicate 16384 0).set 510 0xabc,
    ext.node.board :=
      Flex.initial Flex.installed (fun _ => none) (fun _ _ _ _ => 0)}
  p.nodes.map fun n => ⟨n.board,n.entry.image.words,if n.board == 0 then master else flex⟩

private def admission : Except String Unit := do
  let p ← link addresses (← nodes) (parts 99)
  let start := initial p
  let plan := p.plan 7
  let ready ← verifyInstallation p 7 start plan
  let [a,b] := ready.fleet | throw "fleet"
  unless a.machine.scratch[24] == 1 && a.machine.scratch[25] == 2 &&
      a.machine.scratch[26] == 99 && a.machine.scratch[27] == 0 &&
      a.machine.cache.word 16 == 5 && b.machine.cache.word 0 == 0xabcde &&
      ready.generation == 7 do throw "wrong installation data"
  let [x,y] := plan | throw "fixture"
  for bad in [[x], [y,x], [{x with generation := 6},y], [x,{y with installation := "old"}],
      [{x with inputs := "stale"},y], [x,{y with frames := y.frames.pop}],
      [{x with frames := x.frames.set! 0 (deposit 42 12 3 4)},y]] do
    if (verifyInstallation p 7 start bad).isOk then throw "accepted incomplete or stale installation"
  let [s,t] := start | throw "snapshots"
  let .master m := s.machine | throw "master snapshot"
  for dirty in [{m with excEnable := 2}, {m with excFlags := 2}, {m with resumeMisaligned := true}] do
    if (verifyInstallation p 7 [{s with machine := .master dirty},t] plan).isOk then
      throw "accepted dirty EXC installation"
  for bad in [[s], [{s with ich := #[]},t], [{s with machine := .master {ext.board := {}}},t],
      [s,{t with machine := s.machine}]] do
    if (verifyInstallation p 7 bad plan).isOk then throw "accepted wrong ICH, running or missing board"
  let [n,_] := p.nodes | throw "nodes"
  if (replay n s #[] ((parts 99).take 2)).isOk then throw "missing postcondition"

private def standby : RTMQ.Controller.Coordinator 1 := {phase := .standby}

private def updates : Except String Unit := do
  let table : Buffer rack .input 3 := ⟨1,3⟩
  let replacement := Section.ofBuffer table (.dch 8) #v[0xfeedabcd,22,33]
  let sections := (parts 99) ++ [Section.ofBuffer table (.dch 8) #v[4,5,6]]
  let ps := sections.map Section.placement
  let m ← Tests.installed localEntry 0 [(1,73)] ps
  let f ← Tests.installed box.arrived.await 1 [] ps
  let p ← link addresses [m,f] sections
  let r ← verifyInstallation p 7 (initial p) (p.plan 7)
  let req : Update rack := ⟨p.identity,7,inputDigest p.sections,replacement,.direct,32⟩
  for method in [Method.direct,.staged 255] do
    let request := {req with method}
    let (_,d) ← r.prepare standby request
    let result ← r.update standby request d
    let [a,b] := result.fleet | throw "fleet"
    unless result.generation == 8 && result.image.identity == p.identity &&
        b.machine.cache.word 0 == 0xabcde && b.machine.cache.word 2 == 0xfeedabcd &&
        b.machine.scratch[510] == 0xabc && b.machine.cache.word 3 == 22 && b.machine.cache.word 4 == 33 &&
        b.machine.cache.flags == 0 && b.machine.cache.armed.isNone &&
        a.machine.scratch[26] == 99 && a.ich == m.image.words && b.ich == f.image.words do
      throw "data-only update changed unrelated state"
    if (result.update standby request d).isOk then throw "accepted old generation"
    if (r.update standby request {d with frames := d.frames.pop}).isOk then throw "partial update"
    if (r.update (n := 1) {standby with phase := .running ⟨0,1⟩ []} request d).isOk then throw "in-shot update"
  let other := Section.ofBuffer src (.scp 12) #v[7,6,5]
  let change := {req with replacement := other}
  let (_,deposits) ← r.prepare standby change
  let updated ← r.update standby change deposits
  let [a,_] := updated.fleet | throw "updated fleet"
  unless a.machine.scratch[26] == 5 && a.machine.cache.word 16 == 5 do throw "SCP replacement"
  for bad in [{req with method := .staged 256},{req with method := .staged 10},
      {req with maxFrames := 1},{req with previousInputs := "old"},
      {req with replacement := Section.ofBuffer dst (.dch 64) #v[1]},
      {req with replacement := {replacement with placement.location := .dch 12}},
      {req with replacement := {replacement with words := #[1,2,3,4]}}] do
    if (r.prepare standby bad).isOk then throw "invalid patch"

private def trajectory : Buffer rack .input 3 := ⟨1,3⟩
private def result : Buffer rack .mutable 1 := ⟨1,4⟩
private def accepted : Mailbox.In rack Mailbox.Pair := ⟨⟨0,8⟩⟩
private def completed : Mailbox.In rack Mailbox.Pair := ⟨⟨0,9⟩⟩

rtdef consume := do
  let x ← trajectory.load 2
  result.store 0 x
  return x

private def command : ProgramM rack Unit := do
  let token ← src.load 2
  accepted.awaitAfter (out.send ⟨token,.lit 0⟩)
  let receipt ← accepted.read
  dst.store 0 receipt.hi
  completed.arrived.await
  let value ← completed.read
  dst.store 0 value.lo

private def respond : ProgramM rack Unit := do
  let ack : Mailbox.Out rack Mailbox.Pair := ⟨1,accepted⟩
  let reply : Mailbox.Out rack Mailbox.Pair := ⟨1,completed⟩
  let pin : TrigIn rack := {board := 1,source := .gpio 0}
  let stamp ← wordVar 1 "stamp"
  let x ← wordVar 1 "result"
  box.arrived.await
  let msg ← box.read
  ack.send msg
  pin.rising.awaitStamp stamp
  callInto consume () x
  reply.send ⟨msg.hi,← x.read⟩
  wait 1·us

private def untilHold (step : NodeState E → Option (NodeState E)) (s : NodeState E)
    (fuel := 1024) :
    Except String (NodeState E) := do
  let mut u := s
  for _ in [:fuel] do
    if u.holdAt.isSome then return u
    let some v := step u | throw s!"instruction rejected at {u.pc}/{u.wallClock}"
    u := v
  throw "missing hold"

private def step (c : RTMQ.Controller.Coordinator 1) (e : RTMQ.Controller.Input 1) :
    Except String (RTMQ.Controller.Coordinator 1) := do
  let abi : RTMQ.Controller.Protocol := {
    command := 1,args := 2,status := 3,decision := 10,
    state := 4,stopTag := 5,capacity := 1,capacityFits := by decide}
  let some next := c.step abi 1 e | throw "Controller rejected event"
  return next

/-- An independent Flex clock and explicit delivered messages. No coherent
barrier or physical network timing is assumed between the two entries. -/
private def integrated : Except String Unit := do
  let sections := parts 99 ++ [Section.ofBuffer trajectory (.dch 4) #v[11,12,13],
    Section.ofBuffer result (.dch 16) #v[0]]
  let ps := sections.map Section.placement
  let master ← Tests.installed command 0 [(1,73)] ps
  let worker ← Tests.installed respond 1 [(0,42)] ps
  let p ← link addresses [master,worker] sections
  let [a,b] := initial p | throw "initial fleet"
  let .flex raw := b.machine | throw "initial Flex"
  let seed := {raw with ext.node.board.gpio.extTtlIn := fun t => if t ≥ 5000 then 1 else 0}
  let ready ← verifyInstallation p 0 [a,{b with machine := .flex seed}] (p.plan 0)
  let idle ← step {} .initialized
  let replace (r : Ready rack) (x : Section rack) (how : Method) := do
    let req : Update rack := ⟨p.identity,r.generation,inputDigest r.image.sections,x,how,32⟩
    let (_,delivery) ← r.prepare idle req
    r.update idle req delivery
  let first ← replace ready (Section.ofBuffer src (.scp 12) #v[1,2,1]) .direct
  let installed ← replace first (Section.ofBuffer trajectory (.dch 4) #v[81,82,83]) (.staged 20)
  let [m,f] := installed.fleet | throw "installed fleet"
  unless installed.generation == 2 && m.ich == master.image.words && f.ich == worker.image.words do
    throw "wrong image"
  let .master ms := m.machine | throw "Master"
  let .flex fs := f.machine | throw "Flex"
  let c ← step (← step idle (.request ⟨1,0,1,1⟩)) (.poll false)
  if (step c .release).isOk then throw "release before acceptance"
  let some start := resumeAt ms 1000 | throw "Master resume"
  let some listen := resumeAt fs 1000 | throw "Flex resume"
  let runM := fun s => untilHold (fetchStep m.ich) s
  let runF := fun s => untilHold (Flex.fetch f.ich) s
  let m1 ← runM start
  let f1 ← runF listen
  let [(_,msg)] := m1.ext.sent | throw "missing command"
  unless msg == deposit 73 10 1 0 do throw "stale command"
  let some silent := Flex.receive f1 1900 11 9 9 | throw "wrong tag"
  unless silent.holdAt.isSome do throw "wrong Flex wake"
  let some begin := Flex.receive silent 2000 (msg[2].truncate 20) msg[1] msg[0] | throw "decision"
  let f2 ← runF begin
  let [(_,ack)] := f2.ext.node.sent | throw "missing acceptance"
  unless ack == deposit 42 8 1 0 do throw "incorrect acceptance"
  let some resume := receiveData m1 3000 (ack[2].truncate 20) ack[1] ack[0] | throw "acceptance"
  let m2 ← runM resume
  unless m2.ext.cache.word 16 == 1 do throw "lost token"
  let active ← step (← step c (.accepted 0)) .release
  let some quiet := Flex.gpioArrival f2 4900 | throw "quiet GPIO"
  unless quiet.holdAt.isSome do throw "premature trigger"
  let some triggered := Flex.gpioArrival quiet 5000 3 | throw "GPIO trigger"
  let done ← runF triggered
  let some stamp := worker.locals.lookup ⟨1,"stamp"⟩ | throw "timestamp local"
  unless done.tcsMem[stamp.toNat]! == 5000 && done.ext.node.board.tags.isEmpty &&
      done.wallClock == 5255 && done.ext.node.cache.word 4 == 83 do
    throw s!"timestamp, return or consumption at {done.wallClock}"
  let [(_,reply),_] := done.ext.node.sent | throw "no completion"
  unless reply == deposit 42 9 1 83 do throw "wrong completion"
  let some final := receiveData m2 6000 (reply[2].truncate 20) reply[1] reply[0] | throw "completion"
  let exit ← runM final
  unless exit.ext.cache.word 16 == 83 do throw "stale result"
  let collecting ← step active .returned
  if (step collecting (.completed 0 0)).isOk then throw "accepted stale serial"
  let reported ← step (← step collecting (.completed 0 reply[1])) .report
  let next ← step reported (.poll false)
  unless next.phase == .standby && next.session.serial == 1 do throw "missing standby"

-- Synthetic quadrature codes and a third, monotone axis. No field calibration.
private def wave : Vector (BitVec 20) 20 := #v[
  500000,530902,558779,580902,595106,600000,595106,580902,558779,530902,
  500000,469098,441221,419098,404894,400000,404894,419098,441221,469098]

private def axis (id : Nat) : Buffer rack .input 20 .dac := ⟨1,id⟩
private def output (lane : Fin 16) : DA8Out rack := ⟨1,lane,rfl⟩

private def rotate (dt : Duration) : ProgramM rack Unit :=
  (axis 0).forEachIndex (fun i => do
    let x ← (axis 0).loadAt i
    let y ← (axis 1).loadAt i
    let z ← (axis 2).loadAt i
    (output 0).load x
    (output 1).load y
    (output 2).load z) (some dt)

/-- Replay delivered section data and the linked image. SPI completion
updates the input registers. The fixture makes no analog latch claim. -/
private def rotation (location : Memory.Location) (firstOffset : Nat) : Except String Unit := do
  let cosine := Vector.ofFn fun i : Fin 20 => wave[(i.val+5)%20]
  let ramp := Vector.ofFn fun i : Fin 20 => BitVec.ofNat 20 (700000+i.val)
  let sections := [Section.ofBuffer (axis 0) (.dch 0) wave,
    Section.ofBuffer (axis 1) location cosine, Section.ofBuffer (axis 2) (.dch 160) ramp]
  let ps := sections.map Section.placement
  let c ← Tests.installed (rotate 5·us) 1 [] ps
  unless c.locals.isEmpty && c.contract.time == .fixed 25000 do throw "rotation contract"
  let .error "entry deadline missed" := Tests.installed (rotate 1·us) 1 [] ps
    | throw "expected a rejected rotation period"
  let p ← link addresses [c] sections
  let installed ← verifyInstallation p 0 (initial p) (p.plan 0)
  let [f] := installed.fleet | throw "missing trajectory image"
  let .flex fs := f.machine | throw "wrong target"
  let some start := resumeAt fs 1000 | throw "rotation not ready"
  let done ← untilHold (Flex.fetch f.ich) start 26000
  let board := done.ext.node.board
  let launches := board.trace.filterMap fun (t,e) => match e with
    | .launch i w bits => some (t,i,w,bits)
    | _ => none
  let completed := board.trace.filterMap fun (t,e) => match e with
    | .complete i w => some (t,i,w)
    | _ => none
  unless launches.size == 60 && completed.size == 60 && done.stk == 0 &&
      board.spi.all (·.active.isNone) do throw "incomplete trajectory"
  -- Pin observed setup offsets separately from the period and SPI timing laws.
  let first := start.wallClock + firstOffset
  for j in [:20] do
    for lane in [:3] do
      let sample := match lane with
        | 0 => wave[j]!.toNat
        | 1 => wave[(j+5)%20]!.toNat
        | _ => 700000+j
      let frame := BitVec.ofNat 32 (0x10000000 + 256*sample)
      let t := first + 1250*j + 7*lane
      let k := 3*j + lane
      unless launches[k]! == (t,lane,frame,24) && completed[k]! == (t+240,lane,frame) do
        throw s!"rotation point {j}, lane {lane}, launch {launches[k]!}, completion {completed[k]!}"
      if j == 19 && board.spi[lane]!.input.toNat != sample then throw "last input code"
  -- The counted body has 20 periods. Counter setup and the final hold
  -- add four cycles to the machine interval outside the logical cursor.
  unless done.wallClock == start.wallClock + 25000 + 4 do throw "rotation exit drift"

-- One source body, compiled inline and as a returning machine function.
-- The bank-2 strobe is halfway through each period in this fixture.
private def staged (offset : Duration) : Build rack (arguments []) E Unit :=
  (axis 0).forEachIndex (fun i => do
    let x ← (axis 0).loadAt i
    let y ← (axis 1).loadAt i
    let z ← (axis 2).loadAt i
    DA8Out.commitAfter offset [(output 0,x),(output 1,y),(output 2,z)]) (some 50·us)

rtdef rotateGroup (offset : Duration) := do
  staged offset

rtdef stepGroup := do
  DA8Out.commitAfter (2·us) [(output 0,.lit 42),(output 1,.lit 43),(output 2,.lit 44)]

-- Observe both the physical edges and the next armed hold. The next
-- trigger is supplied independently of the machine return time.
private def rearm (ps : List (Memory.Placement rack)) : Except String Unit := do
  let pin : TrigIn rack := {board := 1, source := .gpio 0}
  let step : ProgramM rack Unit := callInto stepGroup () ()
  let rotate : ProgramM rack Unit := callInto (rotateGroup (49·us)) () ()
  let chain : ProgramM rack Unit := do
    pin.rising.await
    step
    pin.rising.await
    rotate
    pin.rising.await
    step
    pin.rising.await
  let loop : ProgramM rack Unit := foreverRT do
    MonadProgram.stage "listen" pin.rising.await
    step
  let cache := (List.range 60).foldl (fun m j => m.insert j (BitVec.ofNat 32 (j+1)))
    ({} : Std.TreeMap Nat Word)
  for repeatStep in [false,true] do
    let c ← Tests.installed (if repeatStep then loop else chain) 1 [] ps
    let rise := [5000,12500,272500]
    let initial := {Tests.Flex.entry with
      ext.node.board.gpio.extTtlIn := fun t => if rise.any (fun e => e ≤ t && t < e+2500) then 1 else 0
      ext.node.cache.words := cache}
    let run := fun s => untilHold (Flex.fetch c.image.words) s 60000
    let armed ← run initial
    unless armed.wallClock == 22 && armed.rsm.getLsbD 7 do throw "first GPIO hold"
    for release in [0,3] do
      let mut s := armed
      for t in rise do
        let some u := Flex.gpioArrival s t release | throw "edge delivery"
        s ← run u
        -- From release, the step exits at 555 and the rotation at 250034.
        -- Loop transfer takes 10 cycles. GPIO rearming takes another 22.
        let ready := if repeatStep then 587 else if t == 12500 then 250056 else 577
        unless s.wallClock == t + release + ready && s.stk == 0 && s.rsm.getLsbD 7 &&
            s.ext.node.board.spi.all (·.active.isNone) do throw s!"late GPIO hold at {s.wallClock}"
      let edges := s.ext.node.board.trace.filterMap fun (t,e) => match e with
        | .latch i v => some (t,i,v.toNat)
        | _ => none
      let point (t x y z : Nat) := [(t+release,0,x),(t+release,1,y),(t+release+2,2,z)]
      let middle := if repeatStep then point 13019 42 43 44 else
        (List.range 20).flatMap fun j => point (12500+21+12250+j*12500) (j+1) (j+21) (j+41)
      unless edges.toList == point 5519 42 43 44 ++ middle ++ point 273019 42 43 44 do
        throw "latch trace drift between islands"
  let short : ProgramM rack Unit := do
    pin.rising.await
    step
    pin.rising.await
    wait 4·ns
  let .error conflict := Tests.installed (step *> step) 1 [] ps | throw "overlapping Flex steps"
  unless conflict.contains "exclusive CALL interval" do throw conflict
  for bad in [short, (do step; wait 4·ns; pin.rising.await),
      (do step; (output 0).load (.lit 0); pin.rising.await),
      (do callInto (rotateGroup (50·us)) () (); wait 4·ns; pin.rising.await)] do
    let .error "entry deadline missed" := Tests.installed bad 1 [] ps
      | throw "cut hid a deadline violation"

private def latchedRotation : Except String Unit := do
  let cosine := Vector.ofFn fun i : Fin 20 => wave[(i.val+5)%20]
  let ramp := Vector.ofFn fun i : Fin 20 => BitVec.ofNat 20 (700000+i.val)
  let sections := [Section.ofBuffer (axis 0) (.dch 0) wave,
    Section.ofBuffer (axis 1) (.dch 80) cosine, Section.ofBuffer (axis 2) (.dch 160) ramp]
  let ps := sections.map Section.placement
  rearm ps
  let over : ProgramM rack Unit := (axis 0).forEachIndex (fun _ => wait 60·us) (some 50·us)
  if (Tests.installed over 1 [] ps).isOk then throw "truncated indexed period"
  let program (useCall : Bool) (offset : Duration) : ProgramM rack Unit :=
    if useCall then callInto (rotateGroup offset) () () else staged offset
  let bad : List (ProgramM rack Unit) := [
    DA8Out.commitAfter (2·us) [(output 0,.lit 1),(output 0,.lit 2)],
    DA8Out.commitAfter (2·us) []]
  for action in bad do
    if (Tests.installed action 1).isOk then throw "invalid latch group"
  let (_,commit) ← (DA8Out.commitAfter (2·us) [(output 0,.lit 3)] : ProgramM rack Unit).run
  let (_,other) ← ((output 0).load (.lit 4) : ProgramM rack Unit).run
  if ((Block.par commit other).schedule (.fixed 0) (.fixed 0)).isOk then
    throw "concurrent staging on a committed lane"
  for useCall in [false,true] do
    for badOffset in [1·us,51·us] do
      if (Tests.installed (program useCall badOffset) 1 [] ps).isOk then
        throw "missing SPI drain or latch release budget"
    if (Tests.installed (program useCall (50·us) *> wait 4·ns) 1 [] ps).isOk then
      throw "unpaid terminal latch tail"
  for (useCall,offset) in [(false,(6250 : Nat)),(true,6250),(false,12500),(true,12500)] do
    let entry ← Tests.installed (program useCall ⟨offset⟩) 1 [] ps
    unless entry.contract.time == .fixed 250000 && entry.image.words.size < 3000 do
      throw "logical period or machine loop changed"
    let package ← link addresses [entry] sections
    let [snapshot] := initial package | throw "expected one target"
    let .flex raw := snapshot.machine | throw "wrong target"
    let seed := {raw with ext.node.board := Tests.Flex.entry.ext.node.board}
    let cou := seed.ext.node.board.cou.set! 2 1
    let init := {seed with ext.node.board.cou := cou}
    let ready ← verifyInstallation package 0 [{snapshot with machine := .flex init}] (package.plan 0)
    let [f] := ready.fleet | throw "missing trajectory image"
    let .flex fs := f.machine | throw "wrong target"
    let some start := resumeAt fs 1000 | throw "not ready"
    -- Two counter setup cycles, plus CALL and frame setup for the callee.
    let origin := start.wallClock + (if useCall then 17 else 2)
    let mut state := start
    let mut visits := 0
    let mut releases := #[]
    for _ in [:50000] do
      if state.holdAt.isSome then break
      if useCall && entry.image.symbols.any (fun (_,pc) => state.pc == pc) then
        visits := visits + 1
      let some next := Flex.fetch f.ich state | throw s!"fetch at {state.pc}/{state.wallClock}"
      let before := state.ext.node.board.cou
      let after := next.ext.node.board.cou
      if before != after then
        for (bank,mask) in [(2,0x80008#32),(3,0x80000#32)] do
          unless after[bank]! &&& ~~~mask == cou[bank]! do throw "unrelated pin changed"
          if before[bank]! &&& mask == 0 && after[bank]! &&& mask == mask then
            releases := releases.push (state.wallClock,bank)
      state := next
    unless state.wallClock == origin + 250000 + (if offset == 12500 then 37 else 0) + (if useCall then 15 else 2) do
      throw s!"CALL or entry exit drift {state.wallClock-origin}"
    let b := state.ext.node.board
    let launches := b.trace.filterMap fun (t,e) => match e with
      | .launch i w n => some (t,i,w,n)
      | _ => none
    let done := b.trace.filterMap fun (t,e) => match e with
      | .complete i w => some (t,i,w)
      | _ => none
    let edges := b.trace.filterMap fun (t,e) => match e with
      | .latch i word => some (t,i,word)
      | _ => none
    unless visits == useCall.toNat && state.holdAt.isSome && state.stk == 0 &&
        launches.size == 60 && done.size == 60 && edges.size == 60 &&
        releases.size == 42 && b.spi.all (·.active.isNone) &&
        (b.spi.extract 3 16).all (fun lane => lane.input == 0 && lane.output == 0) &&
        b.iou == init.ext.node.board.iou &&
        b.cou == ((cou.set! 2 0x80009).set! 3 0x80000) do
      throw s!"bad exit {visits}/{launches.size}/{done.size}/{edges.size}/{releases.size}"
    for j in [:20] do
      let t := origin + 12500*j + offset
      unless releases[2*j+2]! == (t+20,2) && releases[2*j+3]! == (t+22,3) do
        throw s!"release drift {j}: {releases[2*j+2]!} expected {t+20}"
      for lane in [:3] do
        let sample := (#[wave,cosine,ramp])[lane]![j]!
        let frame := BitVec.ofNat 32 (0x10000000 + 256*sample.toNat)
        let k := 3*j+lane
        let sent := launches[k]!.1
        unless launches[k]! == (sent,lane,frame,24) && done[k]! == (sent+240,lane,frame) &&
            sent+240 ≤ t && edges[k]! == (t+(if lane == 2 then 2 else 0),lane,sample) do
          throw s!"bad XYZ sample {j}/{lane} at {edges[k]!}"
        if j == 19 && b.spi[lane]!.output != sample then throw "last output code"

def check : IO Unit := IO.ofExcept (artifact *> admission *> updates *> integrated *>
  rotation (.dch 80) 133 *> rotation (.scp 120) 129 *> latchedRotation)
end Tests.Installation
