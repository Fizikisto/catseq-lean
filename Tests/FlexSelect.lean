import Tests.Entry.Fixture
import Tests.Flex
import CatSeq.DSL.Buffer
import CatSeq.DSL.RTDef

namespace Tests.FlexSelect
open RTMQ.IR RTMQ.Spec CatSeq CatSeq.Source

private abbrev rack : Rig := ⟨#[⟨.flex Flex.installed,0,fun _ => 0⟩,⟨.master,0,fun _ => 0⟩]⟩
private def pin : TrigIn rack := {board := 0, source := .gpio 0}
private def box : Mailbox.In rack Mailbox.Pair := ⟨⟨0,10⟩⟩
private def out : DA8Out rack := ⟨0,0,rfl⟩
private abbrev Machine := NodeState Flex.Ext

private def worker : ProgramM rack Unit := do
  let gen ← wordVar 0 "generation"
  let plan ← wordVar 0 "plan"
  foreverRT do
    awaitAny gen
      | pin.rising => DA8Out.commitAfter 2·us [(out,.lit 42)]
      | box.arrived => do
        plan.store (← box.read).lo
      | conflict => haltRT

private def run (image : Array Word) (state : Machine) : Except String Machine := do
  let mut s := state
  for _ in [:2000] do
    if s.holdAt.isSome then return s
    let some u := Flex.fetch image s | throw s!"fetch failed at {s.pc} / {s.wallClock} {image[s.pc]!}"
    s := u
  throw "missing Flex hold"

private def initial : Machine := {Tests.Flex.entry with
  ext.node.board.gpio.ttl := 4
  ext.node.board.gpio.extTtlIn := fun t => if t == 5000 || t == 10000 then 1 else 0}

private def replay : Except String Unit := do
  let c ← Tests.installed worker 0
  let resume := run c.image.words
  let some g := c.locals.lookup ⟨0,"generation"⟩ | throw "generation"
  let some p := c.locals.lookup ⟨0,"plan"⟩ | throw "plan"
  let armed ← resume {initial with ext.node.scp := initial.ext.node.scp.set 2 0x80000003}
  let ready (s : Machine) (gen plan : Word) :=
    s.pc == armed.pc && s.rsm == 0x82 && s.holdAt == some (s.wallClock+1) &&
    s.ext.node.scp[1] == 0x8000000a && s.ext.node.scp[2] == 0 &&
    s.ext.node.board.gpio.ttl == 5 && s.ext.node.board.tags.isEmpty &&
    !s.pendingResume && !s.resumeMisaligned && s.stk == 0 &&
    s.tcsMem[g.toNat]! == gen && s.tcsMem[p.toNat]! == plan
  unless ready armed 0 0 && c.mailboxes == [box.slot] && c.contract.mayBlock do
    throw "bad selection entry"
  let some quiet := Flex.receive armed 500 11 1 7 | throw "unrelated deposit failed"
  unless quiet.holdAt == armed.holdAt && quiet.pc == armed.pc do
    throw "wrong tag resumed"
  -- Switch twice without an intervening TTL, then repeat without a new frame.
  let some accept := Flex.receive quiet 1000 10 1 7 | throw "deposit"
  -- Inspect the transient disarmed state before the loop re-arms TGM.
  let mut cursor := accept
  let mut disarmed := false
  for _ in [:2000] do
    if cursor.holdAt.isSome then break
    let some u := Flex.fetch c.image.words cursor | throw "disarm fetch"
    if cursor.ext.node.scp[1] != u.ext.node.scp[1] then
      unless u.ext.node.scp[1] == 0 && u.ext.node.scp[2] == 0 do throw "armed monitor survived"
      disarmed := true
      break
    cursor := u
  unless disarmed do throw "missing disarm"
  let next ← resume accept
  let some replace := Flex.receive next 2000 10 2 9 | throw "replace"
  let selected ← resume replace
  unless ready next 1 7 && ready selected 2 9 && selected.ext.node.board.trace.isEmpty do
    throw "message changed DAC or lost generation"
  let mut s := selected
  for (t,release) in [(5000,0),(10000,3)] do
    let some edge := Flex.gpioArrival s t release | throw "rise"
    s ← resume edge
    unless ready s 2 9 && s.wallClock == t + release + 599 do throw "rearm drift"
  let latches := s.ext.node.board.trace.filterMap fun (t,e) => match e with
    | .latch n v => some (t,n,v.toNat)
    | _ => none
  unless latches == #[(5500,0,42),(10503,0,42)] do throw "dispatch shifted the latch"

  let fault (u : Machine) := do
    let v ← resume u
    unless v.rsm == 0 && v.ext.node.board.gpio.ttl == 4 && v.ext.node.board.trace.isEmpty &&
        v.tcsMem[g.toNat]! == 0 && v.tcsMem[p.toNat]! == 0 do throw "invalid normal dispatch"
  for gen in [0,2,0xffffffff] do
    let some stale := Flex.receive armed 1000 10 gen 9 | throw "invalid generation deposit"
    fault stale
  -- Same-cycle delivery has no defined winner. One serialization faults
  -- before another fetch, the other reaches the explicit conflict arm.
  let some cmd := Flex.receive armed 5000 10 1 8 | throw "message"
  let some both := Flex.gpioArrival cmd 5000 | throw "message first"
  let some earlyEdge := Flex.gpioArrival {armed with holdAt := some 5001, excEnable := 2} 5000
    | throw "early GPIO"
  let some laterEdge := Flex.gpioArrival earlyEdge 10000 | throw "later GPIO"
  unless laterEdge.resumeMisaligned && laterEdge.pendingResume && laterEdge.holdAt == some 5001 do
    throw "later GPIO consumed a strict fault"
  let some strict := Flex.gpioArrival {cmd with excEnable := 2} 5000 | throw "strict GPIO"
  unless strict.excFlags == 2 && strict.resumeMisaligned && (Flex.fetch c.image.words strict).isNone do
    throw "unmodeled EXC dispatch escaped"
  unless both.excFlags == 2 && both.excEnable == 0 do throw "masked GPIO diagnostic lost"
  let some unchanged := stepInstr both (.clo rsmAddr 0x82 .next) | throw "same mask"
  unless unchanged.pendingResume && !unchanged.resumeMisaligned do
    throw "same mask cancelled pending GPIO"
  fault both
  let some rise := Flex.gpioArrival armed 5000 | throw "GPIO"
  let some blocked := Flex.receive rise 5000 10 1 8 | throw "edge first"
  unless blocked.excFlags == 2 && blocked.resumeMisaligned && (Flex.fetch c.image.words blocked).isNone do
    throw "misaligned request escaped"
  fault {rise with ext.node.board.tags := #[(0,2)]}
  fault {rise with ext.node.board.tags := #[(0,1),(1,1)]}
  let dirty ← resume {initial with ext.node.board.tags := #[(1,1)]}
  unless dirty.rsm == 0 && dirty.ext.node.board.tags == #[(1,1)] do throw "stale FIFO discarded"
  let early ← resume {initial with ext.node.scratch := initial.ext.node.scratch.set! 20 1}
  unless early.rsm == 0 && early.ext.node.scratch[20] == 1 do throw "early command ignored"

private def reject : Except String Unit := do
  let listen (a b : EventSource rack) : ProgramM rack Unit := do
    let gen ← wordVar 0 "generation"
    selectEvent gen a b (pure ()) (pure ()) haltRT
  let valid := listen pin.rising box.arrived
  for bad in [listen box.arrived pin.rising, listen pin.rising pin.falling,
      listen pin.rising (.message ⟨1,10⟩), listen pin.rising (.message ⟨0,256⟩),
      listen {pin with flush := true}.rising box.arrived,
      ifRT (.flag (.lit true)) valid (pure ()), forRT 1 valid (some 10·us),
      discard (MonadProgram.par2 valid valid)] do
    if (Tests.installed bad 0).isOk then throw "unsupported selection accepted"
  let input : Buffer rack .input 1 .word := ⟨0,0⟩
  if (Tests.installed valid 0 [] [⟨input.object,.scp 10⟩]).isOk then throw "aliased frame"
  if (Tests.installed worker 1).isOk then throw "nonlocal wait"
  -- Flex does not own a TtlPin. A Master edge in a selection arm
  -- cannot be accepted as a local effect or leak its calibration.
  let remote : ProgramM rack Unit := do
    let gen ← wordVar 0 "generation"
    let ttl : TtlOut rack := .master 1 rfl 8
    selectEvent gen pin.rising box.arrived (do wait 1·us; ttl.high; wait 1·us) (pure ()) haltRT
  match Tests.installed remote 0 with
  | .error msg => unless msg == "remote operation in local dataflow" do throw msg
  | .ok _ => throw "accepted remote TTL in a Flex selection"
  let short : ProgramM rack Unit := wait 4·ns
  let noop : ProgramM rack Unit := pure ()
  for (x,y,z) in [(short,noop,noop),(noop,short,noop),(noop,noop,short)] do
    let bad : ProgramM rack Unit := do
      let gen ← wordVar 0 "generation"
      selectEvent gen pin.rising box.arrived x y z
    let .error "entry deadline missed" := Tests.installed bad 0 | throw "unpaid dispatch"

rtdef step (ch : DA8Out r) := do
  DA8Out.commitAfter 2·us [(ch,.lit 11)]

private def deadlines : Except String Unit := do
  let latch (value : Flex.Code) : ProgramM rack Unit := do
    let pos ← currentPosition
    unless pos == ⟨1,0⟩ do Build.fail "selection did not restart the cursor"
    DA8Out.commitAfter 2·us [(out,.lit value)]
  let program : ProgramM rack Unit := do
    let gen ← wordVar 0 "sequence" 0xffffffff
    callInto (step out) () ()
    awaitAny gen
      | pin.falling => latch 12
      | box.arrived => latch 13
      | conflict => latch 14
  let (_,artifact) ← CatSeq.compile (r := rack) (.single 0) program
  let resume := run artifact.primary
  let armed ← resume {initial with ext.node.scratch := initial.ext.node.scratch.set! 20 0xffffffff}
  unless armed.rsm == 0x82 do throw "lost return drain"
  let some up := Flex.gpioArrival armed 5000 | throw "rise"
  unless up.holdAt.isSome do throw "opposite edge resumed"
  let some down := Flex.gpioArrival up 5001 | throw "fall"
  let some cmd := Flex.receive armed 5001 10 0 7 | throw "wrapped command"
  let some bad := Flex.receive armed 5001 10 1 7 | throw "skipped command"
  let some both := Flex.gpioArrival cmd 5001 | throw "conflict"
  for (wake,value) in [(down,12),(cmd,13),(bad,14),(both,14)] do
    let done ← resume wake
    let edges := done.ext.node.board.trace.filterMap fun (t,e) => match e with
      | .latch _ v => some (t,v.toNat)
      | _ => none
    unless edges.size == 2 && edges.back? == some (5501,value) do
      throw s!"wrong arm or timestamp {edges}"

/-- Select a path before the first edge. The second step of the long
path uses an ordinary edge wait. Both paths return to their own start. -/
private def switchPaths : Except String Unit := do
  let program : ProgramM rack Unit := do
    let gen ← wordVar 0 "generation"
    let mode ← wordVar 0 "mode"
    let listen (act : ProgramM rack Unit) : ProgramM rack Unit := do
      awaitAny gen
        | pin.rising => act
        | box.arrived => do
          mode.store (← box.read).lo
        | conflict => haltRT
    let long : ProgramM rack Unit := do
      callInto (step out) () ()
      pin.rising.await
      DA8Out.commitAfter 2·us [(out,.lit 22)]
    foreverRT do
      ifRT (.nonzero mode) (listen long)
        (listen (DA8Out.commitAfter 2·us [(out,.lit 33)])) .path
  let c ← Tests.installed program 0
  let resume := run c.image.words
  let start ← resume {initial with
    ext.node.board.gpio.extTtlIn := fun t => if [5000,10000,15000].contains t then 1 else 0}
  let some cmd := Flex.receive start 1000 10 1 1 | throw "select long"
  let first ← resume cmd
  let some e := Flex.gpioArrival first 5000 | throw "first edge"
  let mid ← resume e
  let some e := Flex.gpioArrival mid 10000 | throw "second edge"
  let endLong ← resume e
  let some cmd := Flex.receive endLong 12000 10 2 0 | throw "select short"
  let short ← resume cmd
  let some e := Flex.gpioArrival short 15000 | throw "short edge"
  let done ← resume e
  unless start.pc != first.pc && first.pc == endLong.pc && mid.rsm == 0x80 &&
      first.rsm == 0x82 && endLong.rsm == 0x82 && short.pc == start.pc &&
      done.pc == start.pc && done.stk == 0 do throw "wrong branch or step on rearm"
  let latches := done.ext.node.board.trace.filterMap fun (t,e) => match e with
    | .latch _ v => some (t,v.toNat)
    | _ => none
  -- 63 cycles for selection, then 15 cycles for CALL and callee entry.
  unless latches == #[(5578,11),(10500,22),(15500,33)] do throw "wrong selected trajectory"

def check : Except String Unit := replay *> reject *> deadlines *> switchPaths

end Tests.FlexSelect
