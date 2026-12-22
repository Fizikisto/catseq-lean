import RTMQ.Conversion.ScheduleToMachine.Straight
import Tests.Entry.Fixture
import CatSeq.DSL.RTDef

namespace Tests.Entry
open RTMQ.Spec RTMQ.IR CatSeq CatSeq.Source

private abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.master,0,fun _ => 0⟩]⟩
private abbrev Machine := NodeState MasterExt

private def replay (c : CatSeq.Entry.Compiled rack) (s : Machine) (watch : Option Reg := none) :
    Except String (Machine × Array Nat) := do
  let mut samples := #[]
  let mut u := s
  for _ in [:45000] do
    if u.holdAt.isSome then return (u,samples)
    let some next := fetchStep c.image.words u | throw s!"entry fault at {u.pc}"
    if let some r := watch then
      let v := next.tcsMem[r.toNat]!
      if v != u.tcsMem[r.toNat]! then samples := samples.push v.toNat
    u := next
  throw "entry did not pause"

private def run (c : CatSeq.Entry.Compiled rack) (s : Machine := {ext := {board := {}}}) :
    Except String Machine := do return (← replay c s).1

private def value (c : CatSeq.Entry.Compiled rack) (s : Machine) (name : String) : Except String Nat := do
  let some reg := c.locals.lookup ⟨0,name⟩ | throw s!"no local {name}"
  return s.tcsMem[reg.toNat]!.toNat

private def choose (input : Word) (policy : JoinPolicy) : ProgramM rack Unit := do
  let pred ← wordVar 0 "pred" input
  let a ← wordVar 0 "a"
  let b ← wordVar 0 "b"
  a.readClock
  ifRT (.nonzero pred) (wait 3·us) (wait 5·us) policy
  b.readClock

private def counted (n : Nat) (period : Duration) : ProgramM rack Unit := do
  let last ← wordVar 0 "last"
  let prev ← wordVar 0 "prev"
  let total ← wordVar 0 "total"
  forRT n (do
    prev.binary .bor last (.imm 0)
    last.readClock
    total.binary .add total (.imm 1)) (some period)

private def mail : Except String Unit := do
  let inbox : Mailbox.In rack Mailbox.Pair := ⟨⟨0,7⟩⟩
  let out : Mailbox.Out rack Mailbox.Pair := ⟨0,⟨⟨1,13⟩⟩⟩
  let echo : ProgramM rack Unit := do
    inbox.awaitAfter (out.send ⟨.lit 8,.lit 4⟩)
    out.send (← inbox.read)
  let routes : Routes rack := [(1,43)]
  let c ← Tests.installed echo 0 routes
  let parked ← run c
  let [(_,ready)] := parked.ext.sent | throw "missing readiness"
  unless ready == #v[4,8,13,43] && parked.rsm == 2 do throw "wrong readiness"
  let some silent := receiveData parked (parked.wallClock+40) 6 3 4 | throw "silent"
  unless silent.holdAt.isSome do throw "wrong wake"
  let some awake := receiveData silent (silent.wallClock+40) 7 51 52 | throw "wake"
  let some clear := fetchStep c.image.words awake | throw "restore RSM"
  let some replaced := receiveData clear clear.wallClock 7 61 62 | throw "overwrite"
  let done ← run c replaced
  unless done.ext.sent.map Prod.snd == [#v[62,61,13,43],ready] do throw "stale echo"
  let mut u := awake
  for _ in [:c.image.words.size] do
    let some v := fetchStep c.image.words u | throw "interrupted read"
    u := v
    if u.tcsMem.contains 51 then break
  let some middle := receiveData u u.wallClock 7 61 62 | throw "intervening write"
  let torn ← run c middle
  unless torn.ext.sent.map Prod.snd == [#v[62,51,13,43],ready] do throw "false atomicity"
  for bad in [[],[(1,2),(0,2)],[(1,2),(1,3)]] do
    if (Tests.installed echo 0 bad).isOk then throw "unbound or ambiguous route"
  if (Tests.installed echo 1 routes).isOk then throw "remote publisher"
  let short : ProgramM rack Unit := do discard inbox.read; wait 4·ns
  if (Tests.installed short 0).isOk then throw "ignored read latency"

private def mailTiming : Except String Unit := do
  let inbox : Mailbox.In rack Mailbox.Pair := ⟨⟨0,7⟩⟩
  let out : Mailbox.Out rack Mailbox.Pair := ⟨0,⟨⟨1,13⟩⟩⟩
  let routes : Routes rack := [(1,43)]
  let send : ProgramM rack Unit := out.send ⟨.lit 8,.lit 4⟩
  let early ← Tests.installed (do send; wait 5·us) 0 routes
  let late ← Tests.installed (do wait 5·us; send) 0 routes
  let a ← run early
  let b ← run late
  unless a.ext.sent.map Prod.fst == [15] && b.ext.sent.map Prod.fst == [1265] &&
      a.wallClock == 1252 && b.wallClock == 1268 do throw "wrong publication time"
  let ordered : ProgramM rack Unit := do
    wait 5·us
    send
    out.send ⟨.lit 1,.lit 2⟩
    wait 1·us
  let done ← run (← Tests.installed ordered 0 routes)
  let [(t2,w2),(t1,w1)] := done.ext.sent | throw "missing publication"
  unless 1250 ≤ t1 && t1 < t2 && w1 == #v[4,8,13,43] && w2 == #v[2,1,13,43] &&
      done.wallClock == 1502 do throw "same-cursor ordering or accounting"
  let observe : ProgramM rack Unit := do
    wait 5·us
    out.send (← inbox.read)
    wait 1·us
  let c ← Tests.installed observe 0 routes
  let initial : Machine := {ext.board := {}}
  let some seed := receiveData initial 0 7 51 52 | throw "seed"
  let mut s := seed
  for _ in [:c.image.words.size] do
    if s.wallClock ≥ 1250 then break
    let some next := fetchStep c.image.words s | throw "fetch before cursor"
    s := next
  unless s.wallClock == 1250 && s.ext.sent.isEmpty do throw "missing cursor boundary"
  let some updated := receiveData s s.wallClock 7 61 62 | throw "update"
  let final ← run c updated
  unless final.ext.sent.map Prod.snd == [#v[62,61,13,43]] && final.wallClock == 1502 do
    throw "volatile sample moved before cursor"
  for action in [send, discard inbox.read] do
    let .error "entry deadline missed" :=
      Tests.installed (do wait 5·us; action; wait 4·ns) 0 routes
      | throw "mailbox used time before cursor"
  let periodic : ProgramM rack Unit := forRT 2 (do wait 5·us; send) (some 5·us)
  if (Tests.installed periodic 0 routes).isOk then throw "period omitted publication cost"

rtdef delayedWord : Callable rack [("x",.index)] [.index] := fun (x : .index) => do
  wait 2·us
  return x

private def returningCuts : Except String Unit := do
  let box : Inbox rack := ⟨0,7⟩
  let action : ProgramM rack Unit := do
    let src ← wordVar 0 "src" 123
    let dst ← wordVar 0 "dst"
    callInto delayedWord src dst
  let listen : ProgramM rack Unit := box.arrived.await
  let exit ← Tests.installed action 0
  let done ← run exit
  unless done.wallClock == 540 && done.stk == 0 && (← value exit done "dst") == 123 do throw "natural return"
  for next in [listen, box.awaitAfter (pure ())] do
    let program : ProgramM rack Unit := do
      action
      next
      wait 1·us
    let c ← Tests.installed program 0
    let parked ← run c
    unless parked.wallClock == 543 && parked.rsm == 2 && parked.stk == 0 && (← value c parked "dst") == 123 do
      throw "message armed before return"
    let some awake := receiveData parked (parked.wallClock+40) 7 42 51 | throw "message"
    let final ← run c awake
    unless final.wallClock == awake.wallClock + 252 do throw "wake charged to old island"
  let clock : ProgramM rack Unit := do
    let dst ← wordVar 0 "clock"
    action
    dst.readClock
  let fixed : ProgramM rack Unit := do
    let flag ← wordVar 0 "flag" 1
    ifRT (.nonzero flag) action (wait 2·us)
  let nextCall : ProgramM rack Unit := do
    let x ← wordVar 0 "x" 1
    callInto delayedWord x x
    callInto delayedWord x x
  let branch (tail : ProgramM rack Unit) : ProgramM rack Unit := do
    let x ← wordVar 0 "flag" 1
    ifRT (.nonzero x) action (pure ()) .path
    tail
  let path ← Tests.installed (branch listen) 0
  let mark : ProgramM rack Unit := Builder.stamp "tail"
  let marked ← Tests.installed (branch (mark *> listen)) 0
  unless marked.image.words == path.image.words do throw "stamp changed path exit"
  unless (← run path).rsm == 2 do throw "undated join did not rearm"
  let .error overlap := Tests.installed nextCall 0 | throw "overlapping register CALL"
  unless overlap.contains "exclusive CALL interval" do throw overlap
  for bad in [clock, fixed, forRT 2 action (some 2·us), branch (wait 4·ns),
      branch (mark *> wait 4·ns),
      foreverRT action, (do forRT 2 (do listen; action); wait 4·ns),
      (do action; wait 4·ns; listen), (do action; wait 4·ns; haltRT)] do
    match Tests.installed bad 0 with
    | .error "entry deadline missed" => pure ()
    | .error msg => throw s!"unexpected CALL error {msg}"
    | .ok _ => throw "CALL tail crossed a committed deadline"

private def pin8 : TtlOut rack := .master 0 rfl 8
private def pin9 : TtlOut rack := .master 0 rfl 9
rtdef blink8 := do pin8.pulse 1·us
rtdef blink9 := do pin9.pulse 1·us

rtdef anchorOnly := do
  at 2·us do pin8.pulse 1·us
rtdef anchorAcross := do
  stage "service" do
    wait 1·us
    ifRT (.flag (.lit true)) (wait 1·us) (wait 1·us)
    at 3·us do pin8.pulse 1·us

private def clockedSpans : Except String Unit := do
  let inbox : Inbox rack := ⟨0,7⟩
  for callee in [anchorOnly,anchorAcross] do
    let p : ProgramM rack Unit := do
      wait 3·us
      callInto callee () ()
      wait 6·us
    let .error "unsupported entry effect or timing scope" := Tests.installed p 0
      | throw "register service reset an absolute anchor"
  let cut : ProgramM rack Unit := inbox.arrived.await
  let segment : ProgramM rack Unit := do
    wait 1·us
    pin8.pulse 1·us
    wait 1·us
  let clockOnly : ProgramM rack Unit := do
    discard (wordVar 0 "clockOnly" 55)
    segment
  let retained ← Tests.installed clockOnly 0
  unless (← value retained (← run retained) "clockOnly") == 55 do throw "lost cold ABI local"
  let (_,localImage) ← CatSeq.compile (.single (0 : BoardId rack)) clockOnly {routes := [(1,43)]}
  let .control live := localImage.info | throw "resource ABI lost local frame"
  unless (← value live (← run live) "clockOnly") == 55 do throw "resource ABI erased local"
  let p : ProgramM rack Unit := do
    segment
    let flag ← wordVar 0 "ready" 7
    MonadProgram.stage "armed" (cut *> Builder.stamp "empty" *> cut)
    segment
    flag.set 8
  let (_,artifact) ← CatSeq.compile (.single (0 : BoardId rack)) p
  let c ← Tests.installed p 0
  unless artifact.primary == c.image.words do throw "local entry changed during domain placement"
  let paused ← run c
  let edges (s : Machine) := s.ext.board.trace.reverse.map fun e => (e.cycle,e.value.toNat)
  unless edges paused == [(250,256),(500,0)] && paused.rsm == 2 &&
      (← value c paused "ready") == 7 do throw "pre-cut segment"
  let some a := receiveData paused (paused.wallClock+40) 7 0 0 | throw "first resume"
  let next ← run c a
  unless edges next == edges paused && next.rsm == 2 do throw "lost empty epoch"
  let some b := receiveData next (next.wallClock+40) 7 0 0 | throw "second resume"
  let final ← run c b
  unless edges final == edges paused ++ [(b.wallClock+250,256),(b.wallClock+500,0)] &&
      (← value c final "ready") == 8 do throw s!"resumed edges {edges final} at {b.wallClock}"

private def timedBoundaries : Except String Unit := do
  let tick := fun (p : ProgramM rack Unit) => do
    let c ← Tests.installed p 0
    let u ← run c
    unless u.stk == 0 && (← value c u "flag") == 37 do throw "corrupted caller window"
    return (u.ext.board.trace.reverse.map fun e => (e.cycle,e.value.toNat))
  for useCall in [false,true] do
    let span : ProgramM rack Unit := do
      wait 1·us
      if useCall then call blink8 () else pin8.pulse 1·us
      wait 1·us
    let edges ← tick (do
      discard (wordVar 0 "flag" 37)
      forRT 3 span (some 3·us))
    let [(a,256),(b,0),(c,256),(d,0),(e,256),(f,0)] := edges | throw "missing loop edges"
    unless [b-a,c-a,d-c,e-c,f-e] == [250,750,250,750,250] do throw "loop footer drift"
    let arm ← tick (do
      let flag ← wordVar 0 "flag" 37
      ifRT (.nonzero flag) span (wait 3·us) .fixed)
    let [(a,256),(b,0)] := arm | throw "missing conditional edges"
    unless b-a == 250 do throw "arm footer drift"
  let two ← tick (do
    discard (wordVar 0 "flag" 37)
    wait 1·us
    call blink8 ()
    wait 1·us
    call blink9 ()
    wait 1·us)
  unless two == [(250,256),(500,0),(750,512),(1000,0)] do throw "local CALL relocation"
  let late : ProgramM rack Unit := do
    wait 1·us
    lag 2·us do pin8.high
    wait 1·us
  let tail : ProgramM rack Unit := do wait 1·us; call blink8 ()
  for bad in [(do let f ← wordVar 0 "flag" 1; tail; f.readClock),
      (do let f ← wordVar 0 "clock"; late; f.readClock),
      (do let f ← wordVar 0 "flag" 1; ifRT (.nonzero f) tail (pure ()) .path; wait 4·ns),
      foreverRT tail] do
    let .error "entry deadline missed" := Tests.installed bad 0
      | throw "timed tail escaped a deadline"

rtdef registerPulse : Callable rack [("x",.index)] [.index] := fun (x : .index) => do
  pin8.pulse 1·us
  return x

rtdef markedRegister : Callable rack [("x",.index)] [.index] := fun (x : .index) => do
  Builder.stamp "begin"
  pin8.pulse 1·us
  Builder.stamp "end"
  return x

private def stampScopes : Except String Unit := do
  let compare (plain marked : ProgramM rack Unit) := do
    let (_,a) ← CatSeq.compile (.single (0 : BoardId rack)) plain
    let (_,b) ← CatSeq.compile (.single (0 : BoardId rack)) marked
    unless a.primary == b.primary do throw "metadata changed control placement"
  let invoke (c : Callable rack [("x",.index)] [.index]) : ProgramM rack Unit := do
    let x ← wordVar 0 "x" 5
    wait 2·us
    callInto c x x
    wait 1·us
  let arm (s : ProgramM rack Unit) : ProgramM rack Unit := do
    let x ← wordVar 0 "x" 5
    ifRT (.nonzero x) (s *> wait 2·us) (wait 3·us) .fixed
  let loop (s : ProgramM rack Unit) : ProgramM rack Unit := do
    discard (wordVar 0 "x" 5)
    forRT 2 (s *> wait 2·us) (some 2·us)
  compare (invoke registerPulse) (invoke markedRegister)
  compare (arm (pure ())) (arm (Builder.stamp "arm"))
  compare (loop (pure ())) (loop (Builder.stamp "loop"))
  let .error "callable metadata requires a caller position" := markedRegister.project
    | throw "fixed projected ABI dropped caller metadata"

rtdef idWord : Callable rack [("x",.index)] [.index] := fun (x : .index) => do
  return x

rtdef splitWord : Callable rack [("x",.index)] [.index] := fun (x : .index) => do
  let a : TtlOut rack := .master 0 rfl 0
  let b : TtlOut rack := .master 0 rfl 15
  par
  | a.pulse 1·us
  | b.pulse 1·us
  return x

private def splitSequence : ProgramM rack Unit := do
  let x ← wordVar 0 "x" 5
  wait 2·us
  callInto splitWord x x
  wait 1·us
private def compiledSplit := CatSeq.compile (.single (0 : BoardId rack)) splitSequence
private def splitImage := (compiledSplit.toOption.get (by decide +kernel)).2

private def maskRegs (s : NodeState MasterExt) : Option (Nat × Word × Word) := do
  let .amk a (.reg m) v _ ← decode (← splitImage.primary[s.pc]?) | none
  guard (a == ttlAddr)
  return (s.wallClock,← readTcs s.toCoreState m,← RTMQ.Lowering.Straight.sourceValue s v)

private def splitRun (n : Nat) := runImage splitImage.primary n ({ext.board := {}} : NodeState MasterExt)

/-- Force neither layout nor register choice. An actual local control CALL
must issue both disjoint pins together and restore the argument and stack. -/
theorem split_call :
    (match splitImage.info with
    | .control c => c.image.words == splitImage.primary &&
        c.locals.lookup (⟨0,"x"⟩ : Cell rack) == some 32
    | _ => false) = true ∧
    (splitRun 16).bind maskRegs = some (500,0x8001,0x8001) ∧
    (splitRun 22).bind maskRegs = some (750,0x8001,0) ∧
    (splitRun 35).any (fun s =>
      s.pc == 14 && s.stk == 0 && s.tcsMem.getD 32 0 == 5 && s.rsm == 0 &&
      s.wallClock == 1002 && s.holdAt == some 1003 && s.ext.board.trace ==
        [⟨750,ttlAddr,0x8001,0,none⟩,⟨500,ttlAddr,0x8001,0x8001,none⟩]) := by
  decide +kernel

rtdef countedWord : Callable rack [("x",.index)] [.index] := fun (x : .index) => do
  forRT 2 (do wait 1·us; pin8.pulse 1·us; wait 1·us) (some 3·us)
  return x

rtdef wideReturn : Callable rack [("x",.index)] [.index] := fun (x : .index) => do
  let a : TtlOut rack := .master 0 rfl 0
  let b : TtlOut rack := .master 0 rfl 29
  par
  | a.pulse 1·us
  | b.pulse 1·us
  return x

rtdef chooseReturn : Callable rack [("x",.bit)] [.bit] := fun (x : .bit) => do
  Builder.choose (.flag x)
    (do wait 1·us; pin8.high; wait 1·us)
    (do wait 1·us; pin8.low; wait 1·us)
  return x

example : CatSeq.Entry.ttlScratch (.glo 32 0) = false ∧
    CatSeq.Entry.ttlScratch (.ghi 33 0) = false ∧
    CatSeq.Entry.ttlScratch (.clo stkAddr 0 .next) = false := by decide

private def registerBoundaries : Except String Unit := do
  let wide ← Tests.installed (r := rack) (do
    let x ← wordVar 0 "arg" 0x123456
    wait 2·us
    callInto wideReturn x x
    wait 1·us) 0
  let done ← run wide
  unless done.stk == 0 && (← value wide done "arg") == 0x123456 &&
      done.ext.board.trace.reverse.map (fun e => (e.cycle,e.mask,e.value)) ==
      [(500,0x20000001,0x20000001),(750,0x20000001,0)] do throw "wide mask damaged live frame"
  for input in [0,1] do
    let branch ← Tests.installed (r := rack) (do
      let x ← wordVar 0 "test" input
      wait 2·us
      callInto chooseReturn x x
      wait 1·us) 0
    let exit ← run branch
    unless exit.stk == 0 && (← value branch exit "test") == input.toNat &&
        exit.ext.board.trace.map (fun e => (e.cycle,e.value)) == [(750,input <<< 8)] do
      throw "register choice lost timed edge or argument"
  let two (fork : Bool) : ProgramM rack Unit := do
    let x ← wordVar 0 "x" 97
    let y ← wordVar 0 "y"
    lag 2·us do pin9.high
    callInto idWord x y
    let second := callInto idWord y x
    if fork then parAll [second,wait 1·us] else do second; wait 1·us
    pin8.high
    wait 2·us
  for fork in [false,true] do
    let c ← Tests.installed (two fork) 0
    let u ← run c
    let es := u.ext.board.trace.reverse.map fun e => (e.cycle,e.value.toNat)
    unless es == [(250,256),(500,768)] && (← value c u "y") == 97 do
      throw s!"zero launches disturbed lag {es}"
  for policy in [JoinPolicy.path,.fixed] do
    let c ← Tests.installed (r := rack) (do
      let x ← wordVar 0 "x" 1
      let y ← wordVar 0 "y"
      callInto idWord x y
      ifRT (.nonzero y) (do x.set 42; wait 1·us) (wait 1·us) policy
      callInto idWord x y
      whileRT (.nonzero y) (y.set 0)
      callInto idWord x y
      y.readClock) 0
    let u ← run c
    unless (← value c u "x") == 42 && (← value c u "y") > 42 do throw "undated launch"
  let escaped : ProgramM rack Unit := do
    let x ← wordVar 0 "x" 1
    let y ← wordVar 0 "y"
    lag 2·us do pin8.high
    x.set 2
    callInto idWord x y
    y.readClock
  let .error "entry deadline missed" := Tests.installed escaped 0
    | throw "undated work erased a pending timed tail"
  let u ← run (← Tests.installed splitSequence 0)
  unless u.ext.board.trace.reverse.map (fun e => (e.cycle,e.value.toNat)) == [(500,32769),(750,0)] do
    throw "split-mask register CALL drift"
  let counted : ProgramM rack Unit := do
    let x ← wordVar 0 "v" 1
    wait 2·us
    callInto countedWord x x
  let .error "non-uniform loop phase at timed CALL" := Tests.installed counted 0
    | throw "unpaid counter setup"

private def registerCalendar : Except String Unit := do
  let entry (flipped : Bool) : ProgramM rack Unit := do
    let x ← wordVar 0 "x" 97
    let y ← wordVar 0 "y"
    let invoke : ProgramM rack Unit := do wait 2·us; callInto registerPulse x y
    let marks : ProgramM rack Unit := do wait 1·us; pin9.high; wait 3·us; pin9.low
    parAll (if flipped then [marks,invoke] else [invoke,marks])
    wait 1·us
    call blink8 ()
    wait 1·us
  for flip in [false,true] do
    let (_,a) ← CatSeq.compile (.single (0 : BoardId rack)) (entry flip)
    let .control c := a.info | throw "missing register bindings"
    let u ← run c
    let es := u.ext.board.trace.reverse.map fun e => (e.cycle,e.value.toNat)
    unless es == [(250,512),(500,768),(750,512),(1000,0),(1250,256),(1500,0)] &&
        u.stk == 0 && (← value c u "y") == 97 do throw s!"wrong register transfer timing {es}"
  let short : ProgramM rack Unit := do
    let x ← wordVar 0 "x" 9
    wait 32·ns
    callInto registerPulse x x
  let early : ProgramM rack Unit := do
    let x ← wordVar 0 "x" 9
    callInto registerPulse x x
  for p in [short,early] do
    let .error "entry deadline missed" := Tests.installed p 0 | throw "unpaid argument setup"
  let conflict : ProgramM rack Unit := do
    let x ← wordVar 0 "x" 9
    par
    | do wait 1·us; callInto registerPulse x x
    | do wait 1·us; pin9.high
  let .error msg := Tests.installed conflict 0 | throw "overlapping control issue"
  unless msg.contains "exclusive CALL interval" do throw msg

private def scheduledDriver : Except String Unit := do
  let gate : TtlOut rack := .master 0 rfl 0
  let marker : TtlOut rack := .master 0 rfl 1
  let foreignPin : TtlOut rack := .master 1 rfl 0
  let box : Inbox rack := ⟨0,7⟩
  let body : ProgramM rack Unit := do
    let v ← wordVar 0 "counter" 8
    foreverRT do
      box.arrived.await
      callInto delayedWord v v
      wait 1·us
      par
        | gate.pulse 1·us
        | marker.pulse 1·us
      v.binary .add v (.imm 1)
  let mixed : ProgramM rack Unit := do
    let v ← wordVar 0 "mixed" 9
    box.arrived.await
    par
      | callInto delayedWord v v
      | do wait 3·us; gate.pulse 1·us
  let timed ← Tests.installed mixed 0
  let some wake := receiveData (← run timed) 1000 7 42 51 | throw "mixed arm"
  let done ← run timed wake
  let writes := done.ext.board.trace.filter (·.addr == ttlAddr)
  let some lo := writes[0]? | throw "missing scheduled CALL suffix"
  let some hi := writes[1]? | throw "missing scheduled CALL continuation"
  unless hi.cycle == wake.wallClock + 750 && lo.cycle == hi.cycle + 250 &&
      (← value timed done "mixed") == 9 && done.stk == 0 do throw "mixed CALL timing"
  let tooSoon : ProgramM rack Unit := do
    let v ← wordVar 0 "bad"
    par
      | callInto delayedWord v v
      | do wait 1·us; gate.pulse 1·us
  if (Tests.installed tooSoon 0).isOk then throw "edge issued in occupied CALL"
  let driver ← Tests.installed body 0
  let (n,a) ← CatSeq.compile (.single (0 : BoardId rack)) (do body; return 42)
  unless n == 42 && a.primary == driver.image.words do throw "automatic driver drift"
  let domain : SyncFabric rack :=
    .coordinated ⟨0,rfl,[(1,⟨.rtlink,{},0,0,20,0⟩)],65535,7,16,by decide,by decide,by decide⟩
  let .error "local control requires a singleton domain" := CatSeq.compile domain body
    | throw "silently projected local control onto a coordinated rack"
  let mut s ← run driver
  for cycle in [0,1] do
    let some active := receiveData s (s.wallClock+40) 7 42 51 | throw "driver not armed"
    s ← run driver active
    let writes := s.ext.board.trace.filter (·.addr == ttlAddr)
    let some lo := writes[0]? | throw "no falling edge"
    let some hi := writes[1]? | throw "no rising edge"
    unless hi.cycle == active.wallClock + 750 && lo.cycle == hi.cycle + 250 &&
        hi.mask == 3 && hi.value == 3 && lo.mask == 3 && lo.value == 0 &&
        s.stk == 0 && (← value driver s "counter") == 9+cycle do
      throw s!"mixed driver timing {active.wallClock} {hi.cycle} {lo.cycle} {hi.value} {lo.value}"
  for bad in [gate.high, foreignPin.high, (do wait 1·us; gate.high; gate.low),
      (do wait 1·us; gate.pulse 0)] do
    let p : ProgramM rack Unit := do box.arrived.await; bad
    if (Tests.installed p 0).isOk then throw "invalid mixed driver"

/-- Compare physical edges against the Driver origin, including the
first deadline after a mailbox cut. A disabled timer would strand TTL8. -/
private def driverTimer : Except String Unit := do
  let gate : TtlOut rack := .master 0 rfl 8
  let box : Inbox rack := ⟨0,7⟩
  let initial : Machine := {ext.board := {}}
  for width in [1·us,1·ms,10·ms] do
    let pulse : ProgramM rack Unit := do wait 1·us; gate.pulse width; wait 1·us
    -- Independent instruction fetch for the automatic layout. Its startup
    -- occupies two ticks before source zero. The cold Driver starts at zero.
    let (_,auto) ← CatSeq.compile (.single (0 : BoardId rack)) pulse
    let .scheduled .. := auto.info | throw "lost the scheduled comparison"
    unless auto.primary.size ≤ 20 do throw "automatic TIM expansion"
    let mut u := initial
    for _ in [:auto.primary.size] do
      if u.holdAt.isSome then break
      let some next := fetchStep auto.primary u | throw "automatic pulse fetch"
      u := next
    let [fall,rise] := u.ext.board.trace.filter (·.addr == ttlAddr) | throw "automatic pulse edges"
    unless rise.cycle == 252 && rise.value == 256 && fall.value == 0 &&
        fall.cycle == rise.cycle + width.cycles.toNat && u.ext.board.ttl == 0 do
      throw s!"automatic pulse drift {rise.cycle} {fall.cycle}"
    for cut in [false,true] do
      let c ← Tests.installed (if cut then box.arrived.await *> pulse else pulse) 0
      unless c.image.words.size ≤ 20 do throw "Driver expanded a TIM gap"
      let start ← if cut then do
        let armed ← run c
        unless armed.rsm == 2 && armed.ext.deadline.isNone do throw "wrong mailbox mask"
        let some active := receiveData armed 1000 7 0 0 | throw "missing mailbox wake"
        pure active
      else pure initial
      let some first := fetchStep c.image.words start | throw "missing running entry"
      unless first.rsm == 4 && !first.pendingResume do throw "timer wake not exclusive"
      let done ← run c first
      let [lo,hi] := done.ext.board.trace.filter (·.addr == ttlAddr) | throw "TTL8 edges"
      unless hi.cycle == start.wallClock + 250 && hi.value == rise.value && lo.value == fall.value &&
          lo.cycle - hi.cycle == fall.cycle - rise.cycle &&
          lo.cycle == hi.cycle + width.cycles.toNat && done.wallClock == lo.cycle + 252 &&
          done.ext.board.ttl == 0 && done.holdAt.isSome && done.rsm == 0 &&
          done.ext.deadline.isNone && !done.pendingResume && !done.resumeMisaligned do
        throw "Driver pulse deadline, mask or exit drift"
  -- A cold entry cannot silently move an edge to make room for RSM.
  if (Tests.installed (gate.pulse 1·us) 0).isOk then throw "unpaid cold edge"
  -- The first slot establishes RSM. Exercise both sides of the TIM
  -- threshold and the largest legal load without iterating by cycle.
  for n in ([0,1,10,11,2500000,2^32] : List Nat) do
    let c ← Tests.installed (r := rack) (wait ⟨n+1⟩) 0
    let done ← run c
    unless done.wallClock == n+3 && done.ext.deadline.isNone && done.rsm == 0 &&
        done.ext.tim.toNat == (if n < 11 then 0 else n-1) do throw "Driver TIM boundary"
  let .error "driver wait exceeds TIM range" := Tests.installed (r := rack) (wait ⟨2^32+2⟩) 0
    | throw "Driver wrapped timer load"

rtdef twoOutputs : Callable rack [] [.index,.index] := do
  return (Expr.lit (Γ := arguments []) (t := .index) 1, Expr.lit (Γ := arguments []) (t := .index) 2)

private def headerLocals : Except String Unit := do
  let tmp : Cell rack := ⟨0,"test"⟩
  let id : ResultId .word := ⟨0,7⟩
  let program : ProgramM rack Unit := do
    let count ← wordVar 0 "remaining" 2
    let last ← wordVar 0 "last"
    Build.whileDo (.nonzero tmp) (do
      wordOp (.declare tmp 0)
      tmp.binary .bor count (.imm 0)
      wordOp (.capture id tmp)) (do
      last.store (.result id)
      count.binary .sub count (.imm 1))
  let c ← Tests.installed program 0
  let final ← run c
  unless (← value c final "remaining") == 0 && (← value c final "last") == 1 &&
      (c.locals.lookup tmp).isNone do throw "loop preparation lost its bindings or leaked them"

private def versions : Except String Unit := do
  headerLocals
  let x : Cell rack := ⟨0,"x"⟩
  let y : Cell rack := ⟨0,"y"⟩
  let remote : Cell rack := ⟨1,"x"⟩
  let prior : ResultId .word := ⟨0,12⟩
  let foreign : Block rack (arguments []) := .seq (.emit (.device (.sample 0 rfl 7)))
    (.emit (.publish 1 ⟨0,0⟩ (.result ⟨0,7⟩) (.lit 0)))
  let .error "snapshot consumed on a different board" :=
      (Body.mk foreign (results := []) ()).checkDataflow
    | throw "a cross-board consumer read a private snapshot"
  let scope : LocalFlow rack := {reads := {owner := some 0}}
  let s ← scope.word (.declare x 3)
  let entry ← s.word (.capture prior x)
  let flow (body : ProgramM rack Unit) := do
    let (_,block) ← body.run
    let plan ← ControlIR.prepare CatSeq.Entry.needs block
    plan.localReads (checkEntryFlow (0 : BoardId rack)) entry
  let unchanged ← flow (ifRT (.nonzero x) (discard x.read) (pure ()))
  unless unchanged.versions.lookup x == some (some prior.key) do throw "lost invariant cell"
  let write : ProgramM rack Unit := x.set 4
  for body in [forRT 0 (pure ()), forRT 3 (pure ()), write, ifRT (.nonzero x) write (pure ()), forRT 3 write,
      whileRT (.nonzero x) write, callInto delayedWord x x] do
    let out ← flow body
    unless out.versions.lookup x == some none do throw "stale cell equality escaped a write"
    let restored ← out.word (.restore x prior)
    unless restored.versions.lookup x == some (some prior.key) do throw "lost immutable version"
  let localY : ProgramM rack Unit := wordOp (.declare y 0)
  let hidden : Expr (arguments []) .bit := .result ⟨0,22⟩
  let reject (action : ProgramM rack Unit) (expected : String) := do
    let .error reason := flow action | throw s!"expected {expected}"
    unless reason == expected do throw s!"expected {expected}, got {reason}"
  let missing := "undeclared local y"
  let absent := "snapshot has no dominating local definition"
  for bad in [y.set 9, whileRT (.nonzero y) write, x.binary .add x (.cell y),
      callInto delayedWord y x, callInto delayedWord x y,
      (ifRT (.nonzero x) localY localY *> y.set 1), (forRT 4 localY *> y.set 1),
      (parAll [localY,y.set 1]), wordOp (.restore y prior)] do reject bad missing
  reject (remote.set 1) "remote operation in local dataflow"
  reject (wordOp (.declare x 1)) "duplicate local x"
  reject (wordOp (.capture prior x)) "duplicate local definition"
  reject (ifRT (.flag hidden) write write) absent
  reject (wordOp (.restore x ⟨0,99⟩)) absent
  reject (callInto twoOutputs () (x,x)) "aliased result locals"
  reject (Build.whileDo (.nonzero y) localY localY) "duplicate local y"
  reject (Build.whileDo (.nonzero y) localY write *> y.set 9) missing
  let sample : ProgramM rack Unit := wordOp (.capture ⟨0,99⟩ x)
  reject (Build.whileDo (.nonzero x) sample sample) "duplicate local definition"
  reject (Build.whileDo (.nonzero x) sample write *> x.store (.result ⟨0,99⟩)) absent
  let q := delayedWord.requestExpr (Γ := arguments []) (.result ⟨0,99⟩)
  reject q.invoke absent
  let pin : TrigIn rack := {board := 0, source := .gpio 1}
  let box : Inbox rack := ⟨0,5⟩
  let listen (gen : Cell rack) : ProgramM rack Unit :=
    selectEvent gen pin.rising box.arrived (pure ()) (pure ()) (pure ())
  reject (listen y) missing
  let .error "remote selection operand" := entry.selection ⟨pin,true,box,remote⟩
    | throw "accepted remote generation"
  reject (Build.add (.emit (.sync (.edge pin true (some remote))))) "remote timestamp destination"
  reject (wordOp (.restore remote prior)) "remote snapshot restore"
  let message ← entry.selection ⟨pin,true,box,x⟩
  let after ← flow (listen x)
  unless entry.versions.lookup x == some (some prior.key) &&
      message.versions.lookup x == some none && after.versions.lookup x == some none do
    throw "generation equality escaped selection"

-- The consumer only sees the exit selected for its own child.
private def firstExit {source : Block rack (arguments []) (UserOp rack)} {k : ExitDemand}
    (plan : ControlIR.Layout source k) : Option ExitDemand :=
  match plan with
  | .seq exit .. | .choice exit .. => some exit
  | .loop req .. => some req.bodyExit
  | _ => none

private def structured : Except String Unit := do
  let box : Inbox rack := ⟨0,7⟩
  let empty : Block rack (arguments []) (UserOp rack) := .wait (.fixed 0)
  let strict : Block rack (arguments []) (UserOp rack) := .wait (.fixed 1·us)
  let cut : Block rack (arguments []) (UserOp rack) := .emit (.sync (.message box))
  let prepare := ControlIR.prepare (CatSeq.Entry.needs (r := rack)) (Γ := arguments [])
  let .monitor .. := (← prepare (.seq (.emit (.arm box)) (.seq empty cut))).structurePlan
    | throw "missing armed scope"
  for bad in [empty.par (.emit .join), empty.seq (.emit (.arm box)),
      .seq (.emit (.arm ⟨0,8⟩)) (.seq empty cut),
      .seq (.emit (.arm box)) (.seq (.emit .join) cut),
      .seq (.seq (.emit (.arm box)) empty) cut,
      .loop (.counted 0) none empty (.emit .alternate)] do
    if (prepare bad).isOk then throw "malformed source passed control analysis"
  let expect (b : Block rack (arguments []) (UserOp rack)) (want : ExitDemand) := do
    unless firstExit (← prepare b).structurePlan == some want do
      throw "incorrect child deadline"
  expect (.seq empty (.seq (.loop (.counted 0) none empty strict) cut)) .drain
  expect (.seq empty (.seq strict cut)) .deadline
  expect (.seq empty (.seq (.emit (.stamp "metadata")) cut)) .drain
  expect (.seq empty (.seq (.emit (.stamp "metadata")) strict)) .deadline
  expect (.choice .fixed (.gpio 0) empty empty) .deadline
  expect (.choice .path (.gpio 0) empty empty) .drain
  expect (.loop (.counted 1) none empty strict) .drain
  expect (.loop (.counted 1) (some 1·us) empty strict) .deadline
  expect (.loop (.counted 2) none empty strict) .deadline
  let path : UserBlock rack (arguments []) := Block.choice .path (.gpio 0) empty empty
  let .seq _ _ left _ := (← prepare (.seq path strict)).structurePlan
    | throw "lost path join"
  unless firstExit left == some .deadline do throw "path lost its strict continuation"
  let loopCuts (kind : Iteration rack (arguments [])) (want : ExitDemand) := do
    let .loop req .. := (← prepare (.loop kind none empty cut)).structurePlan
      | throw "lost loop"
    unless req.entry == want && req.bodyExit == want do throw "incorrect loop cut"
  loopCuts (.whileTrue (.gpio 0)) .drain
  loopCuts .forever .drain
  let .loop req .. := (← prepare (.loop (.counted 1) (some 2·us) empty strict)).structurePlan
    | throw "lost periodic header"
  unless req.entry == .deadline do throw "periodic entry must meet its deadline"

private def checkEntry : Except String Unit := do
  stampScopes
  structured
  versions
  driverTimer
  clockedSpans
  timedBoundaries
  registerCalendar
  registerBoundaries
  mail
  mailTiming
  returningCuts
  scheduledDriver
  let snapshots : ProgramM rack Unit := do
    let src ← wordVar 0 "source" 37
    let before ← src.read
    src.set 91
    let after ← src.read
    let a ← wordVar 0 "before"
    let b ← wordVar 0 "after"
    a.store before
    b.store after
    wait 1·us
    let input ← Builder.readGpioInput (0 : BoardId rack)
    let sample ← wordVar 0 "sample"
    sample.store input
  let image ← Tests.installed snapshots 0
  let endState ← run image {ext.board := {dio := #v[255,0,0,0], extTtlIn := fun _ => 67}}
  unless (← value image endState "before") == 37 && (← value image endState "after") == 91 &&
      (← value image endState "sample") == 67 do throw "realtime read was re-evaluated"
  let escaped : ProgramM rack Unit := do
    let dst ← wordVar 0 "sink"
    let id : ResultId .word := ⟨0,321⟩
    ifRT (.nonzero dst) (wordOp (.capture id dst)) (pure ()) .path
    dst.store (.result id)
  for invalid in [escaped, (do let d ← wordVar 0 "d"; d.store (.result ⟨0,9⟩)),
      (do let d ← wordVar 0 "d"; wordOp (.capture ⟨1,1⟩ d)),
      (do discard (Builder.readGpioInput (1 : BoardId rack)))] do
    if (Tests.installed invalid 0).isOk then throw "invalid read scope accepted"
  for x in [0,1,2] do
    let fixed ← Tests.installed (choose x .fixed) 0
    let s ← run fixed
    let dt := (← value fixed s "b") - (← value fixed s "a")
    unless fixed.contract.time == .fixed 1250 && dt == 1250 do throw s!"fixed join {dt}"
    let path ← Tests.installed (choose x .path) 0
    let u ← run path
    let dt := (← value path u "b") - (← value path u "a")
    unless path.contract.time == .bounded 1250 && dt == (if x == 0 then 1250 else 750) + 34 do
      throw s!"path {x} elapsed {dt}"
  let c ← Tests.installed (counted 20 50·us) 0
  let some reg := c.locals.lookup ⟨0,"last"⟩ | throw "missing periodic clock"
  let (s,starts) ← replay c {ext := {board := {}}} (some reg)
  let some first := starts[0]? | throw "no periodic starts"
  unless starts == (Array.range 20).map (fun n => first + n * 12500) do
    throw s!"periodic clock drift {starts}"
  unless (← value c s "total") == 20 && (← value c s "last") - (← value c s "prev") == 12500 do
    throw "count or period drift"
  let countdown : ProgramM rack Unit := do
    let n ← wordVar 0 "n" 5
    whileRT (.nonzero n) (n.binary .sub n (.imm 1))
  let w ← Tests.installed countdown 0
  unless (← value w (← run w) "n") == 0 && w.contract.mayBlock do throw "while did not finish"
  let polling : ProgramM rack Unit := do
    let n ← wordVar 0 "polls"
    let flag ← wordVar 0 "again"
    Build.whileDo (.nonzero flag) (do
      n.binary .add n (.imm 1)
      flag.binary .csb n (.imm 4)) (pure ())
  let p ← Tests.installed polling 0
  unless (← value p (← run p) "polls") == 4 do throw "stale loop predicate"
  let inbox : Inbox rack := ⟨0,7⟩
  let ready : ProgramM rack Unit := do
    let state ← wordVar 0 "state"
    inbox.awaitAfter (state.set 1)
    state.set 2
  let installed ← Tests.installed ready 0
  let listening ← run installed
  unless listening.rsm == 2 && (← value installed listening "state") == 1 do
    throw "not armed before waiting"
  let some early := receiveData listening listening.wallClock 7 0 0 | throw "early deposit"
  unless early.resumeMisaligned && early.pendingResume do throw "unmodeled pre-hold wake"
  let some silent := receiveData listening (listening.wallClock + 40) 8 0 0 | throw "silent deposit"
  unless silent.holdAt.isSome do throw "wrong message resumed entry"
  let some active := receiveData silent (silent.wallClock + 40) 7 0 0 | throw "missed command"
  unless (← value installed (← run installed active) "state") == 2 do throw "armed wait"
  let mismatched : ProgramM rack Unit := Build.add (.seq (.emit (.arm inbox))
    (.seq (.wait (.fixed 0)) (.emit (.sync (.message ⟨0,8⟩)))))
  for bad in [mismatched, inbox.awaitAfter inbox.arrived.await,
      inbox.awaitAfter (wait 1·us), (Inbox.mk (1 : BoardId rack) 7).arrived.await,
      (Inbox.mk (0 : BoardId rack) 8192).arrived.await] do
    if (Tests.installed bad 0).isOk then throw "invalid monitor accepted"
  let pending : ProgramM rack Unit := do
    let n ← wordVar 0 "n"
    foreverRT do
      inbox.arrived.await
      n.binary .add n (.imm 1)
  let e ← Tests.installed pending 0
  let h ← run e
  let some awake := receiveData h (h.wallClock + 40) 7 0 0 | throw "no event"
  let again ← run e awake
  unless !e.contract.canReturn && (← value e again "n") == 1 do throw "entry resume"
  let some twice := receiveData again (again.wallClock + 40) 7 0 0 | throw "missing second release"
  let third ← run e twice
  unless third.rsm == 2 && (← value e third "n") == 2 &&
      third.wallClock - twice.wallClock == again.wallClock - awake.wallClock do
    throw "loop lost the cut or accumulated wake cost"
  let escape : ProgramM rack Unit := do
    let flag ← wordVar 0 "flag"
    ifRT (.nonzero flag) (discard (wordVar 0 "branch")) (pure ()) .path
    wordOp (.assign ⟨0,"branch"⟩ 1)
  for bad in [escape, (do let _ ← wordVar 0 "n"; discard (wordVar 0 "n")),
      counted 3 40·ns, wordOp (.declare ⟨1,"other"⟩ 0),
      wordOp (.clock ⟨0,"missing"⟩), (do let _ ← wordVar 0 "v"; wait 4·ns),
      (do let x ← wordVar 0 "x"; ifRT (.nonzero x) ((Source.Inbox.mk (0 : BoardId rack) 2).arrived.await) (pure ()))] do
    if (Tests.installed bad 0).isOk then throw "invalid entry accepted"

def check : IO Unit := IO.ofExcept checkEntry
end Tests.Entry
