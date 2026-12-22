import Pipeline.RTMQ
import Tests.ReferenceImages

namespace Tests.Host
open CatSeq CatSeq.Template CatSeq.Source Pipeline.RTMQ.Host
open RTMQ.IR RTMQ.Lowering RTMQ.Spec

abbrev rack : Rig :=
  ⟨#[⟨.master, 1, fun _ => 2⟩, ⟨.rwg .full, 4, fun _ => 3⟩]⟩
private def gate : TtlOut rack := {(TtlOut.rwg 1 .full rfl 0 : TtlOut rack) with lead := 12·ns}
private def inner : TtlOut rack := .rwg 1 .full rfl 1
private def marker : TtlOut rack := .master 0 rfl 8
private def carrier : RfChan rack := .onPort 1 .full 2 (passFactor := 2)

-- Deltas are tied to the specific source snapshot, even for identical schemas.
#check_failure fun (s : Schema) (x y : Shot rack s) (d : Update x) => (d : Update y)
#check_failure fun (s t : Schema) (x : Shot rack s) (b : Binding t) => x.bind b

def program (s : Schema) (park := false) : Except String (Schedule rack s) := do
  let Γ : Source.Scope := {schema := s}
  let f ← Source.Expr.parameter Γ "f" .frequency
  let a ← Source.Expr.parameter Γ "a" .amplitude
  let w ← Source.Expr.parameter Γ "width" .duration
  let d ← Source.Expr.parameter Γ "delay" .duration
  let p : Builder rack Γ Unit := do
    par
    | stage "exposure" do
        par
        | gate.pulseFor w
        | at 1·us do inner.pulse 1·us
        Builder.waitFor d
        Builder.stamp "marker"
        marker.pulse 1·us
    | at 500·ns do carrier.set f a 90·deg
    if park then
      wait 1·us
      carrier.set 0·MHz 0·FS
      wait 1·us
  return (← Builder.prepare p 0 rfl).2

def concrete (w d : Duration) (f : Freq) (a : Amp) (park := false) :
    Except String (RigidIsland rack ⟨0,0⟩) := do
  let p : CompileM rack Unit := do
    ProgramM.lower do
      par
      | stage "exposure" do
          par
          | gate.pulse w
          | at 1·us do inner.pulse 1·us
          wait d
          marker.pulse 1·us
      | at 500·ns do carrier.set f a 90·deg
    if park then
      CompileM.Core.wait 1·us
      ProgramM.lower (carrier.set 0·MHz 0·FS)
      CompileM.Core.wait 1·us
  let (_, .island m, _) ← p.runRTProgram | throw "expected one concrete island"
  return m

def compare {r : Rig} (m : RigidIsland r ⟨0,0⟩) (i : BoardId r)
    (entry : ImageReplay.Machine r.boards[i].kind) (data : Array Word) : Except String Unit := do
  let p ← (IslandScheduler.prepareDetailed .loopFixed3Word m i #[] 0 0).mapError (·.render)
  let some ⟨ref,_⟩ := IslandChecker.check p 0 entry | throw "concrete machine check failed"
  ImageReplay.compare _ ref data entry (ref.size + data.size)

def args (w d : Duration) (f : Freq) (a : Amp) : List (String × Template.Value) :=
  [("width", .duration w), ("delay", .duration d), ("f", .frequency f), ("a", .amplitude a)]

def schema : Except String Schema :=
  Schema.create [⟨"width", .duration 3·us, .duration 8·us⟩,
    ⟨"delay", .duration 1·us, .duration 2·us⟩, ⟨"f", .frequency 0·MHz, .frequency 60·MHz⟩,
    ⟨"a", .amplitude 0·FS, .amplitude 0.5·FS⟩]

private def mixed : Except String Unit := do
  let s ← schema
  let schedule ← program s
  let first ← s.bind (args 3·us 2·us 0·MHz 0·FS)
  let mut reference := #[]
  let mut shot ← Pipeline.RTMQ.Host.compile schedule first
  for (w,d,f,a) in [(3·us,2·us,0·MHz,0·FS), (8·us,2·us,0·MHz,0·FS),
      (8·us,1·us,0·MHz,0·FS), (8·us,1·us,60·MHz,0·FS), (8·us,1·us,60·MHz,0.5·FS),
      (5·us,1.5·us,3·MHz,0.15·FS), (3·us,2·us,0·MHz,0·FS), (3·us,2·us,0·MHz,0·FS)] do
    let b ← s.bind (args w d f a)
    let u := shot.bind b
    let next := u.materialize
    reference := reference ++ #[next.boards[0].2.data,next.boards[1].2.data]
    let .last ref := schedule.bind b | throw "lost rigid epoch"
    let .last t := next.timing | throw "unexpected synchronization"
    unless t.latestEffect.map (·.value) == ref.latestEffect &&
        t.shift.value == ref.shift && t.origin.value == ref.shift + ref.lead do
      throw "changed normalization or latest effect"
    unless t.cursor.value == w+d+1·us && t.duration.value == ref.duration &&
        t.stamps.map (fun p => (p.1,p.2.value)) == [("marker",w+d)] do
      throw "stale logical or physical metadata"
    for i in List.finRange rack.boards.size do
      unless ((shot.boards[i].1.sites.map Prod.snd).Pairwise (· < ·)) do
        throw "overlapping or unordered relocation sites"
      let old := shot.boards[i].2.data
      let data := next.boards[i].2.data
      let some (_, linked) := shot.boards[i].1.reference b | throw "reference link failed"
      unless linked == data && old.size == data.size do throw "fixed layout mismatch"
      let expected := (List.range data.size).filterMap fun pc =>
        if old[pc]? == data[pc]? then none else some (pc, data[pc]!)
      unless (u.deltas i).edits == expected do throw "missing or redundant edits"
      for (pc,word) in expected do
        let [slot] := shot.boards[i].1.sites.filter (·.2 == pc) | throw "overlap or undeclared PC"
        unless (old[pc]! ^^^ word) &&& ~~~(mask slot.1) == 0 do throw "unrelated bits changed"
    shot := next
  -- Independent fixed differential fixture. The patch trajectory above only
  -- rebinds the compiled layout and checks its relocations and clock.
  let m ← concrete 5·us 1.5·us 3·MHz 0.15·FS
  let fixed := (shot.bind (← s.bind (args 5·us 1.5·us 3·MHz 0.15·FS))).materialize
  let .last t := fixed.timing | throw "unexpected synchronization"
  unless t.duration.value.cycles == m.duration.eval 0 do throw "concrete duration drift"
  compare m 0 {rsm := 4, ext.board := {}} fixed.boards[0].2.data
  compare m 1 {rsm := 4, ext.board.markOwned := 0} fixed.boards[1].2.data
  -- #614 replaces only 56 timer HOLD words relative to 5c9c138.
  checkReference "Host RF" "c741c9bfe06a67eaa6e87328484e3ca5dd2f49882a556a69367cfbf0fa4aba9f" reference
  if (s.bind (args 9·us 1·us 0·MHz 0·FS)).isOk || (s.bind [("width",.duration 3·us)]).isOk then
    throw "accepted an incompatible assignment"

-- After the cold capture and a warm capture, the next update either needs
-- no setup or starts four instructions before its commit.
private def boundaryPulse (gap : Nat) (amp : Amp) : UserBlock rack {schema := Schema.empty} :=
  let tone (a : Amp) : UserBlock rack {schema := Schema.empty} :=
    .emit (.device (.rf carrier (.set (.lit 1·MHz) (.lit a) (.lit 90·deg) true)))
  .seq (tone 0.25·FS) (.seq (.wait (.fixed ⟨100⟩))
    (.seq (tone 0.25·FS) (.seq (.wait (.fixed ⟨gap⟩)) (tone amp))))

private def protectionBoundary (prep : Nat) (amp : Amp) (ap0 : Word) : Except String Unit := do
  let gap := 14 + prep
  let p := boundaryPulse gap amp
  let b ← Schema.empty.bind []
  let a ← p.compile
  let [_,_,prev,next] := a.boards 1 | throw "unexpected split preload"
  unless prev.plan.updatePorts &&& next.ports == 4 && next.prep == prep &&
      (next.start.eval b).cycles == (prev.issue.eval b).cycles + 14 do
    throw "PAR_UPD boundary measured at commit instead of preparation"
  let schedule ← Program.compile (r := rack) 0 rfl (.last p)
  let shot ← Pipeline.RTMQ.Host.compile schedule b
  let im := shot.boards[1].2.data
  let log ← ImageReplay.replay (.rwg .full) im {rsm := 4, ext.board.markOwned := 0} im.size
  let #[⟨22,.strobe 256⟩,⟨22,.capture 2 x⟩,⟨122,.strobe 256⟩,⟨122,.capture 2 y⟩,
      ⟨t,.strobe 256⟩,⟨u,.capture 2 z⟩] := log.events | throw "wrong RWG capture sequence"
  unless t == 122 + gap && u == t && x[0]!.get 7 == 0x20000 &&
      y[0]!.get 7 == 0x20000 && z[0]!.get 7 == ap0 do
    throw "wrong amplitude or capture tick at protection boundary"
  let .error error := (boundaryPulse (gap - 1) amp).compile | throw "accepted 13-tick setup"
  unless error.contains (if prep == 0 then "availableCycles=13 requiredCycles=14"
      else "availableCycles=3 requiredCycles=4") do throw error

private def bounds : Except String Unit := do
  for (lo, hi, ok) in [(10,10,true), (10,11,false), (11,12,true),
      (11,2^32,true), (11,2^32+1,false)] do
    let s ← Schema.create [⟨"n", .duration ⟨lo⟩, .duration ⟨hi⟩⟩]
    let b ← s.bind [("n",.duration ⟨lo⟩)]
    let t ← s.duration "n"
    let p : UserBlock rack {schema := s} := .wait t
    let island ← Program.compile (r := rack) 0 rfl (.last p)
    let base := Pipeline.RTMQ.Host.compile island b
    unless base.isOk == ok do throw s!"wrong TIM admission for {lo}..{hi}"
    if let .ok shot := base then
      let last ← s.bind [("n",.duration ⟨hi⟩)]
      let data := (shot.bind last).materialize.boards[0].2.data
      let expected := if hi < 11 then linearWait hi.toNat else timWait hi.toNat
      unless data == ((expected ++ [Instr.nop .hold]).map encode).toArray do throw "bad TIM pair"
      if hi ≥ 11 && data[2]? != some 0x02e30104 then throw "Host timer lost RSM assignment"
    let pin : TrigIn rack := {board := 0, source := .gpio 0}
    let pair ← Program.compile (r := rack) 0 rfl (.sync p (.trigger pin) (.last p))
    if (Pipeline.RTMQ.Host.compile pair b).isOk then
      throw "dropped a synchronization boundary"

def fabric : BroadcastPlan rack := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
private def pin : TrigIn rack := {board := 0, source := .trg1}

/-- Fetch both linked images. Feed the receiver the sender's actual frames.
External arrivals are test inputs, independent of the programmed widths. -/
def replayBoards (master worker : Array Word) (externalWakes : Nat)
    (trigger := 5000) (message := 10000) (route := fabric.route 1 (by decide)) (release := 0) :
    Except String (ImageReplay.Machine .master × ImageReplay.Machine (.rwg .full) ×
      List (RwgState .full)) := do
  let mut m : ImageReplay.Machine .master := {ext.board := {}}
  let mut wakes := 0
  for _ in [:master.size] do
    if m.holdAt.isSome then
      let some u := (if wakes == 0 then triggerGpioWakeup m trigger 1 release else receiveData m message 13 0 0)
        | throw "master wake failed"
      m := u
      wakes := wakes + 1
    let some u := fetchStep master m | throw s!"master fetch failed at {m.pc}"
    m := u
  let frames := m.ext.sent.reverse
  let mut w : ImageReplay.Machine (.rwg .full) := {ext.board.markOwned := 0}
  let mut received := 0
  let mut captures := []
  for _ in [:worker.size] do
    if w.holdAt.isSome then
      let some frame := frames[received]? | throw "missing barrier frame"
      let some u := ProgramCFG.deliverFrame fabric.tag fabric.destination route frame w
        | throw "barrier delivery failed"
      w := u
      received := received + 1
    let some u := fetchStep worker w | throw s!"worker fetch failed at {w.pc}"
    if u.ext.board.trace.length > w.ext.board.trace.length then captures := u.ext.board :: captures
    w := u
  unless wakes == externalWakes && frames.length == wakes+1 && received == frames.length &&
      !m.resumeMisaligned &&
      !w.resumeMisaligned && m.rsm == 0 && w.rsm == 0 do throw "broken barrier sequence"
  return (m,w,captures.reverse)

private def replaySync (master worker : Array Word) :
    Except String (List ObsEvent × List ObsEvent × List (Nat × Frame) × Nat × Nat × Word) := do
  let (m,w,_) ← replayBoards master worker 2
  let frames := m.ext.sent.reverse
  let some mt := m.holdAt | throw "master failed to park"
  let some wt := w.holdAt | throw "worker failed to park"
  return (m.ext.board.trace, w.ext.board.trace, frames, mt, wt, w.ext.board.pdm)

private def pointGate (opened : Bool) : Except String Unit := do
  let a : RfChan rack := .onPort 1 .full 0
  let b : RfChan rack := .onPort 1 .full 1
  let point : ProgramM rack Unit := do
    wait 1·us
    b.on
    if opened then a.on
    wait 1·us
    waitTrigger pin
    wait 1·us
    a.set 1·MHz 0.25·FS
    wait 1·us
    a.rampFreqTo 4·MHz 2·us
    wait 1·us
  discard (point.lower.runRTProgram (master := some 0))

private def rampGates : Except String Unit := do
  let .error "ramp requires an open RF port" := pointGate false
    | throw "lost sibling PDM write across cut"
  pointGate true
  let a : RfChan rack := .onPort 1 .full 0
  let b : RfChan rack := .onPort 1 .full 1
  let late : RfChan rack := .onPort {board := 1, pdmDelay := 3500·ns} .full 1
  let program (target : RfChan rack) (before after : Builder rack {schema := Schema.empty} Unit) :
      Builder rack {schema := Schema.empty} Unit := do
    wait 1·us
    before
    wait 1·us
    target.set 1·MHz 0.25·FS
    wait 1·us
    target.rampFreqFor 4·MHz (.lit 2·us)
    wait 1·us
    after
  let build := fun p => compileTemplate fabric p Schema.empty.lowerBinding
  -- With no write the caller still supplies the entry gate state.
  discard (build (program a (pure ()) (pure ())))
  -- At 6 us the delayed sibling issues at 2.5 us, before the 3 us capture.
  for bad in [program a b.on (pure ()),program b a.on (pure ()),
      program a (b.on *> a.off) (pure ()),program a (pure ()) late.on] do
    let .error "board 1: ramp requires an open RF port" := build bad
      | throw "missing PDM ramp rejection"
  for (target,gates,selector) in [(a,a.on,0x1110),(b,a.on *> b.on,0x1100),
      (a,b.on *> wait 400·ns *> a.on,0x1100),(a,a.on *> wait 400·ns *> b.on,0x1100)] do
    let (_,shot) ← build (program target gates (pure ()))
    let (m,w,[_,start,_]) ← replayBoards shot.boards[0].2.data shot.boards[1].2.data 0
      | throw "expected set, ramp and stop"
    let some words := start.captured[target.sbg] | throw "missing ramp capture"
    unless m.holdAt.isSome && w.holdAt.isSome && words[1] == 0x33400000 && start.pdm == selector do
      throw "wrong selector at ramp capture"

private def synchronized : Except String Unit := do
  let s ← Schema.create [⟨"width", .duration 3·us, .duration 8·us⟩,
    ⟨"delay", .duration 1·us, .duration 2·us⟩]
  let Γ : Source.Scope := {schema := s}
  let width ← Source.Expr.parameter Γ "width" .duration
  let delay ← Source.Expr.parameter Γ "delay" .duration
  let p : Builder rack Γ (Build.Position s) := do
    gate.pulseFor width
    Builder.stamp "first"
    waitTrigger pin
    Builder.waitFor delay
    Builder.stamp "second"
    marker.pulse 1·us
    (Source.Inbox.mk (0 : BoardId rack) 13).arrived.await
    gate.pulseFor width
    Builder.stamp "third"
    Build.position
  let (_, schedule) ← Builder.prepare p 0 rfl
  let bind w d := s.bind [("width",.duration w), ("delay",.duration d)]
  let base ← bind 3·us 1·us
  if (bind 9·us 1·us).isOk then throw "accepted a width outside the template"
  let invalid : Builder rack Γ Unit := do
    stage "bad width" do gate.pulse 0·us
  let .error msg := compileTemplate fabric invalid base | throw "accepted zero-width template"
  unless msg.contains "pulse width must be positive" do throw msg
  for bad in [{fabric with destination := 65536},
      {fabric with route := fun _ _ => ⟨.rtlink,{},100,0,0,0⟩}] do
    if (compileTemplate bad p base).isOk then
      throw "invalid synchronization fabric accepted"
  let (position, initial) ← compileTemplate fabric p base
  let mut reference := #[]
  let mut shot := initial
  for (w,d) in [(8·us,1·us), (3·us,2·us), (5·us,1.5·us), (5·us,1.5·us), (3·us,1·us)] do
    let b ← bind w d
    let update := shot.bind b
    let next := update.materialize
    reference := reference ++ #[next.boards[0].2.data,next.boards[1].2.data]
    let trace := renderSchedule schedule b
    unless trace.contains "epoch=0 " && trace.contains "epoch=1 " && trace.contains "epoch=2 " &&
        trace.contains "source ttl level=true tick=0 board=1 channel=0 offset=-10" &&
        trace.contains s!"stamp third tick={w.cycles}" do throw "wrong epoch, pre-roll or stamp in pass trace"
    let .sync x (.trigger t) (.sync y (.message box) (.last z)) := next.timing
      | throw "lost epoch boundary"
    unless t == pin && box == ⟨0,13⟩ && position.bind b == ⟨2,w⟩ &&
        x.logical == (w,[("first",w)]) && y.logical == (d + 1·us,[("second",d)]) &&
        z.logical == (w,[("third",w)]) do throw "wrong result, epoch cursor or timestamp"
    for i in List.finRange rack.boards.size do
      let plan := shot.boards[i].1
      let some (sym, linked) := plan.reference b | throw "multi-epoch link failed"
      unless sym.entryPc == plan.sym.entryPc && linked == next.boards[i].2.data do
        throw "control target or image changed"
    shot := next
  -- After the final patch restores the initial image, exercise both wakes.
  let point : ProgramM rack Unit := do
    gate.pulse 3·us
    waitTrigger pin
    wait 1·us
    marker.pulse 1·us
    (Source.Inbox.mk (0 : BoardId rack) 13).arrived.await
    gate.pulse 3·us
  let (_, k, env) ← (ProgramM.lower point).runRTProgram (master := some 0)
  let ref ← compileRTProgram fabric env k 0
  let expected ← replaySync (ref 0).2 (ref 1).2
  let actual ← replaySync shot.boards[0].2.data shot.boards[1].2.data
  unless actual == expected do throw "cross-epoch machine behavior differs from concrete compilation"
  -- #608 changes exactly 15 FRM.PL1 wake words to full-mask AMK.
  -- #614 replaces only 50 timer HOLD words relative to 5c9c138.
  checkReference "Host epochs" "f9cb9a643c78e3327686094df8fb9516c618631b8e8b0139d2166796d15d0f6f" reference

def check : IO Unit := do
  IO.ofExcept mixed
  IO.ofExcept bounds
  IO.ofExcept (protectionBoundary 0 0.25·FS 0x20000)
  IO.ofExcept (protectionBoundary 4 0.2·FS 0x19999)
  IO.ofExcept rampGates
  IO.ofExcept synchronized
  IO.ofExcept do
    let other : RfChan rack := .onPort 1 .full 0
    let both : Builder rack {schema := Schema.empty} Unit := do
      carrier.on
      wait 1·us
      waitTrigger pin
      other.on
      wait 1·us
      (Source.Inbox.mk (0 : BoardId rack) 13).arrived.await
      wait 1·us
    let (_, shot) ← compileTemplate fabric both (← Schema.empty.bind [])
    let (_,_,_,_,_,pdm) ← replaySync shot.boards[0].2.data shot.boards[1].2.data
    unless pdm == 0x1010 do throw s!"sibling gate lost across trigger: {pdm}"

/-- Optional microbenchmark, outside the pass/fail gate. Run with
`import Tests.Host` and `#eval Tests.Host.benchmark 100` in lake env lean --stdin.
Time the same two endpoint assignments, excluding replay and transport. -/
def benchmark (rounds : Nat) : IO Unit := do
  let s ← IO.ofExcept schema
  let mut first := 0
  let mut bind := 0
  let mut materialize := 0
  let mut rebuild := 0
  for i in [:rounds] do
    let (w,d,f,a) := if i % 2 == 0 then (3·us,2·us,0·MHz,0·FS) else (8·us,1·us,60·MHz,0.5·FS)
    let (w',d',f',a') := if i % 2 == 1 then (3·us,2·us,0·MHz,0·FS) else (8·us,1·us,60·MHz,0.5·FS)
    let start ← IO.monoNanosNow
    let schedule ← IO.ofExcept (program s)
    let base ← IO.ofExcept (s.bind (args w d f a))
    let shot ← IO.ofExcept (Pipeline.RTMQ.Host.compile schedule base)
    let t1 ← IO.monoNanosNow
    let b ← IO.ofExcept (s.bind (args w' d' f' a'))
    let update := shot.bind b
    let t2 ← IO.monoNanosNow
    let next := update.materialize
    let t3 ← IO.monoNanosNow
    let m ← IO.ofExcept (concrete w' d' f' a')
    let mut size := 0
    for j in List.finRange rack.boards.size do
      let p ← IO.ofExcept ((IslandScheduler.prepareDetailed .loopFixed3Word m j #[] 0 0).mapError (·.render))
      let some (_, im) := linkProgram (p.code.blocks 0) | throw (IO.userError "failed point link")
      size := size + im.size
    let stop ← IO.monoNanosNow
    unless size > 0 && next.boards[0].2.data.size > 0 && next.boards[1].2.data.size > 0 do
      throw (IO.userError "empty benchmark image")
    first := first + (t1-start)
    bind := bind + (t2-t1)
    materialize := materialize + (t3-t2)
    rebuild := rebuild + (stop-t3)
  IO.println s!"mean ns ({rounds} rounds) compile={first/rounds} bind={bind/rounds} materialize={materialize/rounds} concrete={rebuild/rounds}"

end Tests.Host
