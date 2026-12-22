import Pipeline.RTMQ

namespace Tests.TemplateIsland
open CatSeq CatSeq.Template CatSeq.Source RTMQ.IR RTMQ.Lowering

private abbrev rack : Rig :=
  ⟨#[⟨.master, 1, fun _ => 2⟩, ⟨.rwg .full, 4, fun _ => 3⟩]⟩
private def events (trace : UserTrace rack {schema := s} Duration) :=
  trace.events.mapM fun (e,d) => do return ((← e.leaf).val,d)

private def gate : TtlOut rack := {(TtlOut.rwg 1 .full rfl 0 : TtlOut rack) with lead := 12·ns}
private def inner : TtlOut rack := .rwg 1 .full rfl 1
private def marker : TtlOut rack := .master 0 rfl 8
private def auxiliary : TtlOut rack := .master 0 rfl 0

-- The same tick can be a deadline, a transfer, or a visible commit.
example : let b := rack.boards[0]
    (TimedOp.project b (0 : Nat) (1 : Int) .commit ()).issue = -2 ∧
    (TimedOp.project b 0 (1 : Int) (.prepare 3) ()).issue = -2 ∧
    (TimedOp.project b 0 (1 : Int) (.call 7) () true).issue = 0 := by decide +kernel

private def exampleProgram (w d : Time s) : UserBlock rack {schema := s} :=
  .stage "exposure" <| .seq
    (.par (.pulse gate w) (.atTime (.fixed 1·us) (.pulse inner (.fixed 1·us))))
    (.seq (.wait d) (.seq (.emit (.stamp "marker")) (.pulse marker (.fixed 1·us))))

private def concrete (w d : Duration) : ProgramM rack (Duration × Duration) := do
  stage "exposure" do
    par
    | gate.pulse w
    | at 1·us do inner.pulse 1·us
    wait d
    let stamp ← currentCursor
    marker.pulse 1·us
    return (stamp, ← currentCursor)

private def compareBoards {r : Rig} (shot : BoundIsland r s) (m : RigidIsland r ⟨0,0⟩) :
    Except String Unit := do
  unless shot.lead.cycles == m.lead && shot.tail.cycles == m.tail &&
      shot.duration.cycles == m.duration.eval 0 &&
      (shot.shift + shot.trace.cursor).cycles == m.logicalDuration.eval 0 do
    throw "island envelope disagrees with CompileM"
  for i in List.finRange r.boards.size do
    let sites ← (IslandScheduler.orderedDetailed m i).mapError (·.render)
    let (cal,_) ← (IslandScheduler.packBoard (fun _ => none) 0 i.val sites).mapError (·.render)
    let rows ← cal.toList.mapM fun (_,row) => do
      let words ← match row.payload with
        | .words xs => pure xs
        | .tone xs => pure (xs.flatMap ToneRow.words)
        | .call .. | .transfer .. => throw "unexpected CALL"
      return words.zipIdx.map fun (w,j) => (Int.ofNat (row.start.b+j),RTMQ.Spec.encode w)
    let actual := (shot.boards i).flatMap fun (t,p) =>
      p.words.zipIdx.map fun (w,j) => (t.cycles-p.prepare.length+j,RTMQ.Spec.encode w)
    unless actual == rows.flatten do throw s!"board {i.val} differs from placed point: {repr actual} vs {repr rows}"

private def variableGate (s : Schema) : Except String Unit := do
  let Γ : Source.Scope := {schema := s}
  let w ← Source.Expr.parameter Γ "width" .duration
  let d ← Source.Expr.parameter Γ "delay" .duration
  let p := exampleProgram (← w.toTime).val (← d.toTime).val
  let island ← p.compile
  let .error "parameter outside declared range" :=
      s.bind [("width", .duration 9·us), ("delay", .duration 1·us)]
    | throw "accepted a width beyond the compiled range"
  let w := 5·us
  let d := 1.5·us
  let b ← s.bind [("width", .duration w), ("delay", .duration d)]
  let shot := island.bind b
  let ((stamp, cursor), .island m, _) ← (ProgramM.lower (concrete w d)).runRTProgram
    | throw "expected one concrete island"
  let expected := [(.edge gate true, 0), (.edge gate false, w),
    (.edge inner true, 1·us), (.edge inner false, 2·us),
    (.stamp "marker", stamp), (.edge marker true, stamp), (.edge marker false, cursor)]
  unless (← events shot.trace) == expected && shot.trace.cursor == cursor &&
      stamp == w + d && cursor == w + d + 1·us do throw "stale template timestamps"
  compareBoards shot m

private def scopes (s : Schema) : Except String Unit := do
  let w ← s.duration "width"
  let d ← s.duration "delay"
  let p : UserBlock rack {schema := s} := .seq (.wait w) <| .stage "local" <| .seq
    (.lead d (.seq (.wait (.fixed 1·us)) (.emit (.stamp "early"))))
    (.seq (.atTime d (.emit (.stamp "at")))
      (.lag w (.emit (.edge marker true))))
  let island ← p.compile
  let b ← s.bind [("width", .duration 4·us), ("delay", .duration 2·us)]
  let shot := island.bind b
  unless shot.trace.cursor == 6·us && (← events shot.trace) ==
      [(.stamp "early", 3·us), (.stamp "at", 6·us), (.edge marker true, 10·us)] &&
      shot.latestEffect == some 10·us && shot.tail.cycles == 1001 do throw "offset restoration or stage-relative time"
  let future : CompileM rack Unit := ProgramM.lower do
    wait 4·us
    stage "local" do
      lead 2·us do wait 1·us
      at 2·us do lag 4·us do marker.high
  let (_, .island m, _) ← future.runRTProgram | throw "expected a delayed write"
  compareBoards shot m
  -- Neither of the first two candidate bounds dominates the other.
  -- The last one dominates both over the entire schema.
  let peak ← Time.maximum "test" w [.fixed 5·us, w + 3·us]
  unless peak.eval b == 7·us do throw "premature rejection of a stable maximum"
  let simultaneous : UserBlock rack {schema := s} := .par (.emit (.edge marker true)) (.emit (.edge auxiliary true))
  let merged := (← simultaneous.compile).bind b
  let both : CompileM rack Unit := ProgramM.lower do
    par
    | marker.high
    | auxiliary.high
  let (_, .island together, _) ← both.runRTProgram | throw "expected simultaneous writes"
  -- A merged AMK may have a free interval between the preload and commit.
  -- Compare actual placed words and cycles with the indexed calendar.
  let sites ← (IslandScheduler.orderedDetailed together 0).mapError (·.render)
  let (cal,_) ← (IslandScheduler.packBoard (fun _ => none) 0 0 sites).mapError (·.render)
  let expected := cal.toList.flatMap fun (_,row) => match row.payload with
    | .words ws => ws.zipIdx.map fun (w,j) => (row.start.b+j,RTMQ.Spec.encode w)
    | .tone _ | .call .. | .transfer .. => []
  let actual := (merged.boards 0).flatMap fun (t,p) =>
    p.words.zipIdx.map fun (w,j) => (t.cycles.toNat-p.prepare.length+j,RTMQ.Spec.encode w)
  unless sites.length == 1 && merged.lead.cycles == 5 && actual == expected &&
      actual.map Prod.fst == [0,2] do throw "missing merged TTL preparation"

private abbrev reversed : Rig := ⟨#[⟨.master, 0, fun pin => if pin == 1 then 200 else 0⟩]⟩

private def reversedDelays : Except String Unit := do
  let s ← Schema.create []
  let a : TtlOut reversed := .master 0 rfl 0
  let b : TtlOut reversed := .master 0 rfl 1
  let p : UserBlock reversed {schema := s} := .seq (.emit (.edge a true))
    (.seq (.wait (.fixed 400·ns)) (.emit (.edge b true)))
  let shot := (← p.compile).bind (← s.bind [])
  let reference : CompileM reversed Unit := ProgramM.lower do
    a.high
    wait 400·ns
    b.high
  let (_, .island m, _) ← reference.runRTProgram | throw "expected reversed deadlines"
  compareBoards shot m
  unless shot.lead.cycles == 101 && (shot.boards 0).map (·.1.cycles) == [1, 101] do
    throw "physical order changed the lead budget"

private def rejects (p : UserBlock rack {schema := s}) (reason : String) : Except String Unit := do
  let .error e := p.compile | throw s!"accepted template despite {reason}"
  unless e == reason do throw s!"expected {reason}, got {e}"

-- Both accepted schedules observe the same ordered events at every binding.
example {s : Schema} (x y z : UserBlock rack {schema := s}) {l u : UserTrace rack {schema := s} (Time s)}
    (hl : ((x.par y).par z).schedule (.fixed 0) (.fixed 0) = .ok l)
    (hu : (x.par (y.par z)).schedule (.fixed 0) (.fixed 0) = .ok u)
    (b : Binding s) : l.eval b = u.eval b :=
  (Block.par_assoc x y z).scheduled hl hu b

private def grouping (s : Schema) : Except String Unit := do
  let w ← s.duration "width"
  let arm := fun name dt => (Block.seq (.wait dt) (.emit (.stamp name)) : UserBlock rack {schema := s})
  let x := arm "width" w
  let y := arm "fixed" (.fixed 5·us)
  let z := arm "long" (.fixed 9·us)
  -- The inner max(width, 5 us) crosses, while max(5 us, 9 us) is stable.
  rejects ((x.par y).par z) "crossing template frontiers"
  let accepted ← (x.par (y.par z)).compile
  for width in [3·us, 5·us, 8·us] do
    let b ← s.bind [("width", .duration width), ("delay", .duration 1·us)]
    let trace := (accepted.bind b).trace
    unless trace.cursor == 9·us && (← events trace) ==
        [(.stamp "width", width), (.stamp "fixed", 5·us), (.stamp "long", 9·us)] do
      throw "unexpected parallel exit cursor or event order"
    let left := ((x.par y).par z).reference b 0 0
    unless left.cursor == trace.cursor && (← events left) == (← events trace) do
      throw "reassociation changed the pointwise trace"

private def negative (s : Schema) : Except String Unit := do
  let w ← s.duration "width"
  let d ← s.duration "delay"
  let high := Block.emit (Γ := {schema := s}) (.edge marker true)
  rejects (.wait (d - w)) "negative wait duration"
  rejects (.pulse gate (w - 3·us)) "pulse width must be positive"
  rejects (.lead (d - w) high) "negative lead"
  rejects (.lag (d - w) high) "negative lag"
  rejects (.stage "late" (.seq (.wait w) (.atTime (.fixed 5·us) high)))
    "[late] stage timeline overrun: cursor is past target anchor"
  rejects (.par (.wait w) (.wait (.fixed 5·us))) "crossing template frontiers"
  rejects (.seq (.lag w high) (.wait (.fixed 5·us))) "crossing island end bounds"
  rejects (.par high high) "parallel writes share an endpoint"
  rejects (.seq high high) "board 0: same-cycle pin collision"
  rejects (.seq (.lag d high) high) "board 0: out-of-order endpoint access"
  let other := Block.emit (Γ := {schema := s}) (.edge auxiliary false)
  rejects (.seq (.lag w high) (.seq (.lag (.fixed 5·us) other) (.wait (.fixed 10·us))))
    "board 0: crossing board deadlines"
  -- Fixed preload can move before the first edge, even in a wider schema.
  let tight := fun gap => Block.seq high (.seq (.wait gap) (.par high other))
  let fixed ← (tight (.fixed 4·ns)).compile
  unless ((fixed.boards 0).map (·.issue.lower.cycles)).reverse.take 2 == [-2,-3] do
    throw "fixed TTL pair lost its one-tick separation"
  -- A genuinely variable gap still has to fit throughout its domain.
  rejects (tight (w - 3·us + 4·ns)) "crossing island lead bounds"

private def carrier : RfChan rack := .onPort 1 .full 2 (passFactor := 2)

private def tone (f : Source.Expr Γ .frequency) (a : Source.Expr Γ .amplitude) : UserBlock rack Γ :=
  .emit (.device (.rf carrier (.set f a (.lit 90·deg) false)))

open RTMQ.Spec in
/-- Exercise the contiguous cold packet in Block.coldCapture, including
its calibrated issue time, exact staging code and fetched port-zero AMK. -/
private def coldPacket : Except String Unit := do
  let c : RfChan rack := .onPort 1 .full 0
  let t : Tone {schema := Schema.empty} := ⟨.lit 10·MHz, .lit 0.25·FS, .lit 0·deg, false⟩
  let p : UserBlock rack {schema := Schema.empty} :=
    .emit (.device (.rf c (.set t.freq t.amp t.phase t.reset)))
  let b ← Schema.empty.bind []
  let a ← p.compile
  let [q] := a.boards c.board | throw "expected one contiguous packet"
  let x ← compileTone c t
  let some plan := RwgOp.lower c.caps (.rwgStage c.sbg (x.concrete b)) 19
    | throw "cold load rejected"
  let packet := q.bind b
  let due := localIssue (.fixed 0 - Time.fixed c.sbgDelay) rack.boards[c.board] c.port.val
  unless packet.prepare == plan.words && packet.issue == .amk sbgAddr (.xp 1 0) (.imm 1) .next &&
      q.issue.eval b == due.eval b do throw "cold packet correspondence"
  let im := (packet.words.map encode).toArray
  let start : Rwg.Machine c.caps := {ext.board.markOwned := 0, rsm := 4}
  let some u := runImage im packet.prepare.length start | throw "cold load failed"
  let some v := runImage im 1 u | throw "cold strobe failed"
  unless (u.wallClock : Int) == ((a.origin + q.issue).eval b).cycles &&
      v.ext.board.captured[c.sbg] == some (x.concrete b).rows do throw "cold strobe mismatch"

private def captureLayout : Except String Unit := do
  let s ← Schema.create [⟨"f", .frequency 0·Hz, .frequency 3·MHz⟩,
    ⟨"a", .amplitude 0·FS, .amplitude 0.5·FS⟩, ⟨"p", .phase 0·deg, .phase 90·deg⟩]
  let Γ : Source.Scope := {schema := s}
  let freq ← Source.Expr.parameter Γ "f" .frequency
  let amp ← Source.Expr.parameter Γ "a" .amplitude
  let phase ← Source.Expr.parameter Γ "p" .phase
  let rf : UserBlock rack Γ := .emit (.device (.rf carrier (.set freq amp phase false)))
  let trace ← rf.schedule (.fixed 0) (.fixed 0)
  let ([group],_) ← projectBoard (1 : BoardId rack) trace {} | throw "missing projected RF group"
  let [c] := group.captures | throw "missing whole RF operands"
  let [packet] := (← rf.compile).boards 1 | throw "missing Host packet"
  for (f,a,p) in [(0·Hz,0·FS,0·deg), (3·MHz,0.5·FS,90·deg)] do
    let b ← s.bind [("f",.frequency f), ("a",.amplitude a), ("p",.phase p)]
    let some w := f.toFtw? carrier.passFactor | throw "invalid FTW fixture"
    unless c.ftw.eval b == w && c.ap0.eval b == a.toAp0 && c.pof.eval b == p.toPof do
      throw "projection truncated a complete RF operand"
    if f != 0·Hz && (w.truncate 20 == 0 || w.extractLsb' 20 12 == 0) then
      throw "fixture must exercise both FTW fields"
    let spec : ToneSpec := {fte := c.fte, ape := c.ape, ft0 := w, ap0 := a.toAp0, pof := p.toPof}
    let some staged := RwgOp.lower carrier.caps (.rwgStage carrier.sbg spec) 19
      | throw "invalid reference capture"
    let actual := (packet.bind b).prepare
    unless actual.map RTMQ.Spec.encode == (staged.words ++ packet.plan.prepare).map RTMQ.Spec.encode &&
        actual.length == packet.prep do throw "incorrect Host layout or cost"
  -- The second capture must start preparation outside the first update window.
  let pair (gap : Nat) := Block.seq (tone (.lit 1·MHz) (.lit 0·FS))
    (.seq (.wait (.fixed ⟨gap⟩)) rf)
  -- Ten words for selectors, POF, AP0, FTE, FT0 and APE. Forgetting
  -- variable FTE requires three more full pairs for the FT1..3 clears.
  let boundary := RTMQ.Spec.parUpdCycles + 16
  let [_,_] := (← (pair boundary).compile).boards 1 | throw "lost boundary capture"
  let [first,setup,last] := (← (pair (boundary+1)).compile).boards 1 | throw "missing split"
  unless first.plan.updatePorts == 4 && setup.staged == 4 && setup.plan.updatePorts == 0 &&
      last.plan.updatePorts == 4 && (setup.start - first.issue).lower.cycles == RTMQ.Spec.parUpdCycles do
    throw "split tone lost its protection window"
  rejects (pair (boundary - 1)) "board 1: crossing deadlines, RF setup or PAR_UPD spacing: stageLabel=island board=1 port=2 sbg=64 sourceTick=29 calibratedIssueCycle=51 blocker=preload bandwidth availableCycles=15 requiredCycles=16"

private def mixed : Except String Unit := do
  let s ← Schema.create [⟨"width", .duration 3·us, .duration 8·us⟩,
    ⟨"delay", .duration 1·us, .duration 2·us⟩, ⟨"f", .frequency 1·MHz, .frequency 60·MHz⟩,
    ⟨"a", .amplitude 0·FS, .amplitude 0.5·FS⟩]
  let Γ : Source.Scope := {schema := s}
  let f ← Source.Expr.parameter Γ "f" .frequency
  let a ← Source.Expr.parameter Γ "a" .amplitude
  let w ← s.duration "width"
  let width ← Source.Expr.parameter Γ "width" .duration
  let delay ← Source.Expr.parameter Γ "delay" .duration
  let pin : TrigIn rack := {board := 0, source := .gpio 0}
  let program : Builder rack Γ Unit := do
    par
    | stage "exposure" do
        par
        | gate.pulseFor width
        | at 1·us do inner.pulse 1·us
        Builder.waitFor delay
        Builder.stamp "marker"
        marker.pulse 1·us
    | at 500·ns do carrier.set f a 90·deg
    waitTrigger pin
    Builder.waitFor delay
    Builder.stamp "next"
  let (_,schedule) ← Builder.prepare program 0 rfl
  let w0 := 5·us
  let d0 := 1.5·us
  let b ← s.bind [("width",.duration w0), ("delay",.duration d0),
    ("f",.frequency 3·MHz), ("a",.amplitude 0.15·FS)]
  let bound := schedule.bind b
  let .sync shot (.trigger input) (.last after) := bound | throw "lost synchronization"
  let reference : CompileM rack (LogicalPosition × LogicalPosition) := ProgramM.lower do
    par
    | discard (concrete w0 d0)
    | at 500·ns do carrier.set 3·MHz 0.15·FS 90·deg
    let before ← currentPosition
    waitTrigger pin
    wait d0
    return (before, ← currentPosition)
  let ((before, next), k, _) ← reference.runRTProgram (master := some 0)
  let .seq (.seq (.island m) (.waitExtTrigger _)) _ := k | throw "expected two epochs"
  compareBoards shot m
  unless input == pin && before.time == shot.trace.cursor && after.latestEffect.isNone &&
      positions 0 bound == [("marker", ⟨before.epoch,w0+d0⟩), ("next", next)] &&
      next == ⟨1,d0⟩ do throw "epoch or stamp mismatch"
  let rf := tone f a
  rejects (.seq rf rf) "board 1: same-cycle generator collision"
  rejects (.par rf (.emit (.device (.rf carrier (.gate false))))) "parallel PDM switch and flow control"
  rejects (.emit (.device (.rf carrier (.update {freq? := some f}))))
    "board 1: RF patch needs a known steady entry"
  rejects (tone (.binary .addFreq f (.lit 3·MHz)) a)
    "board 1: frequency range exceeds the channel tuning range"
  -- Sparse reloads can now fit 25 ticks. Leave only 15, so the
  -- 14-tick protection window and even one wide operand cannot fit.
  discard (Block.seq rf (.seq (.wait (w - 2.9·us)) rf)).compile
  let tooClose := Block.seq (.wait (.fixed 1·us)) (.seq rf (.seq (.wait (w - 2.94·us)) rf))
  let atSource : Source.Program rack Γ :=
    .last (.located ⟨"mixed",12,31⟩ (.stage "rf" tooClose))
  let .error msg := atSource.compile (0 : BoardId rack) rfl | throw "accepted a bad RF gap at the shortest width"
  unless msg == "mixed:12-31: [rf] board 1: crossing deadlines, RF setup or PAR_UPD spacing: stageLabel=island board=1 port=2 sbg=64 sourceTick=265 calibratedIssueCycle=258 blocker=preload bandwidth availableCycles=1 requiredCycles=8" do
    throw s!"bad RF diagnostic: {msg}"
  let overhang : UserBlock rack Γ := .seq (.wait (.fixed 10·us)) <|
    .lead (.fixed 5·us) (.seq (.wait (.fixed 6·us)) (.emit (.edge marker true)))
  let advanced ← overhang.compile
  let b ← s.bind [("width",.duration 3·us), ("delay",.duration 1·us),
    ("f",.frequency 2·MHz), ("a",.amplitude 0.5·FS)]
  let delayed := advanced.bind b
  unless delayed.trace.cursor == 10·us && delayed.latestEffect == some 11·us &&
      delayed.duration == 11·us + 4·ns do throw "missing overhang from scoped lead"
  let d ← s.duration "delay"
  let same ← (Block.par (.wait (w + d - d) : UserBlock rack Γ) (.wait w)).compile
  unless same.trace.cursor.before w && w.before same.trace.cursor do throw "unstable equal cursors"

private def linearAdmission : Except String Unit := do
  let s ← Schema.create [⟨"d",.duration 2·us,.duration 6·us⟩]
  let Γ : Scope := {schema := s}
  let d ← Expr.parameter Γ "d" .duration
  let sibling : RfChan rack := .onPort 1 .full 2 1
  let overlap : Builder rack Γ Unit := do
    carrier.set 1·MHz 0.25·FS
    wait 1·us
    par
    | carrier.rampFreqFor 4·MHz d
    | wait 1·us
      sibling.set 3·MHz 0.1·FS
  let .error "board 1: mid-ramp PAR_UPD would capture a live sibling SBG" := Builder.prepare overlap 0 rfl
    | throw "unprotected mid-ramp sibling"
  let separate : Builder rack Γ Unit := do
    carrier.set 1·MHz 0.25·FS
    wait 1·us
    carrier.rampFreqFor 4·MHz d
    wait 1·us
    carrier.rampAmpFor 0·FS d
  discard (Builder.prepare separate 0 rfl)

private def cuts (s : Schema) : Except String Unit := do
  let pin : TrigIn rack := {board := 0, source := .gpio 0}
  let idle : UserBlock rack {schema := s} := .wait (.fixed 1·us)
  let checkCut (cut : EventSource rack) (expected : Bool) := do
    let host : Program rack {schema := s} := .sync idle cut (.last idle)
    let point : CompileM rack Unit := CompileM.waitForCut cut
    unless (Program.compile (r := rack) (s := s) 0 rfl host).toOption.isSome == expected &&
        (point.runRTProgram (master := some 0)).toOption.isSome == expected do
      throw "inconsistent coherent wait admission"
  let illegal : Program rack {schema := s} :=
    .last (.located ⟨"cuts",4,8⟩ (.stage "bad" (.emit (.sync (.trigger pin)))))
  let .error "cuts:4-8: [bad] synchronization in a rigid scope" :=
      illegal.compile (0 : BoardId rack) rfl | throw "lost the source location of a rejected cut"
  let staged : Builder rack {schema := s} Unit := do
    stage "outside" do
      waitTrigger pin
      stage "inside" do
        waitTrigger pin
        wait 1·us
        Builder.stamp "resumed"
  let (_,chain) ← staged.prepare 0 rfl
  let .sync a (.trigger _) (.sync b (.trigger _) (.last c)) := chain.epochs
    | throw "adjacent decisions lost an empty epoch"
  unless a.trace.events.isEmpty && b.trace.events.isEmpty &&
      a.trace.cursor.upper == 0 && b.trace.cursor.upper == 0 &&
      c.trace.cursor.lower == 1·us && c.trace.cursor.upper == 1·us do
    throw "an empty epoch inherited time"
  checkCut (.trigger pin) true
  checkCut (.message ⟨0,8191⟩) true
  checkCut (.message ⟨0,8192⟩) false
  checkCut (.message ⟨1,0⟩) false
  checkCut (.trigger {board := 1, source := .gpio 0}) false
  checkCut (.edge pin true none) false

def check : IO Unit := IO.ofExcept do
  let s ← Schema.create [⟨"width", .duration 3·us, .duration 8·us⟩,
                         ⟨"delay", .duration 1·us, .duration 2·us⟩]
  cuts s
  linearAdmission
  coldPacket
  captureLayout
  mixed
  variableGate s
  scopes s
  grouping s
  reversedDelays
  negative s

end Tests.TemplateIsland
