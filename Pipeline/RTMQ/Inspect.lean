import Scheduling.Timeline
import Conversion.CatSeqToRTMQ.Host.Schedule
import Pipeline.RTMQ.Artifact

namespace CatSeq
open Lean RTMQ.Spec RTMQ.IR

/-- Opt-in pass trace in ticks. Source events are in program order. Each
board lists the placed packets in issue order, including merged writes.
Signed offsets are relative to the logical origin of the current epoch.
Physical times include the origin but exclude startup and synchronization. -/
def renderSchedule (schedule : Source.Schedule r s) (binding : Template.Binding s) : String :=
  String.intercalate "\n" (epochs 0 schedule.epochs)
where
  island (epoch : Nat) (a : Source.Island r s) : List String := Id.run do
    let origin := (a.origin.eval binding).cycles
    let cursor := (a.trace.cursor.eval binding).cycles
    let finish := origin + (a.finish.eval binding).cycles
    let mut rows := [s!"epoch={epoch} origin={origin} cursor={cursor} finish={finish}"]
    for (event, time) in a.trace.events do
      let tick := (time.eval binding).cycles
      match event with
      | .stamp name => rows := s!"stamp {name} tick={tick}" :: rows
      | .widthCall p _ width reentry =>
        rows := s!"call {p.symbol} tick={tick} board={p.board.val} width={(width.eval binding).cycles} rearm={reentry}" :: rows
      | .device op =>
        let access := op.access
        let offset := r.boards[op.board].issueOffset tick access.channel access.gpioRead
          access.pathDelay.cycles.toNat
        let label := match op with
          | .ttl _ (.lit high) => s!"ttl level={high}"
          | .rf _ (.set ..) => "rf.set"
          | .rf _ (.update _) => "rf.update"
          | _ => "device"
        rows := s!"source {label} tick={tick} board={op.board.val} channel={access.channel} offset={offset}" :: rows
      | _ => continue
    for i in List.finRange r.boards.size do
      for p in a.boards i do
        let offset := (p.issue.eval binding).cycles
        let issue := origin + offset
        let words := (p.bind binding).words.map fun w => (encode w).toNat
        rows := s!"packet board={i.val} offset={offset} start={issue - p.prep} issue={issue} words={words}" :: rows
    return rows.reverse
  epochs (n : Nat) : Source.Epochs r (Source.Island r s) → List String
    | .last a => island n a
    | .sync a _ rest => island n a ++ epochs (n+1) rest

structure Timeline where
  events : List (Nat × ObsEvent)
  stages : List Json
  summary : String

private def stageInfo (board cycle : Nat) : (k : BoardKind) → IslandOp k → Option Json
  | .rwg _, .peripheral (.rwgStage i t) =>
    let timing := [("board", toJson board), ("deadlineCycle", toJson cycle),
      ("cycle", toJson cycle), ("ps", toJson (4000 * cycle)), ("sbg", toJson i.val)]
    let names := ["pof", "fte", "ft0", "ft1", "ft2", "ft3", "ape", "ap0", "ap1", "ap2", "ap3"]
    let registers := names.zip (t.rows.toList.map fun w => toJson w.toNat)
    some (Json.mkObj (timing ++ registers))
  | _, _ => none

/-- Board-local issue times, including calibrated compensation. Stage times are deadlines. -/
def inspectIsland (m : RigidIsland r d) (j : d.Index) (initial : BoardId r → IslandObservation)
    (start : BoardId r → Nat := fun _ => 0) : Except String Timeline := do
  let mut events := []
  let mut stages := []
  for i in List.finRange r.boards.size do
    let some obs := m.projectAt j i (start i) {(initial i) with trace := []}
      | throw "invalid projection"
    events := events ++ obs.trace.reverse.map (i.val, ·)
    for s in m.sites i do
      let desc := r.boards[i]
      let desired := m.lead + s.desired.eval (d.param j)
      let cycle := start i + (desired - (desc.trigSkew + desc.outputDelay s.channel))
      stages := stages ++ (stageInfo i.val cycle desc.kind s.op).toList
  return ⟨Scheduling.Placement.byDeadline (fun e => e.2.cycle) events, stages, "rigid island"⟩

def controlSummary : RTProgram r d → String
  | .island _ => "island"
  | .seq a b => controlSummary a ++ " then " ++ controlSummary b
  | .constBranch a b => s!"branch ({controlSummary a}) ({controlSummary b})"
  | .repeatUntil n b => s!"retry {n} ({controlSummary b})"
  | .resyncBarrier .. => "barrier"
  | .waitExtTrigger _ => "trigger"
  | .waitScpData _ => "scpData"
  | .masterCall n _ => s!"masterCall {n}"

/-- Elastic paths have separate island origins. Supply measured starts and entry latches
    for absolute timelines. A retry body appears once as a template. -/
def inspectArtifact (artifact : LinkedArtifact r d) (j : d.Index)
    (entry : String → BoardId r → IslandObservation)
    (start : String → BoardId r → Nat := fun _ _ => 0) :=
  let rec visit (path : String) : RTProgram r d → Except String (List Timeline)
    | .island m => do
      let t ← inspectIsland m j (entry path) (start path)
      return [{t with summary := path ++ " in " ++ controlSummary artifact.rtProgram}]
    | .seq a b => do
      return (← visit (path ++ "/first") a) ++ (← visit (path ++ "/next") b)
    | .constBranch a b => do
      return (← visit (path ++ "/yes") a) ++ (← visit (path ++ "/no") b)
    | .repeatUntil _ b => visit (path ++ "/body") b
    | _ => pure []
  visit "root" artifact.rtProgram

private def signal (i : Nat) (e : ObsEvent) :=
  s!"b{i}_reg{e.addr.toNat}" ++ (e.bank.map (fun n => s!"_ch{n}")).getD ""

def renderAsciiTimeline (t : Timeline) := String.intercalate "\n" <|
  [t.summary, "cycle time_ns board/register mask value"] ++ t.events.map fun (i, e) =>
    s!"{e.cycle} {4*e.cycle} {signal i e} {e.mask.toNat} {e.value.toNat}"

def renderTimelineJson (t : Timeline) : Json :=
  let event (e : ObsEvent) := Json.mkObj [
    ("cycle", toJson e.cycle), ("ps", toJson (e.cycle * 4000)), ("addr", toJson e.addr.toNat),
    ("bank", toJson e.bank), ("mask", toJson e.mask.toNat), ("value", toJson e.value.toNat)]
  let boards := (t.events.map Prod.fst).eraseDups.map fun i =>
    let events := t.events.filterMap fun (b, e) => if b == i then some (event e) else none
    Json.mkObj [("board", toJson i), ("events", toJson events)]
  Json.mkObj [("control", toJson t.summary), ("stages", toJson t.stages), ("boards", toJson boards)]

def renderVcd (t : Timeline) : String := Id.run do
  let mut lines := ["$timescale 1ps $end"]
  for i in (t.events.map Prod.fst).eraseDups do
    lines := lines ++ [s!"$scope module board_{i} $end"]
    let signals := t.events.filterMap fun (b, e) => if b == i then some (signal i e) else none
    for name in signals.eraseDups do
      lines := lines ++ [s!"$var wire 32 {name} {name} $end"]
    lines := lines ++ ["$upscope $end"]
  lines := lines ++ ["$enddefinitions $end"]
  let mut prev := none
  for (i, e) in t.events do
    if prev != some e.cycle then lines := lines ++ [s!"#{e.cycle*4000}"]
    prev := some e.cycle
    let bits := String.ofList <| (List.range 32).reverse.map fun n =>
      if e.value.getLsbD n then '1' else '0'
    lines := lines ++ [s!"b{bits} {signal i e}"]
  return String.intercalate "\n" lines ++ "\n"

def exportVcd (t : Timeline) (file : System.FilePath) := IO.FS.writeFile file (renderVcd t)

def exportTimelineJson (t : Timeline) (file : System.FilePath) :=
  IO.FS.writeFile file (renderTimelineJson t).pretty

end CatSeq
