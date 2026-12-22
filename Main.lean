import Tests.Probes
import Examples.ClosedLoop

open Lean RTMQ.Spec RTMQ.IR RTMQ.Lowering CatSeq
open Examples.ClosedLoop

private def jsonResult : Except String Json → Json
  | .ok row => row
  | .error message => Json.mkObj [("error",toJson message)]

private def index (width : Nat) : Except String wide.Index :=
  if h : wide.first ≤ width ∧ width ≤ wide.first + wide.span then .ok ⟨width-wide.first,by
    change width - wide.first < wide.span + 1
    omega⟩
  else .error s!"outsideDomain: {width} is outside [{wide.first}, {wide.first+wide.span}]"

-- The route declares bounds in core cycles relative to a joint's entry.
-- RTLink setup is SFS/CHI/CLO/RSM, with the send at FRM.PL1 (slot 10).
private def parseRoute (raw : String) : Except String (BroadcastPlan rig) := do
  let json ← Json.parse raw
  let dst ← json.getObjValAs? Nat "dst"
  let tag ← json.getObjValAs? Nat "tag"
  let receiverLag ← json.getObjValAs? Nat "receiverLag"
  let senderLead ← json.getObjValAs? Nat "senderLead"
  let transit ← json.getObjValAs? Nat "transit"
  let release ← json.getObjValAs? Nat "release"
  if dst ≥ 2^16 then throw "route destination must fit in 16 bits"
  if transit == 0 then throw "noncausal route: transit must be positive"
  if receiverLag+senderLead+transit+release ≥ 2^32 then
    throw "clockRange: route timing does not fit in 32 bits"
  let route : BarrierRoute := ⟨.rtlink,{},receiverLag,senderLead,transit,release⟩
  for phase in [BarrierPhase.initial, .steady] do
    let label := if phase == .initial then "initial" else "steady"
    if receiverLag+4 > route.budget.limit phase then
      throw s!"arming cutoff: {label} route exceeds its receiver budget"
  unless Barrier.ValidBarrierRoute route .steady .wake 4 10 do
    throw "earlyWake: route may arrive before the receiver is armed"
  if h : tag < 8192 then
    return fabric (.rwg .basic) route (BitVec.ofNat 32 dst) ⟨tag,h⟩
  throw "route tag must fit in 13 bits"

-- Work in instruction steps even when a timer advances the clock by many cycles.
-- Earliest external wake removes the unbounded time spent waiting for the input.
private def maxCycles (image : Array Word) : Except String Nat := do
  let mut state : NodeState MasterExt :=
    {ext := {board := {ttl := 1, dio := #v[255,0,1,0]}}}
  for _ in [:3*image.size] do
    let some next := runImage image 1 state | throw "closed-loop timing replay failed"
    state := next
    if let some t := state.holdAt then
      if state.rsm == 0 then
        if t ≥ 2^32 then throw "clockRange: shot timing does not fit in 32 bits"
        return t
      if state.rsm == 0x80 then
        state := {state with ext := {state.ext with board :=
          {state.ext.board with extTtlIn := fun cycle => if cycle == t then 1 else 0}}}
        let some next := triggerGpioWakeup state t | throw "external trigger timing replay failed"
        state := next
  throw "closed-loop image did not reach its terminal hold"

private def closedLoopJson (j : wide.Index) (fab : BroadcastPlan rig) : Except String Json := do
  let artifact ← closedLoop fab
  let images := artifact.imagesAt j
  let cycles ← maxCycles (images fab.master)
  let boards := (List.finRange rig.boards.size).map fun i =>
    let kind := Artifact.kindName rig.boards[i].kind
    Json.mkObj [("boardId",toJson i.val),("kind",toJson kind),
      ("words",toJson ((images i).map BitVec.toNat))]
  return Json.mkObj [("maxCycles",toJson cycles),("boards",toJson boards)]

private def exportJson (result : Except String (LinkedArtifact r wide)) (j : wide.Index)
    (path : String) : IO (Except String Json) := do
  match result with
  | .error message => return .error message
  | .ok artifact =>
    Artifact.exportArtifact artifact j path
    return .ok (Artifact.renderManifestJson artifact j)

private def dispatch (args : List String) : IO (Except String Json) := do
  let mode :: arg :: rest := args | return .error "expected a mode and unsigned integer parameter"
  let some n := arg.toNat? | return .error "expected an unsigned integer parameter"
  try
    if mode.startsWith "hw-" && rest.isEmpty then
      return (Tests.Probes.compile mode n).map fun words =>
        Json.mkObj [("words",toJson (words.map BitVec.toNat))]
    let .ok j := index n | return (index n).map (fun _ => Json.null)
    match mode, rest with
    | "closed-loop", [] => return .error "missing route: closed-loop requires --route with explicit timing bounds"
    | "closed-loop", ["--route",path] =>
      let raw ← IO.FS.readFile path
      return (parseRoute raw).bind (closedLoopJson j)
    | "artifact", [path] => exportJson (closedLoop loopFabric) j path
    | "artifact-ttl", [path] => exportJson ttlArtifact j path
    | _, _ => return .error "expected a hardware probe, closed-loop, artifact, or artifact-ttl request"
  catch e => return .error e.toString

private def batch : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let args := line.splitOn " " |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    let args := match args with
      | "closed-loop" :: width :: "--route" :: (path@(_ :: _)) =>
        ["closed-loop",width,"--route",String.intercalate " " path]
      | _ => args
    output.putStrLn (jsonResult (← dispatch args)).compress

def main (args : List String) : IO UInt32 := do
  if args == ["batch"] then
    batch
    return 0
  let result ← dispatch args
  IO.println (jsonResult result).compress
  return if result.isOk then 0 else 1
