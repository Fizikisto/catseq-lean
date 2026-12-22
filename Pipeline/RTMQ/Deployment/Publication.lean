import Pipeline.RTMQ.Deployment.Receiver
import Pipeline.RTMQ.Installation.Artifact

namespace CatSeq.DeploymentPlan
open Source RTMQ.IR RTMQ.Spec
variable {r : Rig} {p : DeploymentPlan r}

/-- All bounds are ticks in the caller's grid. The delay envelope includes
    propagation, release and drift through the final observation and rearm.
    Sample error is relative to the received first edge, not absolute delay. -/
structure Calibration where
  earliest : Nat
  latest : Nat
  sampleEarly : Nat
  sampleLate : Nat
  allowEarly : Nat
  allowLate : Nat
  deriving DecidableEq

abbrev Configure (r : Rig) := BoardId r → Except String (ReceiverConfig r × Calibration)

/-- Public order belongs to the provider. Private helpers are ordinary
definitions outside this list. No task table is involved. -/
structure Export (r : Rig) where
  symbol : Lean.Name
  function : Callable r [] []

open Lean (Json toJson)

private def describe : FunctionBody r → Except String (List (Json × String))
  | .stage _ b | .located _ b => describe b
  | .wait t => pure (if t.lower == 0 then [] else [(toJson ("wait",t.lower.cycles), s!"wait {t.lower.cycles}")])
  | .seq x y => do return (← describe x) ++ (← describe y)
  | .emit (.memory (.load obj index serial)) => do
    let slot := match index with
      | .fixed i => toString i
      | .current _ => "iteration"
    return [(toJson ("load",obj.id,obj.size,slot,serial),
      s!"read buffer {obj.id}[{slot}] into value {serial}")]
  | .emit (.commitDA8 writes) => do
    let lanes ← writes.mapM fun (out,x) => do
      let value ← match x with
        | .lit v => pure (toJson ("constant",v.toNat),toString v.toNat)
        | .result id => pure (toJson ("value",id.serial),s!"value {id.serial}")
        | _ => throw "unsupported DA8 export expression"
      pure ((out.lane.val,value.1),s!"lane {out.lane.val} = {value.2}")
    return [(toJson ("latch",lanes.map Prod.fst),"latch " ++ String.intercalate ", " (lanes.map Prod.snd))]
  | .loop k (some dt) _ x => do
    let some n := k.count? | throw "missing trip count"
    let body ← describe x
    return [(toJson ("loop",n,dt.cycles,body.map Prod.fst),
      s!"repeat {n} times every {dt.cycles} ticks ({String.intercalate ", " (body.map Prod.snd)})")]
  | _ => throw "unsupported exported effect"

structure Service (r : Rig) where
  private mk ::
  command : CommandImport r
  timing : ServiceTime
  contract : Json
  effects : List String

/-- Publication seals the linked receiver, calibration and derived contracts together.
    A change to any of them requires a new publication. -/
structure Channel (r : Rig) where
  private mk ::
  receiver : Receiver r
  calibration : Calibration
  services : List (Service r)

def Channel.exports (ch : Channel r) := ch.services.map (·.command)

structure Published (p : DeploymentPlan r) where
  private mk ::
  channel : Channel r
  package : Install.Package r

def publish (p : DeploymentPlan r) (exports : List (Export r)) (cfg : Configure r)
    (data : List (Install.Section r)) : Except String (Published p) := do
  unless (exports.map (·.symbol)).Nodup do throw "duplicate public symbol"
  let rows ← exports.mapM fun e => do
    if e.symbol.getPrefix.isAnonymous then throw "unqualified command"
    let resolved ← p.resolve e.function true
    let .receiver link := resolved.site | throw "expected remote command"
    let b := (← e.function.body).region
    return (link,b,resolved.use,← e.function.duration,← describe b)
  let (link,_) :: _ := rows | throw "empty Controller interface"
  unless rows.all (·.1 == link) do throw "one Controller per receiver"
  let table ← FunctionTable.publish link (rows.map (·.2.1))
  let (settings,cal) ← cfg link.target
  unless cal.earliest ≤ cal.latest && RTMQ.Assembly.ClockData.fits cal.sampleEarly cal.sampleLate do
    throw "invalid command calibration"
  let rx ← table.compile settings
  let pkg ← Install.link p.addresses [rx.entry] data
  let services ← (exports.zip rows).zipIdx.mapM fun ((e,_,_,use,duration,effects),i) => do
    let some timing := rx.times[i]? | throw "incomplete service timing"
    let some code := (List.finRange 16)[i]? | throw "missing command number"
    unless timing.call.duration == duration.cycles do throw "source duration disagrees with implementation"
    let contract := Json.mkObj [
      ("profile",toJson "clock-data.v1"),("symbol",toJson e.symbol.toString),
      ("board",toJson link.target.val),("effects",toJson (effects.map Prod.fst)),
      ("duration",toJson duration.cycles),("origin",toJson timing.call.origin),
      ("completion",toJson timing.call.completion),("phase",toJson timing.phase),
      ("ready",toJson timing.ready),("calibration",toJson [cal.earliest,cal.latest,
        cal.sampleEarly,cal.sampleLate,cal.allowEarly,cal.allowLate])]
    return Service.mk ⟨e.symbol,link.target,code,duration,use,Install.digest contract⟩ timing
      contract (effects.map Prod.snd)
  return ⟨⟨rx,cal,services⟩,pkg⟩

def Published.lookup (c : Published p) (symbol : Lean.Name) : Except String (CommandImport r) := do
  let some s := c.channel.services.find? (·.command.symbol == symbol) | throw "unpublished command"
  return s.command

end CatSeq.DeploymentPlan
