import Pipeline.RTMQ.Deployment.Publication

namespace CatSeq.DeploymentPlan
open Source RTMQ.IR RTMQ.Assembly RTMQ.Lowering

variable {r : Rig}

/-- Relative to the first preparation write, including data setup. -/
structure Window where
  target : Nat
  origin : Nat
  cal : Calibration
  deriving DecidableEq

def Window.accepts (w : Window) (t : Nat) : Prop :=
  w.target ≤ t + w.origin + w.cal.earliest + w.cal.allowEarly ∧
  t + w.origin + w.cal.latest ≤ w.target + w.cal.allowLate

instance (w : Window) (t : Nat) : Decidable (w.accepts t) := by unfold Window.accepts; infer_instance

theorem Window.effect (w : Window) {t : Nat} (ok : w.accepts t) (delay offset : Nat)
    (lo : w.cal.earliest ≤ delay) (hi : delay ≤ w.cal.latest) :
    let actual := t + w.origin + delay + offset
    w.target + offset ≤ actual + w.cal.allowEarly ∧
      actual ≤ w.target + offset + w.cal.allowLate := by
  unfold accepts at ok
  dsimp
  omega

/-- Evidence retained from the selected receiver and its dispatch ABI. -/
structure Demand (r : Rig) where
  private mk ::
  channel : Channel r
  body : FunctionBody r
  command : CommandImport r
  service : ServiceTime
  target : Nat
  published : channel.exports[command.code.val]? = some command
  dispatch : channel.receiver.table.bodies[command.code.val]? = some body
  linked : channel.receiver.times[command.code.val]? = some service

def Demand.code (d : Demand r) := d.command.code

def Demand.abi (d : Demand r) :=
  CallPlan.remote d.command d.service d.service.call d.service.reentry

theorem Demand.selected (d : Demand r) :
    d.channel.exports[d.code.val]? = some d.command ∧
    d.abi.operands = .command d.command ∧ d.abi.use = d.command.use ∧
    d.abi.ready = d.service.ready :=
  ⟨d.published,rfl,rfl,d.service.exactReady.symm⟩

def Demand.link (d : Demand r) := d.channel.receiver.table.link

def Demand.window (d : Demand r) : Window :=
  ⟨d.target,ClockData.quarter + d.abi.timing.origin.toNat + d.abi.entry.phase,d.channel.calibration⟩

def Demand.busy (d : Demand r) :=
  max ClockData.width (ClockData.quarter + d.channel.calibration.latest + d.abi.ready + 1)

structure Transmission (r : Rig) extends Demand r where
  start : Nat
  valid : toDemand.window.accepts start

def Transmission.release (t : Transmission r) := t.start + t.busy

structure Placed (r : Rig) where
  private mk ::
  primary : CompileM r Unit
  frames : List (Transmission r)
  duration : Nat

def demand (channels : List (Channel r)) (target : Nat) (link : CommandLink r)
    (c : CommandImport r) : Except String (Demand r) := do
  let [ch] := channels.filter (·.receiver.table.link == link) | throw "missing or ambiguous receiver"
  let table := ch.receiver.table
  if hit : ch.exports[c.code.val]? = some c then
    match dispatch : table.bodies[c.code.val]?, linked : ch.receiver.times[c.code.val]? with
    | some b, some service => return ⟨ch,b,c,service,target,hit,dispatch,linked⟩
    | _, _ => throw "missing linked command"
  else throw "stale command import"

/-- The same published receiver and command suffice to resolve a
singleton link. The digest may stay opaque throughout this proof. -/
def Demand.ofExport {ch : Channel r} {link : CommandLink r} {c : CommandImport r}
    (target : Nat) (route : (ch.receiver.table.link == link) = true)
    (hit : ch.exports[c.code.val]? = some c)
    (body : ch.receiver.table.bodies[c.code.val]?.isSome)
    (time : ch.receiver.times[c.code.val]?.isSome) :
    {d : Demand r // demand [ch] target link c = .ok d} := by
  refine ⟨⟨ch,(ch.receiver.table.bodies[c.code.val]?).get body,c,
    (ch.receiver.times[c.code.val]?).get time,target,hit,(Option.some_get _).symm,
    (Option.some_get _).symm⟩,?_⟩
  simp only [demand,List.filter_cons,route,ite_true,List.filter_nil,dite_eq_left hit]
  split
  · rename_i b s hb hs
    simp [hb,hs]
    rfl
  · rename_i missing
    exact (missing _ _ (Option.some_get body).symm (Option.some_get time).symm).elim

private def place (d : Demand r) (prev : List (Transmission r)) (duration : Nat) :
    Except String {t : Transmission r // t.toDemand = d} := do
  let ready := prev.foldl (fun t x => if x.link == d.link then max t x.release else t) 0
  let w := d.window
  let t := max ready (w.target - (w.origin + w.cal.earliest + w.cal.allowEarly))
  unless t + ClockData.width ≤ duration do throw "frame outside caller epoch"
  if ok : w.accepts t then return ⟨⟨d,t,ok⟩,rfl⟩
  throw "receiver busy or insufficient preparation before CALL"

/-- Independently check the selected intervals, including both wire setup
    and rearm. The ordering here is the emitted, chronological order. -/
def checkFrames (duration : Nat) : List (Transmission r) → Except String Unit
  | [] => pure ()
  | f :: rest => do
    unless f.start + ClockData.width ≤ duration && f.start + ClockData.width ≤ f.release do
      throw "incomplete frame"
    if rest.any (fun g => f.link == g.link && g.start < f.release) then
      throw "overlapping receiver reservation"
    checkFrames duration rest

def Resolved.requireRigid {p : DeploymentPlan r} (epoch : Resolved p) : Except String Unit := do
  for (ev,_) in epoch.segment.trace.events do
    if ev matches .branch .. then throw "command requires a rigid epoch"

def demands {p : DeploymentPlan r} (channels : List (Channel r)) (epoch : Resolved p) : Except String (List (Demand r)) := do
  epoch.requireRigid
  epoch.remote.mapM fun x => demand channels x.target x.link x.callee

private def reserveFrames (duration : Nat) (prev : List (Transmission r)) :
    (ds : List (Demand r)) → Except String {fs : List (Transmission r) // fs.map Transmission.toDemand = ds}
  | [] => pure ⟨[],rfl⟩
  | d::ds => do
    let ⟨f,h⟩ ← place d prev duration
    let ⟨rest,eq⟩ ← reserveFrames duration (f::prev) ds
    return ⟨f::rest,by simp only [List.map_cons,h,eq]⟩

/-- Schedule an admitted list. The certificate binds it to these exact
imports and to the epoch from which it was extracted. -/
def placeDemands (p : DeploymentPlan r) (channels : List (Channel r)) (epoch : Resolved p)
    (requests : List (Demand r)) (_ : demands channels epoch = .ok requests) :
    Except String (Placed r) := do
  let duration := epoch.segment.trace.cursor.lower.cycles.toNat
  let ⟨frames,_⟩ ← reserveFrames duration [] (chronological (fun x => x.window.target) requests)
  checkFrames duration frames
  let primary : CompileM r Unit := do
    for f in frames do
      for e in f.link.edges f.code do
        CompileM.Core.offset ⟨↑(f.start + e.offset.val)⟩ (CompileM.setTtl e.pin e.level)
    ProgramM.emitPrimary epoch.segment fun i =>
      (epoch.remote.find? (·.row == i)).map (·.callee.symbol.toString)
  return ⟨primary,frames,duration⟩

theorem placed_exact {p : DeploymentPlan r} {channels : List (Channel r)} {epoch : Resolved p}
    {ds : List (Demand r)} {slot : Placed r} {admitted : demands channels epoch = .ok ds}
    (ok : p.placeDemands channels epoch ds admitted = .ok slot) :
    slot.frames.map Transmission.toDemand = chronological (fun x => x.window.target) ds ∧
      checkFrames slot.duration slot.frames = .ok () := by
  unfold placeDemands at ok
  obtain ⟨⟨_,eq⟩,_,ok⟩ := Block.bind_ok ok
  obtain ⟨_,checked,ok⟩ := Block.bind_ok ok
  cases ok
  exact ⟨eq,checked⟩

def placeEpoch (p : DeploymentPlan r) (channels : List (Channel r)) (epoch : Resolved p) :
    Except String (Placed r) :=
  match h : demands channels epoch with
  | .error e => .error e
  | .ok ds => placeDemands p channels epoch ds h

end CatSeq.DeploymentPlan
