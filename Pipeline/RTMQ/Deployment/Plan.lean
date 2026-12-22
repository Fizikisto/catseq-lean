import CatSeq.Dialect.Device.Channel
import RTMQ.Profile.Address

namespace CatSeq
open RTMQ.IR

/-- Wiring for a directed command channel. Low and unshifted on the sender.
    Pin ownership is checked independently of transport node numbers. -/
structure CommandLink (r : Rig) where
  clock : TtlOut r
  data : TtlOut r
  clockIn : TrigIn r
  dataIn : TrigIn r
  deriving DecidableEq

variable {r : Rig}

def CommandLink.target (l : CommandLink r) := l.clockIn.board

def CommandLink.endpoints (l : CommandLink r) : List (WireEndpoint r) :=
  [l.clock.endpoint,l.data.endpoint,.input l.target l.clockIn.source,
    .input l.dataIn.board l.dataIn.source]

private def domainsAt (domains : List (SyncFabric r)) (i : BoardId r) :=
  domains.filter (·.participates i)

structure DeploymentPlan (r : Rig) where
  private mk ::
  addresses : AddressMap r
  primary : SyncFabric r
  others : List (SyncFabric r)
  links : List (CommandLink r)
  disjoint : ∀ i, (domainsAt (primary :: others) i).length ≤ 1

namespace DeploymentPlan

def owner (p : DeploymentPlan r) (i : BoardId r) : Option (SyncFabric r) :=
  (domainsAt (p.primary :: p.others) i).head?

theorem owner_of_member (p : DeploymentPlan r) {f : SyncFabric r} {i : BoardId r}
    (active : f ∈ p.primary :: p.others) (member : f.participates i) :
    p.owner i = some f := by
  have h : f ∈ domainsAt (p.primary :: p.others) i := List.mem_filter.mpr ⟨active,member⟩
  have bound := p.disjoint i
  unfold owner
  generalize domainsAt (p.primary :: p.others) i = fs at *
  match fs with
  | [] => simp at h
  | [_] => simp_all
  | _ :: _ :: _ => simp at bound

theorem unique_owner (p : DeploymentPlan r) {f g : SyncFabric r} {i : BoardId r}
    (a : f ∈ p.primary :: p.others) (b : g ∈ p.primary :: p.others)
    (hf : f.participates i) (hg : g.participates i) : f = g :=
  Option.some.inj ((p.owner_of_member a hf).symm.trans (p.owner_of_member b hg))

private def barrierPins : SyncFabric r → List (WireEndpoint r)
  | .single _ => []
  | .coordinated bus =>
    if bus.receivers.any (·.2.link == .ttlTrigger) then [.output bus.master bus.pulsePin.val]
    else []

def check (addresses : AddressMap r) (primary : SyncFabric r)
    (others : List (SyncFabric r)) (links : List (CommandLink r)) :
    Except String (DeploymentPlan r) := do
  let domains := primary :: others
  unless (links.map CommandLink.target).Nodup do throw "ambiguous receiver route"
  unless (domains.flatMap barrierPins ++ links.flatMap CommandLink.endpoints).Nodup do
    throw "shared command or barrier pin"
  for f in domains do
    if let .coordinated bus := f then
      for (i,route) in bus.receivers do
        if route.link == .rtlink && !addresses.sameBus bus.master i then
          throw "RTLink crosses address spaces"
      if bus.receivers.any (·.2.link == .rtlink) &&
          addresses.aliasesNode bus.master bus.destination then
        throw "broadcast destination aliases a physical node"
  for link in links do
    unless r.boards[primary.leader].kind = .master do throw "command source requires Master"
    for pin in [link.clock,link.data] do
      unless pin.pin.board == primary.leader && !pin.idleLevel && pin.lead == 0 do
        throw "invalid command output"
    unless others.any (fun f => match f with
      | .single i => i == link.target
      | _ => false) do throw "command target requires independent singleton"
    let .flex _ := r.boards[link.target].kind | throw "command target requires Flex"
    for pin in [link.clockIn,link.dataIn] do
      unless pin.board == link.target && pin.preload.isNone && !pin.flush && !pin.readTag do
        throw "invalid command input"
      let .gpio .. := pin.source | throw "command requires GPIO"
  if h : ∀ i, (domainsAt domains i).length ≤ 1 then
    return ⟨addresses,primary,others,links,h⟩
  throw "multiple synchronization domains claim the same board"

end DeploymentPlan
end CatSeq
