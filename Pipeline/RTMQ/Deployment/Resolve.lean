import Pipeline.RTMQ.Deployment.Plan
import CatSeq.Analysis.Transport
import CatSeq.Analysis.LocalDataflow

namespace CatSeq.DeploymentPlan
open RTMQ.IR Source
variable {r : Rig}

inductive Site (r : Rig) where
  | primary
  | receiver (link : CommandLink r)

def Site.members (p : DeploymentPlan r) : Site r → List (BoardId r)
  | .primary => p.primary.members
  | .receiver link => [link.target]

structure Resolution (p : DeploymentPlan r) (c : Callable r ps ts) where
  private mk ::
  use : ExecutionUse r
  exactUse : c.execution = .ok use
  site : Site r
  covered : ∀ n ∈ use.boards, n ∈ (site.members p).map Fin.val

theorem Resolution.active {p : DeploymentPlan r} {c : Callable r ps ts} (res : Resolution p c)
    (i : Nat) (used : i ∈ res.use.boards) :
    ∃ b ∈ res.site.members p, b.val = i := List.mem_map.mp (res.covered i used)

/-- Empty resource sets stay in caller context. An explicit compute target
    can add a requirement but cannot select a remote computation. -/
private def resolveUse (p : DeploymentPlan r) (c : Callable r ps ts) (remote : Bool)
    (use : ExecutionUse r) (huse : c.execution = .ok use) :
    Except String (Resolution p c) := do
  for w in use.wires do
    if p.links.any (fun link => link.endpoints.contains w) then throw "CALL uses command pin"
  if h : ∀ n ∈ use.boards, n ∈ p.primary.members.map Fin.val then
    return ⟨use,huse,.primary,h⟩
  unless remote && use.deliveries.isEmpty do throw "unsupported remote operation"
  unless ps.isEmpty && ts.isEmpty do throw "remote CALL requires specialized arguments and no return data"
  for link in p.links do
    if h : ∀ n ∈ use.boards, n ∈ [link.target].map Fin.val then
      c.checkLocalReads link.target
      return ⟨use,huse,.receiver link,h⟩
  throw "CALL spans independent domains, uses inactive resources or lacks a route"

/-- Publication has a provider but no caller site. -/
def resolve (p : DeploymentPlan r) (c : Callable r ps ts) (remote : Bool) :
    Except String (Resolution p c) :=
  match huse : c.execution with
  | .error e => .error e
  | .ok use => p.resolveUse c remote use huse

def classify (p : DeploymentPlan r) (gate : Transport.Fixed r (arguments []) .deployment) :
    Except String (Site r) := do
  match gate with
  | .published c =>
    let [link] := p.links.filter (·.target == c.board) | throw "missing receiver link"
    return .receiver link
  | .candidate c remote use ok => return (← p.resolveUse c remote use ok).site
  | .empty => return .primary
  | .active i =>
    unless p.primary.participates i do throw "compute requires active caller target"
    return .primary

end CatSeq.DeploymentPlan
