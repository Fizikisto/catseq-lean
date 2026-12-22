import RTMQ.Conversion.BoardToSchedule.Peripheral
import Scheduling.Dialect.Problem

namespace RTMQ.Timing
open Spec IR Scheduling

/-- Single-board issue bandwidth and live scratch registers. -/
inductive Resource where
  | issue
  | scratch (reg : Reg)
  deriving DecidableEq

/-- A plan ends at its issue anchor. The target supplies all offsets,
including the release gap after the final instruction. -/
def accessPoint (i : Nat) (p : PeripheralPlan) (a : AccessTime) : Point :=
  ⟨i, (a.cycle : Int) - p.prepare.length⟩

/-- The two source registers of a split mask stay live until the AMK
has consumed both. The first loader owns the pair through issue. -/
def maskLease (reg : Reg) (first issue : Point) : List (Claim Resource) :=
  [reg,reg+1].map fun r => ⟨.scratch r,first,{issue with offset := issue.offset + 1}⟩

/-- Contiguous board plans in source order. Preserve each release-to-use
edge. Stage writes on a port stay ordered through the capturing commit.
Use actual fragments instead when setup has been split across holes. -/
def contracts (k : BoardKind) (plans : List (Window × PeripheralPlan)) : Problem Resource := Id.run do
  let mut claims := []
  let mut edges := []
  let mut releases : List (PeripheralResource × Point) := []
  let mut staged : List (Fin 4 × Point) := []
  for ((_,plan),i) in plans.zipIdx do
    let start : Point := ⟨i,-(plan.prepare.length : Int)⟩
    let issue : Point := ⟨i,0⟩
    claims := ⟨Resource.issue,start,⟨i,1⟩⟩ :: claims
    if let some (_,u,_) := plan.splitMask then
      let lease := maskLease 6 start issue
      claims := (if u.width == 0 then lease.take 1 else lease) ++ claims
    let timing := plan.timing k
    for need in timing.needs do
      for (key,release) in releases do
        if key == need.resource then
          edges := ⟨release,accessPoint i plan need⟩ :: edges
    for release in timing.releases do
      releases := (release.resource,accessPoint i plan release) :: releases
    if let some port := plan.stagePort then
      if let some prev := staged.lookup port then edges := ⟨prev,start⟩ :: edges
      staged := (port,⟨i,1⟩) :: staged
    for port in List.finRange 4 do
      if plan.updatePorts.getLsbD port then
        if let some prev := staged.lookup port then edges := ⟨prev,issue⟩ :: edges
  return { operations := (plans.map Prod.fst).toArray, claims, dependencies := edges }

end RTMQ.Timing
