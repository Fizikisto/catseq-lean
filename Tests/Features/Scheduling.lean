import Tests.Scheduling
import Tests.SchedulerCheckpointA
import Tests.SchedulerCheckpointB
import Tests.SchedulerCheckpointC
import Tests.SchedulerCheckpointD
import Tests.Template
import Tests.SourceExpr
import Tests.TemplateIsland
import Tests.Host
import Tests.HostDevices
import Tests.Lowering
import Tests.DeviceHistory
import Tests.Conversion
import Tests.Refinement
import Tests.SourceHistory
import Tests.Fragments.Reference
import Tests.Fragments.Contracts
import Tests.Fragments.Link
import Tests.Fragments.Metadata
import Tests.Fragments.Parity

namespace Tests.Features.Scheduling

def check : IO Unit := do
  Tests.Scheduling.check
  SchedulerCheckpointA.check
  SchedulerCheckpointB.check
  SchedulerCheckpointC.check
  SchedulerCheckpointD.check
  Template.check
  SourceExpr.check
  TemplateIsland.check
  Host.check
  HostDevices.check
  Lowering.check
  DeviceHistory.check
  Conversion.check
  Refinement.check
  Fragments.check
  Fragments.Contracts.check
  Fragments.Link.check
  Fragments.Metadata.check
  Fragments.Parity.check

end Tests.Features.Scheduling
