import Tests.CompilerOwnership
import Tests.Composed
import Tests.ServiceDelivery
import Tests.DeploymentInstall
import Tests.MultiDomain
import Tests.Placement
import Tests.Receiver
import Tests.ClockData
import Tests.Deployment
import Tests.Controller
import Tests.ControllerRf
import Tests.Bootstrap
import Tests.Reentry
import Tests.Handoff
import Tests.Scanner
import Tests.ControllerModel
import Tests.Recovery
import Tests.Onboard
import Tests.MinimalClosedLoop
import Tests.Parametric
import Tests.HostMaster
import Tests.OnboardMaster
import Tests.OnboardDevices
import Tests.PointExecution
import Tests.PointDevices
import Tests.FeedbackControl
import Tests.BarrierBudget

namespace Tests.Features.RTPrograms

def check : IO Unit := do
  IO.ofExcept Deployment.check
  IO.ofExcept CompilerOwnership.check
  IO.ofExcept ClockData.check
  IO.ofExcept Receiver.check
  IO.ofExcept Placement.check
  IO.ofExcept MultiDomain.check
  IO.ofExcept DeploymentInstall.check
  IO.ofExcept DeploymentInstall.checkReference
  IO.ofExcept Composed.check
  IO.ofExcept ServiceLink.check
  IO.println "Multi-domain Controller replay: shared receiver, 42 latches, clock drift and invalid frames"
  IO.ofExcept Controller.check
  IO.ofExcept ControllerRf.check
  IO.ofExcept Bootstrap.check
  IO.ofExcept ControllerModel.check
  IO.ofExcept Recovery.check
  IO.ofExcept Onboard.check
  IO.ofExcept OnboardMaster.check
  IO.ofExcept OnboardDevices.check
  IO.ofExcept PointDevices.check
  IO.ofExcept FeedbackControl.check
  IO.println "Onboard: nested pulse, immutable Master and RWG images, repeats, TIM and protocol boundaries"
  IO.ofExcept MinimalClosedLoop.checkMissingTrigger
  IO.println "RTProgram: independent feedback witnesses, missing-trigger rejection and symbolic TTL barrier"

end Tests.Features.RTPrograms
