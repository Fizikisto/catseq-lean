import Tests.Flex
import Tests.FlexAssembly
import Tests.FlexCall
import Tests.FlexSelect
import Tests.LocalControl
import Tests.Memory
import Tests.Installation
import Tests.DataCache
import Tests.DA8
import Tests.Pdm
import Tests.CsrHigh
import Tests.SourceOperation
import Tests.RspServo
import Tests.DynamicIoV43

namespace Tests.Features.Boards

def check : IO Unit := do
  SourceOperation.check
  IO.ofExcept Flex.check
  IO.ofExcept FlexAssembly.check
  FlexCall.check
  IO.ofExcept FlexSelect.check
  Memory.check
  Installation.check
  DataCache.check
  IO.ofExcept DA8.check
  IO.ofExcept Pdm.check
  IO.ofExcept CsrHigh.check
  RspServo.check
  DynamicIoV43.check

end Tests.Features.Boards
