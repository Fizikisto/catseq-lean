import Tests.FrontendImports
import Tests.FrontendV41
import Tests.FrontendV42
import Tests.ErgonomicDslV44
import Tests.Offset
import Tests.Sequence
import Tests.Entry
import Tests.SampledRamp
import Tests.Negative
import Tests.ManualExamples

namespace Tests.Features.Sequencing

def check : IO Unit := do
  FrontendV41.check
  FrontendV42.check
  ErgonomicDslV44.check
  Offset.check
  SequenceTest.check
  Entry.check
  SampledRamp.check

end Tests.Features.Sequencing
