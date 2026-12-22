import RTMQ.Spec.HwProfile

namespace RTMQ.Storage
open RTMQ.Spec

/-- Coherent node storage. Flex has its own addressing limits. -/
abbrev frameCount := 8192
abbrev FrameTag := Fin frameCount
abbrev ScratchIndex := Fin (2 * frameCount)

def circularInputWords := 4096
def driverTextLimit := ichCapacity - circularInputWords

theorem input_partition : driverTextLimit + circularInputWords = ichCapacity := by decide

end RTMQ.Storage
