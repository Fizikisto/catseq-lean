import CatSeq.Artifact

namespace Tests
open RTMQ.Spec

/-- Versioned compiler outputs (ADR 11 and ADR 28). Prefix each board
image with its word count to preserve board and invocation boundaries. -/
def checkReference (name expected : String) (images : Array (Array Word)) : Except String Unit := do
  let words := images.flatMap fun im => #[BitVec.ofNat 32 im.size] ++ im
  let actual := CatSeq.Artifact.sha256Hex words
  unless actual == expected do throw s!"{name} machine image drift, got {actual}"

end Tests
