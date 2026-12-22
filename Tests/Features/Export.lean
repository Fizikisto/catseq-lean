import Tests.Probes
import Tests.MinimalClosedLoop

namespace Tests.Features.Export
open Lean RTMQ.Spec RTMQ.IR CatSeq

private def orFail (r : Except String α) : IO α :=
  match r with
  | .ok value => pure value
  | .error message => throw (IO.userError message)

private def verifyExport (artifact : LinkedArtifact rig dom) (j : dom.Index)
    (out : System.FilePath) (link : String) : IO Unit := do
  Artifact.exportArtifact artifact j out
  let manifest ← orFail (Json.parse (← IO.FS.readFile (out / "manifest.json")))
  let param ← orFail (manifest.getObjValAs? Nat "param")
  let boards ← orFail (manifest.getObjValAs? (Array Json) "boards")
  unless param == dom.param j && boards.size == rig.boards.size do
    throw (IO.userError "artifact parameter or board count mismatch")
  for i in List.finRange rig.boards.size do
    let row := boards[i.val]!
    let file ← orFail (row.getObjValAs? String "binFile")
    let count ← orFail (row.getObjValAs? Nat "wordCount")
    let digest ← orFail (row.getObjValAs? String "sha256")
    let sync ← orFail (row.getObjVal? "sync")
    let kind ← orFail (sync.getObjValAs? String "link")
    let bytes ← IO.FS.readBinFile (out / file)
    let ws : Array Word := (Array.range (bytes.size/4)).map fun n =>
      ([0,1,2,3] : List Nat).foldl (fun (w : Word) k =>
        (w <<< 8) ||| BitVec.ofNat 32 bytes[n*4+k]!.toNat) 0
    unless bytes.size == count*4 && ws == artifact.imagesAt j i &&
        Probes.sha256Hex ws == digest && kind == (if i == artifact.fab.master then "master" else link) do
      throw (IO.userError s!"artifact mismatch on board {i.val}")


def check : IO Unit := do
  Probes.checkGolden
  let ttl ← orFail MinimalClosedLoop.ttlArtifact
  IO.FS.withTempDir fun out => do
    verifyExport MinimalClosedLoop.linked 0 (out / "rt") "rtlink"
    verifyExport ttl 0 (out / "ttl") "ttlTrigger"
  let binDir := (← IO.appPath).parent.getD "."
  let pulse := binDir / "rtmqPulse"
  let candidate := binDir / ".." / ".." / ".." / "tools" / "scan_test.py"
  let script := if ← candidate.pathExists then candidate else System.FilePath.mk "tools/scan_test.py"
  let result ← IO.Process.output {cmd := "python3", args := #["-B", script.toString, "--binary", pulse.toString]}
  IO.print result.stdout
  IO.eprint result.stderr
  unless result.exitCode == 0 do
    throw (IO.userError s!"Python regression exited with {result.exitCode}")

end Tests.Features.Export
