import CatSeq.Artifact
import Pipeline.RTMQ.Concrete
import Lean.Data.Json

namespace CatSeq.Artifact
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Lean

def kindName : BoardKind → String
  | .master => "master"
  | .rwg _ => "rwg"
  | .rsp => "rsp"
  | .flex _ => "flex"

private def binFile (rig : Rig) (i : BoardId rig) : String :=
  s!"board_{i.val}_{kindName rig.boards[i].kind}.bin"

private def endpoint (fab : BroadcastPlan rig) (i : BoardId rig) : Json :=
  if h : i = fab.master then Json.mkObj [("link", toJson "master")]
  else
    let r := fab.route i h
    let timing := [("receiverLag", toJson r.receiverLag), ("senderLead", toJson r.senderLead),
                   ("transit", toJson r.transit), ("release", toJson r.release)]
    let wire := match r.link with
      | .rtlink => [("link", toJson "rtlink"), ("initialBudget", toJson r.budget.initialBudget),
                    ("steadyBudget", toJson r.budget.steadyBudget),
                    ("destination", toJson fab.destination.toNat),
                    ("tag", toJson fab.tag.val)]
      | .ttlTrigger => [("link", toJson "ttlTrigger"), ("pulsePin", toJson fab.pulsePin.val),
                        ("rsm", toJson (128 : Nat)), ("triggerSource", toJson "gpio")]
    Json.mkObj (wire ++ timing)

def renderManifestJson (b : LinkedArtifact rig dom) (j : dom.Index) : Json :=
  let boards := (List.finRange rig.boards.size).map fun i =>
    let words := b.imagesAt j i
    Json.mkObj [("boardId", toJson i.val), ("kind", toJson (kindName rig.boards[i].kind)),
      ("binFile", toJson (binFile rig i)), ("wordCount", toJson words.size),
      ("sha256", toJson (sha256Hex words)), ("sync", endpoint b.fab i)]
  Json.mkObj [("param", toJson (dom.param j)), ("masterBoard", toJson b.fab.master.val),
    ("destination", toJson b.fab.destination.toNat), ("tag", toJson b.fab.tag.val),
    ("pulsePin", toJson b.fab.pulsePin.val), ("boards", toJson boards)]

/-- Export the linked images at one index after checking immediate RWG
writes. The manifest describes the files and sync routes. It carries no
entry states, input evidence or execution certificate. -/
def exportArtifact (b : LinkedArtifact rig dom) (j : dom.Index)
    (outDir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll outDir
  let stage := outDir / ".exporting"
  IO.FS.createDir stage
  try
    for i in List.finRange rig.boards.size do
      let words := b.imagesAt j i
      if rig.boards[i].kind matches .rwg _ then
        IO.ofExcept <| (checkRwgToneWords words).mapError fun e => s!"board {i.val}: {e}"
      IO.FS.writeBinFile (stage / binFile rig i) (wordsBE words)
    IO.FS.writeFile (stage / "manifest.json") ((renderManifestJson b j).pretty ++ "\n")
    let manifest := outDir / "manifest.json"
    if ← manifest.pathExists then IO.FS.removeFile manifest
    for i in List.finRange rig.boards.size do
      let file := binFile rig i
      IO.FS.rename (stage / file) (outDir / file)
    IO.FS.rename (stage / "manifest.json") manifest
  finally IO.FS.removeDirAll stage

end CatSeq.Artifact
