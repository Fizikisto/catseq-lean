import RTMQ.Profile.Address
import Pipeline.RTMQ.Artifact
import Conversion.CatSeqToRTMQ.Control.Entry

namespace CatSeq.Install
open Source RTMQ.IR RTMQ.Spec Lean

structure Section (r : Rig) where
  placement : Memory.Placement r
  words : Array Word
  deriving DecidableEq

def Section.ofBuffer (b : Buffer r life n e) (loc : Memory.Location) (xs : Memory.Contents e n) :
    Section r := ⟨⟨b.object,loc⟩,xs.toArray.map (Memory.encodeElement e)⟩

def Section.check (s : Section r) : Except String Unit := do
  let obj := s.placement.obj
  unless s.words.size == obj.size do throw "section size mismatch"
  if obj.element == .dac && s.words.any (·.toNat ≥ 2^20) then throw "invalid DAC encoding"

structure Node (r : Rig) where
  address : PhysicalAddress
  entry : Entry.Compiled r

def Node.board (node : Node r) := node.entry.board

/-- A linked set of local entries. The address map is part of the image
identity. Replaceable input contents have a separate revision. -/
structure Package (r : Rig) where
  private mk ::
  addresses : AddressMap r
  nodes : List (Node r)
  sections : List (Section r)

def link (addresses : AddressMap r) (entries : List (Entry.Compiled r)) (sections : List (Section r)) : Except String (Package r) := do
  let nodes := entries.map fun e => Node.mk (addresses.resolve e.board) e
  unless !nodes.isEmpty && (nodes.map Node.board).Nodup do
    throw "missing or ambiguous installation nodes"
  let nodes := nodes.mergeSort fun a b => a.board.val ≤ b.board.val
  let sections := sections.mergeSort fun a b =>
    let x := a.placement.obj
    let y := b.placement.obj
    x.owner.val < y.owner.val || (x.owner == y.owner && x.id ≤ y.id)
  let ps := sections.map Section.placement
  let boxes := nodes.flatMap (·.entry.mailboxes)
  Memory.checkLayout ps boxes
  for s in sections do
    s.check
    unless nodes.any (fun n => n.board == s.placement.obj.owner &&
      n.entry.placements.contains s.placement) do throw "unbound section"
  for node in nodes do
    for p in node.entry.placements do
      unless ps.contains p do throw "missing section or layout disagreement"
    for (target,addr) in node.entry.routes do
      unless nodes.any (fun n => n.board == target && n.address == ⟨node.address.space,addr⟩) do
        throw "route disagrees with installation"
    for box in node.entry.mailboxes do
      unless nodes.any (fun n => n.board == box.owner && n.entry.mailboxes.contains box) do
        throw "missing mailbox receiver"
  return ⟨addresses,nodes,sections⟩

private def payload (words : Array Word) (full : Bool) : List (String × Json) :=
  [("wordCount",toJson words.size),("sha256",toJson (Artifact.sha256Hex words))] ++
    if full then [("words",toJson (words.map BitVec.toNat))] else []

private def describe (s : Section r) (full : Bool) : Json :=
  let o := s.placement.obj
  let space := match s.placement.location with
    | .dch a => ("byteOffset",toJson a)
    | .scp t => ("firstFrame",toJson t)
  let life := match o.life with | .input => "input" | .mutable => "mutable" | .constant => "constant"
  let ty := match o.element with | .word => "word" | .index => "index" | .dac => "dac"
  Json.mkObj ([("board",toJson o.owner.val),("id",toJson o.id),("element",toJson ty),
    ("lifetime",toJson life),("length",toJson o.size),space] ++
    if !full && o.life == .input then [] else payload s.words full)

private def describeNode (n : Node r) (full : Bool) : Json :=
  let boxes := n.entry.mailboxes.map fun box => (box.owner.val,box.id)
  let routes := n.entry.routes.map fun (i,a) => (i.val,a.val)
  Json.mkObj ([("board",toJson n.board.val),("space",toJson n.address.space),
    ("address",toJson n.address.node.val),
    ("kind",toJson (Artifact.kindName r.boards[n.board].kind)),("mailboxes",toJson boxes),
    ("routes",toJson routes)] ++ payload n.entry.image.words full)

/-- SHA-256 over one big-endian word per UTF-8 octet of the compact
descriptor. Content digests above use the actual big-endian payload. -/
def digest (j : Json) : String :=
  Artifact.sha256Hex (j.compress.toUTF8.data.map fun b => BitVec.ofNat 32 b.toNat)

def Package.identity (p : Package r) : String :=
  digest (Json.mkObj [("nodes",toJson (p.nodes.map (describeNode · false))),
    ("layout",toJson (p.sections.map (describe · false)))])

def inputDigest (sections : List (Section r)) : String :=
  digest (toJson ((sections.filter (·.placement.obj.life == .input)).map fun s =>
    (s.placement.obj.owner.val,s.placement.obj.id,Artifact.sha256Hex s.words)))

/-- Self-contained export, independent of the existing code-only manifest. -/
def Package.render (p : Package r) : Json :=
  Json.mkObj [("format",toJson "catseq.entries.v2"),("installation",toJson p.identity),
    ("inputs",toJson (inputDigest p.sections)),("nodes",toJson (p.nodes.map (describeNode · true))),
    ("sections",toJson (p.sections.map (describe · true)))]

end CatSeq.Install
