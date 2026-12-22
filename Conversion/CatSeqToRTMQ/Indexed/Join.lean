import Conversion.CatSeqToRTMQ.Indexed.Time
import CatSeq.Analysis.Parallel

namespace CatSeq.CompileM
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

namespace Parallel

def fork (s : SeqState rig) : SeqState rig :=
  {s with
    priorSites := fun i => s.sites i ++ s.priorSites i
    grids := [], sites := fun _ => [], writes := {}, pdmReads := {}
    newPorts := {}, rf.uses := {}, nodes := [], rigid := true}

/-- Share definitions compiled on the left, but start both arms at the same cursor. -/
def rightEntry (s l : SeqState rig) : SeqState rig :=
  {fork s with env := l.env, families := l.families, compiled := l.compiled, services := l.services}

def checkProtection (writer other : SeqState rig) : Except String Unit := do
  for (e, _) in writer.writes.toList do
    if other.rf.resident.contains e && (writer.shadow.lookup e).any (fun w => w.pdmOpen == some false) then
      throw "parallel switch on a protected RF port"
    -- A bare clobber has no source bound. Only the original protection
    -- can cover it. Concrete minima are checked by RfClaims.join.
    if (writer.rf.uses.lanes.lookup e).join.isNone then
      if let some floor := other.rf.floors.lookup e then
        unless (writer.rf.floors.lookup e).any (· ≥ floor) do
          throw "parallel write with unverified protected tone amplitude"

/-- After conflict checks, take the left shadow and latest anchors, overlay
    right writes, and seed missing protected ports. Combine new obligations
    by union for ports and maximum for amplitude floors. -/
def combine (s l r : SeqState rig) (rf : RfClaims rig) (cursor : Anchor) : SeqState rig :=
  let ports := l.newPorts.overlay r.newPorts
  let inheritPorts (sh : RigShadow rig) := ports.entries.fold (fun acc (e, _) =>
    if acc.contains e then acc else acc.insert e {pdmSource := some 0}) sh
  let (shadow, latest) := r.writes.entries.fold (init := (l.shadow, l.latest)) fun acc (e, _) =>
    (acc.1.insert e ((r.shadow.lookup e).get!), acc.2.insert e ((r.latest.lookup e).get!))
  {s with
    rf := {rf with uses := s.rf.uses.union rf.uses}
    newPorts := s.newPorts.overlay ports
    islandEntryShadow := inheritPorts s.islandEntryShadow,
    latest := latest,
    cursor, cursorLabel := if cursor == l.cursor then l.cursorLabel else r.cursorLabel,
    pdmReads := (s.pdmReads.overlay l.pdmReads).overlay r.pdmReads
    env := r.env
    families := r.families, compiled := r.compiled
    services := r.services
    feedback := l.feedback.map fun left =>
      let right := r.feedback.getD []
      right.take (right.length - (s.feedback.getD []).length) ++ left
    grids := l.grids ++ r.grids ++ s.grids
    sites := fun i => r.sites i ++ l.sites i ++ s.sites i
    writes := (s.writes.overlay l.writes).overlay r.writes
    shadow := inheritPorts shadow}

def frontier (x y : Anchor) : Anchor := ⟨max x.b y.b⟩

/-- Physical clobbers may be wider than the declared logical footprint.
Apply the source conflict rule again to these resolved endpoints. -/
def clobbers (s : SeqState rig) : List (Source.Effect rig) :=
  s.writes.toList.map (fun e => ⟨.wire e.1,.write,.all⟩) ++
  s.pdmReads.toList.map (fun e => ⟨.wire e.1,.read,.all⟩)

def join (s l r : SeqState rig) : Except String (SeqState rig) := do
  Source.Block.checkEffects (clobbers l) (clobbers r)
  let cursor := frontier l.cursor r.cursor
  checkProtection l r
  checkProtection r l
  let claims ← l.rf.join r.rf (some s.rf.wiring)
  return combine s l r claims cursor

end Parallel

/-- A typed transformer error cancels the fork before conflicting branch effects
    can be joined. Both ordinary arms still start at the same source cursor. -/
def parWith (lhs : CompileM rig α) (rhs : CompileM rig β)
    (cancelL : α → Option β) (cancelR : β → Option α) : CompileM rig (α × β) := fun s => do
  let (a, l) ← lhs (Parallel.fork s)
  if let some b := cancelL a then return ((a, b), s)
  let (b, r) ← rhs (Parallel.rightEntry s l)
  if let some a := cancelR b then return ((a, b), s)
  return ((a, b), ← Parallel.join s l r)

def «par» (lhs : CompileM rig α) (rhs : CompileM rig β) : CompileM rig (α × β) :=
  parWith lhs rhs (fun _ => none) (fun _ => none)

scoped infixr:55 " ||| " => «par»

def withBackground (bg : CompileM rig Unit) (fg : CompileM rig α) := Prod.snd <$> «par» bg fg

/-- Fork and join independently projected board actions at the same anchor. -/
def parallelActions (actions : List (CompileM rig Unit)) : CompileM rig Unit :=
  actions.foldr (fun x y => discard («par» x y)) (pure ())

end CatSeq.CompileM

namespace CatSeq
open RTMQ.IR

def CompileM.readPosition : CompileM r LogicalPosition := do
  let s ← get
  let a := s.cursor
  return ⟨s.epoch, ⟨a.b⟩⟩

end CatSeq
