import CatSeq.Dialect.Param.Operand
import Conversion.CatSeqToRTMQ.Indexed.Timing
import Conversion.CatSeqToRTMQ.Indexed.Point
import RTMQ.Conversion.FragmentToMachine.Link

namespace CatSeq
open RTMQ.IR RTMQ.Lowering

/-- Compile a closed section once. Read the logical cursor before the
    island normalizes negative anchors and resets it. -/
def compileFragment (name : String)
    (entry : (i : BoardId r) → IslandChecker.State r.boards[i].kind)
    (program : ProgramM r α) : Except String (α × RTMQ.Fragment.Compiled r) := do
  let capture : CompileM r (α × Anchor) := do return (← ProgramM.lower program,← CompileM.currentAnchor)
  let ((value,cursor),.island m,env) ← capture.runRTProgram
    | throw s!"{name}: a fragment must be one rigid island"
  let inputs : IslandChecker.RigInput r := fun i =>
    ⟨(env i).functions,entry i,(env i).callerWidth⟩
  return (value,← (RTMQ.Fragment.compileIsland name m cursor.b inputs).mapError (s!"{name}: " ++ ·))

open Template

/-- Local Host annotations. Only the time expressions retain arithmetic
    structure. An encoded operand can contain an arbitrary Host codec. -/
structure FragmentMetadata (s : Schema) where
  duration : Time s
  stamps : List (String × Time s) := []
  hostWords : List (Operand s RTMQ.Spec.Word) := []

namespace FragmentMetadata
variable {s : Schema}

def keys (x : FragmentMetadata s) : List s.Index :=
  let times := x.duration :: x.stamps.map Prod.snd
  ((times.flatMap fun t => (Operand.affine (s := s) t.ticks).keys) ++
    x.hostWords.flatMap Operand.keys).eraseDups

private def check (x : FragmentMetadata s) : Except String Unit := do
  let zero : Time s := .fixed 0
  unless zero.before x.duration do throw "negative section duration"
  for (name,t) in x.stamps do
    unless zero.before t && t.before x.duration do throw s!"stamp '{name}' crosses a section cut"

def append (x y : FragmentMetadata s) : FragmentMetadata s :=
  ⟨x.duration + y.duration,
   x.stamps ++ y.stamps.map (Prod.map id (x.duration + ·)),
   x.hostWords ++ y.hostWords⟩

def positions (x : FragmentMetadata s) (b : Binding s) : List (String × Duration) :=
  x.stamps.map (Prod.map id (·.eval b))

theorem positions_append (x y : FragmentMetadata s) (b : Binding s) :
    (x.append y).positions b =
      x.positions b ++ (y.positions b).map (Prod.map id (x.duration.eval b + ·)) := by
  simp [positions, append, List.map_map, Function.comp_def, Prod.map]

/-- Check local ranges over the entire schema and bind the three cuts
    to this concrete fill. Host words describe inputs, never ICH edits. -/
def forFill (f : RTMQ.Fragment.Filled r) (b : Binding s)
    (first body last : FragmentMetadata s) : Except String (FragmentMetadata s) := do
  first.check
  body.check
  last.check
  let pair := first.append body
  let all := pair.append last
  unless (first.duration.eval b).cycles == f.bodyOrigin &&
      (pair.duration.eval b).cycles == f.suffixOrigin &&
      (all.duration.eval b).cycles == f.image.boundary.elapsed do
    throw "metadata origins disagree with compiled sections"
  return all

end FragmentMetadata
end CatSeq
