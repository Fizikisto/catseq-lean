import RTMQ.Analysis.Servo
import CatSeq.Dialect.Func.Callable
import Conversion.CatSeqToRTMQ.Device.Shadow
import Conversion.CatSeqToRTMQ.Device.WidthCall
import Conversion.CatSeqToRTMQ.Func.Regions
import RTMQ.Contracts.Environment
import RTMQ.Analysis.LocalObservation
import RTMQ.Dialect.Program.RTProgram
import RTMQ.Conversion.FuncToMachine.RTFuncCompiler

namespace CatSeq
open RTMQ.Spec RTMQ.IR RTMQ.Lowering RTProgramCompiler

abbrev pointDomain : ParamDomain := ⟨0,0⟩

structure Pending (k : BoardKind) where
  due : Anchor
  channel : Nat
  op : IslandOp k
  label : String
  mode : Option OutputMode := none
  authorized : Fin 128 → Bool := fun _ => false
  boundary : CallBoundary := {}
  occupancy : Nat := 1
  pdmInput : Word × Word := (0,0)
  parked : BitVec 4 := 0

namespace CompileM
/-- A registration keeps the checked machine library separately. A user of
the service sees the frame and effects, with no blocks or machine words. -/
structure LocalService (r : Rig) where
  private mk ::
  imported : Option (Source.MasterPulse r)
  signature : RTCallContract
  locals : Option (List Reg)
  observe : Option RTMQ.Observation.Effect
  clobbers : List (WireEndpoint r)

def LocalService.extract (i : BoardId r) (cfg : BoardEnv (r.boards[i.val]'i.isLt).kind) (lib : CachedLibrary cfg)
    (id : Nat) (clobbers : List (WireEndpoint r)) : Except String (LocalService r) := do
  let some fn := cfg.functions[id]? | throw "missing provider definition"
  let some code := lib.val.functions[id]? | throw "missing compiled provider"
  let exit := code.signature.iso.elim ({} : CallBoundary) (·.boundary)
  unless SbgLatch.covered i clobbers exit.phaseArmed do throw "invalid generator clobber in CALL contract"
  let writes := exit.servoWrites
  unless Servo.covered i clobbers writes do throw "uncovered servo clobber in CALL contract"
  return ⟨none,code.signature, (List.range fn.locals).mapM (fun j => allocValue fn (.localSlot j)),
    RTMQ.Observation.compileEffect fn code, clobbers⟩

/-- Specialize the public pulse profile at its installed width. No
provider definition or link address enters the client's catalog. -/
def LocalService.importPulse (p : Source.MasterPulse r) : Except String (LocalService r) := do
  unless Source.MasterPulse.validExport p.symbol && p.calibrated do
    throw "invalid pulse calibration"
  let effect : RTMQ.Observation.LocalEffect := fun t obs =>
    let raised := projectOp .master (t+p.first) obs (.ttlWrite p.mask p.mask)
    projectOp .master (t+p.first+p.width) raised (.ttlWrite p.mask 0)
  return ⟨some p,p.signature,some [],some (fun args => if args.isEmpty then some effect else none),
    (Source.CallPlan.pulse p).clobbers⟩

structure Subroutine (rig : Rig) where
  board : BoardId rig
  id : Nat
  clobbers : List (WireEndpoint rig) := []
  protectedPorts : List (Fin 4) := []

end CompileM

namespace Servo

/-- Deadlines relative to the end of the source call. Each use instantiates
the contract in the caller, independently of the provider cache. -/
structure Request where
  offset : Int
  lane : Fin 2
  edge : FeedbackEdge
  deriving DecidableEq, Repr

structure Observation where
  board : Nat
  lane : Fin 2
  tick : Int
  edge : Option FeedbackEdge
  facts : Feedback.Facts
  deriving Repr, DecidableEq

end Servo

namespace RTDefinition
structure Member (r : Rig) where
  handle : CompileM.Subroutine r
  args : List (Fin 8)
  regions : Array Region
  ampBounds : List (Fin 128 × Nat)
  entryPdm : Word × Word
  readMask : Word
  duration : Nat
  requests : List Servo.Request

structure Family (r : Rig) where
  name : String
  arity : Fin 9
  members : List (Member r)
  condition : Option RtExpr
  sourceOriginFromCall : Int
  sourceDuration : Nat
  regionOriginsFromCall : Array Int
  extraPeriods : Nat
  period : Nat

structure ProjectionEntry (r : Rig) where
  board : BoardId r
  pdm : Word
  pdmUnknown : Word
  protectedPorts : List (Fin 4)
  servo : Option (Vector RspLane 2)
  deriving DecidableEq

/-- Equality uses complete source values, not a digest. Pure code has no wire operands. -/
inductive FamilyKey (r : Rig) where
  | wired (name : String) (arity : Fin 9) (results : List RtExpr)
      (plan : CallRegions r) (entry : List (ProjectionEntry r)) (periods : Option (Nat × Nat))
  | compute (name : String) (arity : Fin 9) (results : List RtExpr) (board : BoardId r)
      (durations : List Nat) (condition : Option RtExpr)
  deriving DecidableEq

end RTDefinition

structure SeqState (rig : Rig) where
  (shadow islandEntryShadow : RigShadow rig := {})
  rf : RfClaims rig := {}
  pdmWrittenBoards : List (BoardId rig) := []
  newPorts : EndpointMap rig Unit := {}
  latest : EndpointMap rig Anchor := {}
  (writes pdmReads : EndpointMap rig Unit := {})
  imports : List (Source.MasterPulse rig) := []
  feedback : Option (List Servo.Observation) := none
  feedbackOrigin : Nat := 0
  families : List (RTDefinition.FamilyKey rig × RTDefinition.Family rig) := []
  env : RigEnv rig := fun _ => {}
  compiled : Libraries env := fun _ => none
  services : BoardId rig → Nat → Option (CompileM.LocalService rig) := fun _ _ => none
  master : Option (BoardId rig) := none
  sites : (i : BoardId rig) → List (Pending rig.boards[i].kind) := fun _ => []
  priorSites : (i : BoardId rig) → List (Pending rig.boards[i].kind) := fun _ => []
  grids : List (Anchor × CallGrid rig) := []
  cursor : Anchor := {}
  cursorLabel : String := ""
  stageOrigin : Anchor := {}
  epoch : Nat := 0
  nodes : List (RTProgram rig pointDomain) := []
  label : String := ""
  rigid : Bool := false
  pinned : Bool := false

def SeqState.effects (s : SeqState r) (i : BoardId r) (id : Nat) :=
  (s.services i id).toList.flatMap (·.clobbers)

def SeqState.pdm (s : SeqState rig) (i : BoardId rig) := s.shadow.pdmBits i

abbrev CompileM (rig : Rig) := StateT (SeqState rig) (Except String)

end CatSeq
