import Pipeline.RTMQ

namespace Tests.ManualExamples
open CatSeq RTMQ.Spec RTMQ.IR RTMQ.Lowering

example : (1·us : Duration).cycles = 250 := by decide
#check_failure (show Freq from (1·us : Duration))

structure Beam (r : Rig) where
  tone : RfChan r
  gate : TtlOut r
  deriving Bundle, PatchableBundle

structure TimedGate (r : Rig) where
  gate : TtlOut r
  hold : Duration
derive_bundle TimedGate [.gate]

private abbrev controller : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
private def marker : TtlOut controller := .master 0 (p := 8)
#guard Bundle.verifyDisjoint marker
#guard !Bundle.verifyDisjoint (marker, marker)
#check_failure (inferInstance : PatchableBundle controller (ServoOut controller))

def expose (line : TtlOut r) : Sequence r := do
  stage "expose" do
    line.high
    wait 1·us
    line.low

def single (fab : SyncFabric r) (line : TtlOut r) :=
  CatSeq.compile fab (expose line)

def swept (line : TtlOut r) (s : Template.Schema) :
    Except String (Source.Builder r {schema:=s} Unit) := do
  let delay ← Source.Expr.parameter {schema:=s} "delay" .duration
  return do
    Source.Builder.waitFor delay
    expose line

def stagger (lamp trigger : TtlOut r) : ProgramM r Unit := do
  stage "read" do
    par
    | lamp.pulse 2·us
    | at 1·us do trigger.pulse 1·us

def bracket (gate marker : TtlOut r) : ProgramM r Unit := do
  lead 2·us do gate.high
  marker.pulse 1·us
  lag 2·us do gate.low

private def sync : SyncFabric controller := .single 0
private def entry : (i : BoardId controller) → IslandChecker.State controller.boards[i].kind
  | ⟨0,_⟩ => {ext := {board := {}}, rsm := 4, stk := 192}
private def idle : IdleInvariant controller := {board := fun _ => {pins := ⟨256,0⟩}}
def tasks : TaskTable controller := ⟨#[("exposure",expose marker)]⟩
def registered : Except String (Experiment.Choices sync idle) :=
  tasks.register idle sync entry
def leaking : ProgramM controller Unit := do
  marker.high
  wait 1·us
#guard registered.isOk
#guard !(CheckedTransition.registerPaths idle "exposure" sync entry (expose marker) leaking).isOk

def marked : TaskTable controller Duration :=
  ⟨#[("exposure", do expose marker; currentCursor)]⟩
#guard (marked.registerWithResults idle sync entry).isOk

private abbrev sourceRig : Rig := ⟨#[⟨.rwg .full,0,fun _ => 0⟩]⟩
private def source : RfChan sourceRig := RfChan.onPort {board := 0} .full 1 (tone := 3)
example : source.sbg.val = 35 := rfl
#check_failure (RfChan.onPort {board := 0} .full 1 (tone := 32) : RfChan sourceRig)

rtdef levels (c : RfChan r) := do
  c.set 1·MHz 0.10·FS
  wait 400·ns
  c.set 1·MHz 0·FS
example : parUpdCycles = 14 := rfl

def reduceLight (ch : RfChan r) : ProgramM r Unit := do
  ch.on
  wait 1·us
  ch.set 1·MHz 0.120776·FS
  wait 1·us
  ch.rampAmp 0.03·FS 8533·us (maxStep := 100·us)

rtdef acquire (c : ServoOut r) := do
  wait 10·us
  c.pidConfig [⟨.kernel,5⟩,⟨.kernel,5⟩,⟨.kernel,5⟩] 0x11800000
  wait 1·us
  c.pidStart
  wait 100·us
  c.pidHold
  wait 1·us
  c.pidRelease

def train (c : RfChan r) : ProgramM r Unit := do
  c.on
  wait 1·us
  call (levels c) ()
  wait 1·us
  forRT 10000 (call (levels c) ()) (some 1·us)

rtdef writeOne (port : DacOut r) := fun (x : .dac) => do port.set x
rtdef writeFive (port : DacOut r) :=
  fun (a : .index, b : .index, c : .index, d : .index, e : .index) => do
    port.set (Source.Expr.encode .dacLow (a+b+c+d+e))

example (port : DacOut r) (x : BitVec 20) : ProgramM r Unit := call (writeOne port) x
example (port : DacOut r) : ProgramM r Unit := call (writeFive port) (1,2,3,4,5)

-- Importers cannot register an erased definition or issue words through a family.
open CatSeq.RTDefinition in
#check_failure @register
#check_failure @CatSeq.RTDefinition.issueFamily
#check_failure @CatSeq.RTDefinition.Family.call
#check_failure @CatSeq.MonadProgram.liftSeq
#check_failure @CatSeq.SeqM
#check_failure @CatSeq.MonadSeq
#check_failure @RTMQ.Controller.forShots
#check_failure @RTMQ.Controller.coordinator
#check_failure @RTMQ.Controller.worker
#check_failure @CatSeq.RtM
#check_failure @CatSeq.RTProgram

section
variable {r : Rig} (c : RfChan r) (port : DacOut r)
#check_failure (call (levels c) (1 : Word) : ProgramM r Unit)
#check_failure (call (writeOne port) : ProgramM r Unit)
#check_failure (call (writeFive port) (1,2,3,4) : ProgramM r Unit)
#check_failure (call (writeFive port) [1,2,3,4,5] : ProgramM r Unit)
end

example : Flex.ichLimit = 65280 ∧ Flex.scratchWords = 512 := by decide
example : Flex.installed.nSpiSeg = 4 ∧ Flex.selector 0x23 = 0x1f := by decide

section
variable {r : Rig} {d : ParamDomain} {P : Type}

def linkedImages (fab : BroadcastPlan r) (program : ProgramM r Unit) := do
  let b ← compileSeqLinked fab program
  return b.imagesAt 0

variable (b : LinkedArtifact r d) (j : d.Index) (q : ShotRequest b j P)

#check_failure (b : q.Certificate)
#check_failure (b.linked_at j : q.Certificate)
variable (other : ShotRequest b j P) (evidence : q.Certificate)
#check_failure (evidence : other.Certificate)

example : Option (BoardStates r) := do
  let c ← q.certify
  return c.shot.exits

example (c : q.Certificate) :
    MachineRTProgramRun b.fab (b.imagesAt j) q.entries c.shot.exits :=
  c.sound.2.1

-- A collection of single-execution witnesses cannot discharge a family goal.
#check_failure fun (qs : (k : d.Index) → ShotRequest b k P)
    (cs : List (Σ k : d.Index, (qs k).Certificate)) => (cs : ∀ k, (qs k).Certificate)
end

example (b : LinkedArtifact r d) (j : d.Index) :
    compileRTProgram b.fab b.env b.rtProgram j =
      .ok (fun i => ((b.plans i).sym, b.imagesAt j i)) :=
  (LinkedArtifact.linked_at b j).1

def edgePulse (pin : TrigIn r) (line : TtlOut r) : ProgramM r Unit := do
  waitTrigger pin (startAfter := 1·us)
  line.pulse 1·us

def listen (pin : TrigIn r) (box : Source.Mailbox.In r Source.Mailbox.Pair)
    (step : ProgramM r Unit) : ProgramM r Unit := do
  let generation ← wordVar pin.board "generation"
  let selected ← wordVar pin.board "selected"
  foreverRT do
    awaitAny generation
      | pin.rising => step
      | box.arrived => do
        selected.store (← box.read).lo
      | conflict => haltRT

end Tests.ManualExamples
