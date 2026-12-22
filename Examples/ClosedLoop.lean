import Pipeline.RTMQ.Artifact

namespace Examples.ClosedLoop
open RTMQ.Spec RTMQ.IR RTMQ.Lowering CatSeq RTProgramCompiler

private def desc (k : BoardKind) : BoardDescriptor := ⟨k,0,fun _ => 0⟩
abbrev pair (k : BoardKind) : Rig := ⟨#[desc .master,desc k]⟩
abbrev rig := pair (.rwg .basic)
def wide : ParamDomain := ⟨48,99952⟩

def fabric (k : BoardKind) (route : BarrierRoute) (destination : Word := 0xffff)
    (tag : Fin 8192 := 7) : BroadcastPlan (pair k) :=
  ⟨0,rfl,fun _ _ => route,destination,tag,16⟩

def loopFabric : BroadcastPlan rig := fabric (.rwg .basic) ⟨.rtlink,{},0,0,20,0⟩
def ttlFabric : BroadcastPlan (pair .master) := fabric .master ⟨.ttlTrigger,{},0,0,20,0⟩

def rf0 : RfChan rig :=
  {board := 1, caps := .basic, kindEq := rfl, sbg := 0, toneOk := by decide, markPin := some 0}
def ttl0 : TtlOut rig := .master 0 rfl 16

def trig0 : TrigIn rig := { board := 0, source := .gpio 8 }

private def discriminate : SubM .master Unit := do
  let sample ← SubM.readGpioInput
  SubM.ret [← SubM.and_ sample (.literal 2)]

private def startTrial : ProgramM rig Unit := do
  ttl0.high
  wait 4·ns

-- Target linker fixture. A simultaneous RF mark, raw GPIO predicate
-- and retry exercise the RTProgram ABI. Only the delay varies.
def program : CompileM rig Unit := do
  let helper ← CompileM.defSubroutine 0 (← liftM (SubM.build 0 (SubM.ret [])))
  let predicate ← CompileM.defSubroutine 0 (← liftM (SubM.build 0 discriminate))
  CompileM.setTone rf0 (.mhz 1) (.permille 100) (.deg 0) (some true)
  CompileM.resyncBarrier .initial
  CompileM.waitForCut (.trigger trig0)
  CompileM.repeatUntil 2 do
    ProgramM.lower startTrial
    CompileM.runIsoSubroutine helper
    CompileM.runIsoSubroutine helper
    CompileM.masterCall predicate.id

def closedLoop (fab : BroadcastPlan rig := loopFabric) : Except String (LinkedArtifact rig wide) :=
  do
    let (_,k,⟨env,cache⟩) ← program.elaborateForLink (fun _ => {}) (some fab.master)
    let .seq (.seq (.seq (.island init) (.resyncBarrier ph msg)) (.waitExtTrigger cfg))
        (.repeatUntil n (.seq (.island trial) (.masterCall fn args))) := k
      | throw "unexpected feedback skeleton"
    let target (x : RigidIsland rig pointDomain) (delay : CycleExpr) : RTProgram rig wide :=
      .island ⟨x.lead, x.logicalDuration.plus delay, x.tail, x.sites, x.grids, x.origin⟩
    compileCached fab env (.seq (.seq (.seq (target init (.fixed 0)) (.resyncBarrier ph msg))
      (.waitExtTrigger cfg)) (.repeatUntil n (.seq (target trial ⟨1,0⟩) (.masterCall fn args)))) cache

def ttlArtifact : Except String (LinkedArtifact (pair .master) wide) :=
  compileLinked ttlFabric (fun _ => {}) (.resyncBarrier .initial .wake)

end Examples.ClosedLoop
