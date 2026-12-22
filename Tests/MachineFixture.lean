import Pipeline.RTMQ.Concrete

/-! Machine-level fixtures need malformed barriers, raw branches and
untyped ABI inputs. Only the test library offers this harness. -/
namespace Tests.MachineFixture
open CatSeq RTMQ.IR RTMQ.Lowering RTProgramCompiler

def link (fab : BroadcastPlan r) (action : CompileM r α) (env : RigEnv r := fun _ => {}) :
    Except String (α × PointArtifact r) := do
  let (value,k,⟨final,cache⟩) ← action.elaborateForLink env (some fab.master)
  return (value, ← compileCached fab final k cache)

def image (fab : BroadcastPlan r) (action : CompileM r α) (env : RigEnv r := fun _ => {}) :=
  (link fab action env).map Prod.snd

def subroutine (i : BoardId rig) (params : Fin 9) (body : SubM rig.boards[i].kind Unit)
    (clobbers : List (WireEndpoint rig) := []) : CompileM rig (CompileM.Subroutine rig) := do
  let (fn,shadow) ← liftM (SubM.buildLocal params body (some i.val))
  let f ← CompileM.defSubroutine i fn clobbers
  return {f with protectedPorts := shadow.protectedPorts}

end Tests.MachineFixture
