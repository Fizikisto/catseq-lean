import CatSeq.Controller.Program

namespace CatSeq.ControllerUnit
open RTMQ.IR RTMQ.Controller

def worker (i : BoardId r) (abi : Protocol) (peer : Peer) : CommandM r Unit := do
  let self ← controllerAddress i abi
  let op ← temporary i "opcode"
  let epoch ← temporary i "epoch"
  let running ← localWord i "running" 1
  let flag ← temporary i "flag"
  let stopOp ← localWord i "stopOp" Protocol.park
  action .restartPoint
  whileRunning running flag do
    let decision := inbox .decision i abi.decision
    decision.arrived.await
    action (.readInto decision ⟨op,epoch⟩)
    calculate flag .equ op (.cell stopOp)
    whenSet flag do
      action (.send (k := .receipt) ⟨self,peer.completed⟩ ⟨epoch,op⟩)
      action (.word (.assign running 0))
    calculate flag .csb op (.cell stopOp)
    whenSet flag do
      let beginTick ← temporary i "begin"
      action (.word (.clock beginTick))
      action (.send (k := .receipt) ⟨self,peer.accepted⟩ ⟨epoch,op⟩)
      action (.release op)
      action .runProgram
      let elapsed ← temporary i "elapsed"
      action (.word (.clock elapsed))
      calculate elapsed .sub elapsed (.cell beginTick)
      action (.send (k := .receipt) ⟨self,peer.completed⟩ ⟨epoch,elapsed⟩)
  action (.warmPark running)

end CatSeq.ControllerUnit
