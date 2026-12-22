import CatSeq.Controller.Program

namespace CatSeq.ControllerUnit
open Source RTMQ RTMQ.IR RTMQ.Spec RTMQ.Controller

/-- Silent stop must be sampled before every shot, including the first one. -/
private def repeatShots (count : Cell r) (stopBox : Mailbox.In r (Payload .stop))
    (shot : CommandM r Unit) : CommandM r Unit := do
  let i := count.board
  let remaining ← temporary i "remaining"
  calculate remaining .bor count (.imm 0)
  let addr ← bindField i "stopAddress" (.stopFlag stopBox)
  let stop ← temporary i "stop"
  let active ← temporary i "active"
  Build.whileDo (.nonzero active) (do
    action (.poll addr stop)
    calculate stop .equ stop (.imm 0)
    calculate active .neq remaining (.imm 0)
    calculate active .and_ active (.cell stop)) do
      shot
      calculate remaining .sub remaining (.imm 1)

/-- A completion can arrive while the local payload still executes.
Its token stays in SCP until the coordinator consumes it. -/
private def completion (token : Cell r) (peer : Peer) : CommandM r (Cell r) := do
  let i := token.board
  let ack ← temporary i s!"ack.{peer.node.val}"
  let address ← bindField i s!"address.{peer.node.val}" (.token (inbox .receipt i peer.completed))
  let budget ← localWord i s!"budget.{peer.node.val}" completionPollLimit
  let busy ← temporary i s!"busy.{peer.node.val}"
  Build.whileDo (.nonzero busy) (do
    action (.poll address ack)
    calculate busy .neq ack (.cell token)
    calculate ack .neq budget (.imm 0)
    calculate busy .and_ busy (.cell ack)) do
      calculate budget .sub budget (.imm 1)
  calculate busy .equ budget (.imm 0)
  whenSet busy do Build.add (.emit .halt)
  return ack

def coordinator (i : BoardId r) (abi : Protocol) (peers : List Peer)
    (hostDst : Word) : CommandM r Unit := do
  if let .error e := abi.checkLayout peers then Build.fail e
  let epoch ← localWord i "epoch"
  let serial ← localWord i "serial"
  let faults ← localWord i "faults"
  let next ← temporary i "next"
  let op ← temporary i "op"
  let count ← temporary i "count"
  let selected ← temporary i "selected"
  let self ← controllerAddress i abi
  let targets ← peers.mapM fun p => do return (p, ← localWord i s!"peer.{p.node.val}" p.node.val)
  let running ← localWord i "running" 1
  let host ← localWord i "host" hostDst.toNat
  let stopOp ← localWord i "stopOp" Protocol.park
  let opCount ← localWord i "opCount" (Protocol.park+1)
  action .restartPoint
  whileRunning running selected do
    let command := inbox .command i abi.command
    let ready : BoundOut r .status := ⟨host,abi.status⟩
    command.awaitAfter (ready.send ⟨epoch,faults⟩)
    action (.readInto command ⟨next,op⟩)
    calculate selected .add epoch (.imm 1)
    calculate selected .equ selected (.cell next)
    let valid ← temporary i "valid"
    calculate valid .csb op (.cell opCount)
    calculate selected .and_ selected (.cell valid)
    action (.readInto (inbox .args i abi.args) ⟨count,valid⟩)
    calculate valid .equ valid (.cell next)
    calculate selected .and_ selected (.cell valid)
    let limit ← localWord i "limit" (abi.capacity+1)
    calculate valid .csb count (.cell limit)
    calculate selected .and_ selected (.cell valid)
    calculate valid .equ selected (.imm 0)
    whenSet valid do calculate faults .add faults (.imm 1)
    whenSet selected do
      calculate epoch .bor next (.imm 0)
      calculate valid .equ op (.cell stopOp)
      whenSet valid do
        for (peer,dst) in targets do
          let decision : BoundOut r .decision := ⟨dst,abi.decision⟩
          (inbox .receipt i peer.completed).awaitAfter (decision.send ⟨op,epoch⟩)
        action (.word (.assign running 0))
      calculate valid .neq op (.cell stopOp)
      whenSet valid do
        repeatShots count (inbox .stop i abi.stopTag) do
          let beginTick ← temporary i "beginTick"
          action (.word (.clock beginTick))
          let token ← temporary i "token"
          calculate token .add serial (.imm 1)
          for (peer,dst) in targets do
            let decision : BoundOut r .decision := ⟨dst,abi.decision⟩
            (inbox .receipt i peer.accepted).awaitAfter (decision.send ⟨op,token⟩)
          let status ← localWord i "status"
          let result ← localWord i "result"
          action (.release op)
          action .runProgram
          let mut clocks := []
          for peer in peers do
            clocks := (peer.completed, ← completion token peer) :: clocks
          let endTick ← temporary i "endTick"
          action (.word (.clock endTick))
          for (tag,ack) in clocks do action (.observe (.elapsed (inbox .receipt i tag)) ack)
          action (.record serial op status result beginTick endTick (clocks.reverse.map Prod.snd))
          calculate serial .add serial (.imm 1)
          action (.send (k := .state) ⟨self,abi.state⟩ ⟨epoch,serial⟩)
    action (.send (k := .status) ⟨self,abi.status⟩ ⟨next,faults⟩)
  action (.send (k := .status) ⟨host,abi.status⟩ ⟨epoch,faults⟩)
  action (.warmPark running)

end CatSeq.ControllerUnit
