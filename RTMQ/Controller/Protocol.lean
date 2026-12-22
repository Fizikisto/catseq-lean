import RTMQ.Contracts.Layout

namespace RTMQ.Controller
open RTMQ.Storage

structure Peer where
  node : Fin 65536
  accepted : FrameTag
  completed : FrameTag

/-- Control uses frame tags. Silent stop carries an epoch in PL0 and a flag in PL1.
    Opcode zero runs the installed program and one requests soft park. -/
structure Protocol where
  controller : Fin 65536 := 0
  command : FrameTag
  args : FrameTag
  status : FrameTag
  decision : FrameTag
  state : FrameTag
  stopTag : FrameTag
  capacity : Nat
  capacityFits : capacity < 2^32-1

def Protocol.park : Nat := 1

/-- The coordinator's decision slot holds the optional Experiment selector.
    Worker decision tags belong to each worker's address space.
    Receipt tags and host commands share the coordinator's scratch. -/
def Protocol.checkLayout (abi : Protocol) (peers : List Peer) : Except String Unit := do
  let tags := [abi.command,abi.args,abi.status,abi.state,abi.stopTag,abi.decision] ++ peers.flatMap fun p => [p.accepted,p.completed]
  unless peers.map (·.node) |>.Nodup do throw "duplicate worker address"
  discard (layout .master (tags.map fun tag => .mailbox tag.val))
  if peers.any (·.node == abi.controller) then throw "controller appears in worker list"

/-- Poll iterations, independent of memory capacity and physical wait timings. -/
def completionPollLimit := 200000

end RTMQ.Controller
