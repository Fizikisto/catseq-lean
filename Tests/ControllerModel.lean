import RTMQ.Controller.Model

namespace Tests.ControllerModel
open RTMQ.Controller

private def abi : Protocol := {
  command := 1, args := 2, status := 3, decision := 4, state := 6, stopTag := 7,
  capacity := 8, capacityFits := by decide}

private def run (events : List (Input 2)) : Option (Coordinator 2) :=
  events.foldlM (Coordinator.step abi 2) {}

private abbrev rack : RTMQ.IR.Rig := ⟨#[⟨.master,0,fun _ => 0⟩,
  ⟨.flex RTMQ.Spec.Flex.installed,0,fun _ => 0⟩,⟨.rsp,0,fun _ => 0⟩]⟩

private def storage : Except String Unit := do
  let valid : List (RTMQ.IR.BoardId rack × RTMQ.Storage.Allocation) := [
    (0,.mailbox 255), (1,.mailbox 255), (1,.input 0 255), (0,.mailbox 8191),
    (1,.data 0 1), (1,.data 4 32767), (0,.data 0 262144), (2,.data 0 131072)]
  RTMQ.Storage.checkLayout valid
  for bad in ([[(1,.mailbox 256)],[(1,.input 255 2)],[(0,.mailbox 8192)],
      [(0,.data 2 1)],[(0,.data 4 262144)],[(1,.data 131072 1)],[(2,.data 524288 1)],
      [(1,.mailbox 2),(1,.input 1 2)],[(0,.data 16 1),(0,.data 12 2)],
      [(1,.data 0 0)],[(2,.input 1 0)]] : List (List (RTMQ.IR.BoardId rack × RTMQ.Storage.Allocation))) do
    if (RTMQ.Storage.checkLayout (r := rack) bad).isOk then throw "invalid storage layout"

def check : Except String Unit := do
  storage
  let boot : List (Input 2) := [.initialized]
  for c in ([⟨2,0,1,2⟩,⟨1,0,1,0⟩,⟨1,3,1,1⟩,⟨1,0,9,1⟩] : List Command) do
    unless run (boot ++ [.request c]) == some ⟨{rejected := 1},.standby⟩ do
      throw "invalid command advanced the session"
  unless run (boot ++ [.request ⟨1,1,0,1⟩,.poll false]) == some ⟨{epoch := 1},.standby⟩ do
    throw "zero count started a shot"
  let prep := boot ++ [.request ⟨1,1,2,1⟩,.poll false,.accepted 0]
  if (run (prep ++ [.release])).isSome || (run (prep ++ [.accepted 0])).isSome then
    throw "released before all receipts"
  let work := prep ++ [.accepted 1,.release,.completed 1 1,.returned]
  if (run (work ++ [.completed 1 1])).isSome || (run (work ++ [.completed 0 0])).isSome ||
      (run (work ++ [.report])).isSome then throw "completion accounting"
  unless run (work ++ [.timeout]) == some ⟨{epoch := 1},.fault⟩ do throw "missing timeout"
  let stopped := work ++ [.completed 0 1,.report,.poll true]
  unless run stopped == some ⟨{epoch := 1,serial := 1},.standby⟩ do throw "stop boundary"
  let parked := stopped ++ [.request ⟨2,2,0,2⟩,.parkAck 0,.parkAck 1,.report]
  unless run parked == some ⟨{epoch := 2,serial := 1},.parked⟩ &&
      run (parked ++ [.resume]) == some ⟨{epoch := 2,serial := 1},.standby⟩ do
    throw "warm resume lost the session"
  let worker := Worker.step 2
  unless worker .standby (.decision 1 7) == some (.accepted 1 7) &&
      worker (.accepted 1 7) (.release 1) == some (.running 1 7) &&
      worker (.running 1 7) .returned == some .standby &&
      worker .standby (.decision 2 7) == some .parked &&
      (worker (.accepted 1 7) (.release 0)).isNone do throw "worker protocol"

end Tests.ControllerModel
