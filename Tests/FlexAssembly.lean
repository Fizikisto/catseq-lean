import RTMQ.Checker.BoardState
import RTMQ.Checker.IslandChecker
import RTMQ.Peripheral.Flex.Code
import Tests.Flex

namespace Tests.FlexAssembly
open RTMQ.Spec RTMQ.Flex

private def program (caps : FlexCaps) (ops : List (RTMQ.IR.BoardOp (.flex caps))) : Except String (Array Word) := do
  let (_, driver) ← (ops.forM (RTMQ.Flex.emit caps)).run {}
  return driver.pending.map encode

private def entry (caps : FlexCaps) : NodeState RTMQ.Spec.Flex.Ext :=
  {ext := {node := {board := RTMQ.Spec.Flex.initial caps (fun _ => none) (fun _ _ _ _ => 0)}}}

private def run (caps : FlexCaps) (ops : List Write) : Except String (NodeState RTMQ.Spec.Flex.Ext) := do
  Tests.Flex.replay (entry caps) (← program caps ops)

private def checkPins : Except String Unit := do
  let caps := RTMQ.Spec.Flex.installed
  let s ← run caps [.cou ⟨2, 0⟩ true, .cou ⟨2, 31⟩ true, .cou ⟨2, 0⟩ false]
  unless s.ext.node.board.cou[2]? == some 0x80000000 && s.ext.node.board.iou[2]? == some 0 &&
      bank s.toCoreState 0x25 == 2 do throw "COU mask or cursor differs"

private def checkLayout (caps : FlexCaps) : Except String Unit := do
  let lane := 1
  let value := 0xabcdef80
  let top := caps.nSpiSeg - 1
  let writes : List Write := [.control lane 0x2d004, .segment lane (.index 0) (.literal 42)]
  let s := entry caps
  let s := {s with tcsMem := s.tcsMem.set! 17 value}
  for src in [Source.literal value, .register 17] do
    let image ← program caps (writes ++ [.segment lane .top src])
    let u ← Tests.Flex.replay s image
    let port := u.ext.node.board.spi[lane]!
    unless port.ctl == 0x2d004 && port.segments[0]? == some 42 && port.segments[top]? == some value &&
        bank u.toCoreState 0x29 == top && port.active.isNone && port.cnt == 0 &&
        u.ext.node.board.trace.isEmpty do throw "SPI staging changed the wrong field or launched"
  for bits in [24, 32, caps.nSpiSeg * 32] do
    for form in [CountForm.fullWord, .low20] do
      let start : Write := .start lane bits (bits - 1) form
      let words ← start.instructions caps
      unless words.length == (match form with | .fullWord => 3 | .low20 => 2) do
        throw "wrong CNT issue length"
      let u ← run caps (writes ++ [.segment lane .top (.literal value), start])
      let port := u.ext.node.board.spi[lane]!
      let t := u.wallClock - 1
      let some tx := port.active | throw "missing transfer"
      unless port.cnt.toNat == bits + 1024 * (bits - 1) && bank u.toCoreState 0x29 == top + 2 &&
          tx.bits == bits && tx.frame == value && tx.due == t + 10 * bits &&
          u.ext.node.board.trace == #[(t, .launch lane value bits)] do throw "wrong CNT launch"

private def checkInvalid : Except String Unit := do
  let c := RTMQ.Spec.Flex.installed
  let checkBad (caps : FlexCaps) (op : Write) := do
    if (op.instructions caps).isOk then throw "invalid Flex operand accepted"
  for op in [Write.cou ⟨c.nCou, 0⟩ true, .control c.nSpi 0, .segment 0 (.index 4) (.register 17),
      .start 0 0 0 .low20, .start 0 129 1 .fullWord, .start 0 24 25 .low20] do checkBad c op
  checkBad {c with nCou := 257} (.cou ⟨256, 0⟩ false)
  checkBad {c with nSpi := 217} (.control 216 1)
  checkBad {c with nSpiSeg := 0} (.segment 0 .top (.literal 0))
  checkBad {c with nSpiSeg := 255} (.start 0 32 32 .low20)
  checkBad {c with nSpiSeg := 256} (.control 0 0)
  checkBad {c with nSpiSeg := 257} (.segment 0 .top (.literal 0))
  checkBad {c with nSpiSeg := 32} (.start 0 1024 1 .fullWord)
  let start : Write := .start 0 24 24 .low20
  if (run c [start, start]).isOk then throw "busy SPI port accepted a second launch"

open RTMQ.IR RTMQ.Lowering in
private def checkTarget : Except String Unit := do
  let caps := RTMQ.Spec.Flex.installed
  let k := BoardKind.flex caps
  let rack : Rig := ⟨#[⟨k,0,fun _ => 0⟩]⟩
  let op : BoardOp k := .cou ⟨2,0⟩ true
  let s : IslandChecker.State k := {ext := {board := (entry caps).ext.node.board}}
  let m : RigidIsland rack ⟨0,0⟩ :=
    { logicalDuration := .fixed 16
      sites := fun | ⟨0,_⟩ => [⟨.fixed 10,0,.peripheral op⟩]}
  if (lowerBoardOp k op 19).isSome then throw "accepted resident COU as a coherent write"
  let .error reason := IslandScheduler.scheduleDetailed .loopFixed3Word m 0 #[] 0 0
    | throw "scheduled a resident Flex target"
  unless reason.blocker == "Flex requires resident emission" do throw reason.render
  if (IdleBoard.audit {} k s).isOk then throw "accepted generic Flex idle"
  if (ImageReplay.replay k #[] {s with holdAt := some 0} 0).isOk then
    throw "accepted generic Flex replay"
  let actual ← Tests.Flex.replay (entry caps) (← program caps [op])
  unless actual.ext.node.board.cou[2]? == some 1 do throw "typed COU replay"

def check : Except String Unit := do
  checkTarget
  let c := RTMQ.Spec.Flex.installed
  let generated ← program c [.control 0 0x2d004, .segment 0 .top (.literal 0x20001200),
    .start 0 24 24 .fullWord]
  unless generated == (← Tests.Flex.initWords).extract 309 318 do throw "resident boot words 309..317 differ"
  checkPins
  checkLayout c
  checkLayout {c with nSpiSeg := 16}
  checkInvalid

end Tests.FlexAssembly
