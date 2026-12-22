import RTMQ.Peripheral.DA8
import RTMQ.Peripheral.Dac20
import Tests.Flex

namespace Tests.DA8
open RTMQ.Spec RTMQ.Lowering RTMQ RTMQ.Assembly

private abbrev Machine := NodeState RTMQ.Spec.Flex.Ext

/-- Link a fragment with a real continuation for its final hold. Exclude only
    the sentinel instruction from the fragment under test. -/
private def fragment (code : Code Unit) : Except String (Array Word) := do
  let (_, d) ← (do code; finish .haltHold).run {}
  let some (_, image) := linkProgram d.blocks | throw "DA8 fragment link failed"
  return image.pop

private def fetchN (image : Array Word) (s : Machine) (n : Nat) : Except String Machine :=
  (RTMQ.Lowering.Iter (RTMQ.Spec.Flex.fetch image) n s).elim
    (throw s!"DA8 fetch failed starting at PC {s.pc}, cycles {s.wallClock}, slots {n}") pure

private def level (board : RTMQ.Spec.Flex.State) (lane : Nat) : Except String Bool := do
  let some p := board.ldac lane | throw s!"missing independent wiring for lane {lane}"
  return (board.cou[p.port]! ^^^ board.iou[p.port]!).getLsbD p.bit.val

private def checkBoot (image : Array Word) : Except String Machine := do
  unless image.size == 719 && image == (← Tests.Flex.initWords) do throw "DA8 boot words differ"
  let u ← Tests.Flex.replay Tests.Flex.entry image
  let board := u.ext.node.board
  unless board.spi.size == 16 && board.iou.all (· == 0) do throw "DA8 boot layout or IOU differs"
  for ch in List.finRange 16 do
    let i := ch.val
    unless board.ldac i == some (DA8.ldacPin ch) do throw s!"DA8 /LDAC wiring on lane {i}"
    let lane := board.spi[i]!
    unless lane.control == 0x12 && lane.input == 0x7ffff && lane.output == 0x7ffff &&
        lane.ctl == 0x2d004 && lane.cnt == 0x6018 && lane.active.isNone && !(← level board i) do
      throw s!"DA8 boot readback differs on lane {i}"
    let launches := board.trace.filterMap fun (t,e) => match e with
      | .launch ch w bits => if ch == i then some (t,w,bits) else none
      | _ => none
    let done := board.trace.filterMap fun (t,e) => match e with
      | .complete ch w => if ch == i then some (t,w) else none
      | _ => none
    unless (launches.map (fun (_,w,n) => (w,n))) == #[(0x20001200,24),(0x17ffff00,24)] &&
        done == launches.map (fun (t,w,_) => (t+240,w)) do throw s!"DA8 launch timing on lane {i}"
  return u

private def checkLoads (prefixWords : Array Word) (booted : Machine) : Except String Unit := do
  let g2 : DA8.LatchGroup := ⟨2,16⟩
  let g3 : DA8.LatchGroup := ⟨3,17⟩
  let setup ← fragment do
    assign 16 0x80008
    assign 17 0x80000
    assign 18 0x1abcde00
    RTMQ.Flex.emit RTMQ.Spec.Flex.installed (.cou ⟨2,0⟩ true)
    g2.release
    g3.release
    DA8.withLoads do
      DA8.load 0 (.literal (AD5791.dataFrame 0x12345))
      DA8.load 1 (.register 18)
      DA8.load 2 (.literal (AD5791.dataFrame 0x54321))
    DA8.selectLatchBank 2
  let pulse ← fragment (DA8.latch g2 [g3])
  let im := prefixWords ++ setup ++ pulse
  let staged ← fetchN im booted setup.size
  let e := staged.ext.node.board
  unless bank staged.toCoreState 0x25 == 2 && staged.holdAt.isNone &&
      e.spi.all (fun l => l.active.isNone && l.output == 0x7ffff) &&
      (e.spi.extract 0 3).map (·.input) == #[0x12345,0xabcde,0x54321] &&
      e.trace.back?.map Prod.snd == some .idleRequest do throw "DA8 load or all-idle wait"
  for i in [:3] do
    unless ← level e i do throw "DA8 release failed"
  -- Observe both rising edges too: the L0 trace records only falling-edge latches.
  let t := staged.wallClock
  let mut u := staged
  unless pulse.size == 23 do throw "DA8 latch footprint"
  for i in [:pulse.size] do
    u ← fetchN im u 1
    let b := u.ext.node.board
    let bank2 := if i < 20 then e.cou[2]! &&& ~~~0x80008 else e.cou[2]!
    let bank3 := if 2 ≤ i && i < 22 then e.cou[3]! &&& ~~~0x80000 else e.cou[3]!
    unless b.cou == (e.cou.set! 2 bank2).set! 3 bank3 && b.iou == e.iou do
      throw s!"DA8 latch changed unrelated pins at slot {i}"
    for ch in [:3] do
      let delta := if ch < 2 then 0 else 2
      unless (← level b ch) == (i < delta || i ≥ delta + 20) do
        throw s!"DA8 pin level at slot {i} on lane {ch}"
  let b := u.ext.node.board
  unless b.trace.extract e.trace.size b.trace.size ==
      #[(t,.latch 0 0x12345),(t,.latch 1 0xabcde),(t+2,.latch 2 0x54321)] &&
      (b.spi.extract 0 3).map (·.output) == #[0x12345,0xabcde,0x54321] &&
      (b.spi.extract 3 16).all (fun l => l.output == 0x7ffff && l.input == 0x7ffff) &&
      b.cou == e.cou && bank u.toCoreState 0x25 == 3 do throw "DA8 latch readback"

private def checkLowAndBusy (boot : Array Word) (s : Machine) : Except String Unit := do
  let load := DA8.load 15 (.literal (AD5791.dataFrame 0x45678))
  let once ← fragment (DA8.withLoads load)
  let u ← fetchN (boot ++ once) s once.size
  let b := u.ext.node.board
  unless b.spi[15]!.output == 0x45678 && !(← level b 15) &&
      b.trace.any (fun (_,e) => e == .latch 15 0x45678) do throw "DA8 transparent /LDAC"
  let twice ← fragment (do load; load)
  if (fetchN (boot ++ twice) s twice.size).isOk then throw "DA8 busy lane relaunched"

def check : Except String Unit := do
  for (v, raw) in [(-10000000,1), (0,0x80000), (10000000,0)] do
    let u ← Dac20.ofMicrovolts v
    unless Dac20.code u == raw && Dac20.frame u == AD5791.dataFrame raw &&
        Dac20.msbWord u == AD5791.msbWord (AD5791.dataFrame raw) do throw "Dac20 compatibility"
  unless DA8.ldacMask 2 [0,1,2] == 0x80008 && DA8.ldacMask 3 [0,1,2] == 0x80000 do
    throw "DA8 channel mapping"
  let boot ← fragment DA8.boot
  let s ← checkBoot boot
  checkLoads boot s
  checkLowAndBusy boot s

end Tests.DA8
