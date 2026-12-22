import RTMQ.Spec.Boards.Flex

namespace Tests.Flex
open RTMQ.Spec
private def pins : Array Nat := #[0x43,0x53,0x73,0x83,0xa3,0xb3,0x4c,0x5c,0x7c,0x8c,0xac,0xbc,0x63,0x6c,0x93,0x9c]
private def wiring (i : Nat) : Option Flex.Pin := do
  let p ← pins[i]?
  return ⟨p/32,⟨p%32,by omega⟩⟩
def entry : NodeState Flex.Ext :=
  {ext := {node := {board := Flex.initial Flex.installed wiring (fun _ _ _ _ => 0)}}}

private def parseWord (s : String) : Except String Word := do
  let mut n := 0
  if s.length != 8 then throw s!"invalid word {s}"
  for c in s.toList do
    let d := if c.isDigit then c.toNat-'0'.toNat else c.toNat-'a'.toNat+10
    if !(c.isDigit || ('a' ≤ c && c ≤ 'f')) then throw s!"invalid hex digit {c}"
    n := n*16+d
  return BitVec.ofNat 32 n

def replay (s : NodeState Flex.Ext) (words : Array Word) : Except String (NodeState Flex.Ext) := do
  let mut u := s
  for _ in [:words.size] do
    let w ← words[u.pc]?.elim (throw s!"fetch outside image {u.pc}") pure
    let some i := decode w | throw s!"decode failed at {u.pc}: {w}"
    if encode i != w then throw s!"word changed at {u.pc}"
    let some v := Flex.fetch words u | throw s!"issue at PC {u.pc}, word {w}, cycle {u.wallClock}, mask {u.rsm}, hold {u.holdAt}"
    u := v
  return u

def initWords : Except String (Array Word) :=
  ((((include_str "Fixtures/Flex/init.hex").trimAscii.toString.splitOn "\n").flatMap
    (·.splitOn " ")).toArray).mapM parseWord

def check : Except String Unit := do
  let spi := entry.ext.node.board.spi.set! 0 {entry.ext.node.board.spi[0]! with active := some ⟨1,0,24⟩}
  let late ← replay {entry with rsm := 0x40, ext.node.board.spi := spi} #[encode (.nop .next)]
  let some asGpio := injectRemoteInstr late late.wallClock (.clo rsmAddr 0x80 .next)
    | throw "SPI to GPIO"
  let some asTim := injectRemoteInstr asGpio asGpio.wallClock (.clo rsmAddr 4 .next)
    | throw "GPIO to TIM"
  unless asTim.pendingResume && asTim.resumeMisaligned do throw "SPI request lost via GPIO mask"
  let missed ← replay {entry with rsm := 4} <|
    #[Instr.chi timAddr 0, .clo timAddr 15 .next, .nop .pause, .nop .pause].map encode
  unless missed.pendingResume && missed.resumeMisaligned &&
      (Flex.fetch #[0,0,0,0,encode (.clo rsmAddr 4 .next)] missed).isNone do
    throw "Flex TIM miss escaped quarantine"
  let words ← initWords
  let u ← replay entry words
  let board := u.ext.node.board
  unless words.size == 719 && board.spi.all (fun s => s.control == 0x12 && s.input == 0x7ffff &&
      s.output == 0x7ffff && s.ctl == 0x2d004 && s.cnt == 0x6018 && s.active.isNone) do
    throw "initialization readback differs"
  let launched := board.trace.filterMap fun (t,e) => match e with
    | .launch i w bits => some (t,i,w,bits) | _ => none
  let done := board.trace.filterMap fun (t,e) => match e with
    | .complete i w => some (t,i,w) | _ => none
  unless launched.size == 32 && done.size == 32 &&
      launched.all (fun (t,i,w,bits) => bits == 24 && done.contains (t+240,i,w)) do
    throw "SPI launch/completion differs"
  let waitWords := #[0x16d51001,0x02d52301,0x00e00000,0x02d52300,0x16d51000]
  let gpio := {entry.ext.node.board.gpio with dio := #[1,0,1,1].toVector, extTtlIn := fun t => if t ≥ 32 then 1 else 0}
  let parked ← replay {entry with ext.node.board.gpio := gpio} (waitWords.extract 0 3)
  let some awake := Flex.gpioArrival parked 32 | throw "missed rising edge"
  let some off := (Flex.fetch waitWords awake).bind (Flex.fetch waitWords) | throw "wait return failed"
  unless off.rsm == 0 && off.ext.node.board.tags == #[(32,1)] && off.ext.node.board.gpio.ttl == 0 do
    throw "GPIO wait readback differs"
  -- Initialize three staged inputs while both latch banks are high. Read each
  -- transition from the physical port trace, including the write after SFS.
  let e := entry.ext.node.board
  let e := {e with cou := (e.cou.set! 2 0x80008).set! 3 0x80000,
                   spi := e.spi.mapIdx fun i lane => {lane with input := BitVec.ofNat 20 (i+1)}}
  let start := {entry with ext.node.board := e, cursor := entry.cursor.set! 0x25 2}
  let burst := ([Instr.clo 0x25 0 .next,.sfs 0x25 (.direct 3),.clo 0x25 0 .next] : List Instr).map encode
  let v ← replay start burst.toArray
  unless v.ext.node.board.trace == #[(0,.latch 0 1),(0,.latch 1 2),(2,.latch 2 3)] do
    throw "cross-bank output latch times or payloads differ"
  let full := {entry with ext.node.board.tags := .replicate 1024 (0,1), ext.node.board.gpio := gpio}
  let fifoFull ← (Flex.gpioArrival {full with holdAt := some 0, ext.node.board.gpio.ttl := 1} 32).elim
    (throw "FIFO test missed edge") pure
  unless fifoFull.ext.node.board.tags.size == 1024 do throw "event FIFO overrun"
  let beforeWrap := {entry with
    holdAt := some 0, ext.node.board.gpio := {gpio with ttl := 1}, ext.node.board.stampOffset := 0xfffff0}
  let stamped ← (Flex.gpioArrival beforeWrap 32).elim (throw "wrap test missed edge") pure
  unless stamped.ext.node.board.tags == #[(16,1)] do throw "timestamp failed to wrap modulo 2^24"
end Tests.Flex
