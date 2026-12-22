import RTMQ.Conversion.FuncToMachine.LocalTiming

namespace Tests.DataCache
open RTMQ.Spec

private abbrev Machine := NodeState MasterExt
private def boot : Machine := {ext.board := {}}
private def run (xs : List Instr) (s := boot) := xs.foldlM stepInstr s
private def mode (n : BitVec 4) := Instr.amk dcfAddr (.xp 3 15) (.xp n 15) .next
private def gap : List Instr := [.nop .pause,.nop .next,.nop .next]

/-- StdCohNode, DCD examples. Issue directly, independent of emission. -/
private def manual : Except String Unit := do
  let some retained := run [.chi dcfAddr 0x400, .nop .pause, .clo dcfAddr 3 .next] |
    throw "interrupted DCF write"
  unless retained.ext.cache.flags == 0x40000003 do throw "lost DCF width across pause"
  let some s := run ([.chi dcaAddr 0,.clo dcfAddr 0 .next,mode 1,.clo dcaAddr 0 .next,
    .clo dcdAddr 0xfe .next,.clo dcaAddr 1 .next,.clo dcdAddr 0xca .next,
    mode 2,.clo dcaAddr 2 .next,.clo dcdAddr 0xbaad .next,mode 0,
    .clo dcaAddr 0 .next] ++ gap ++ [.csr 3 dcdAddr]) | throw "manual subword access"
  unless s.tcsMem[3] == 0xbaadcafe do throw "wrong DCH endianness"
  let some u := run ([.chi dcaAddr 0,.clo dcfAddr 4 .next,mode 2,.clo dcaAddr 0 .next,
    .clo dcdAddr 0xbeef .next,.clo dcdAddr 0xdead .next,.clo dcdAddr 0x5678 .next,
    .clo dcdAddr 0x1234 .next,.clo dcfAddr 2 .next,mode 0,.clo dcaAddr 0 .next] ++
    gap ++ [.csr 3 dcdAddr,.csr 4 dcdAddr]) | throw "manual increment"
  unless u.tcsMem[3] == 0xdeadbeef && u.tcsMem[4] == 0x12345678 do throw "wrong auto sequence"
  let some skipped := run ([.clo dcfAddr 3 .next,.clo dcaAddr 0 .next,.nop .next,
    .clo dcdAddr 11 .next,.clo dcdAddr 12 .next] ++ gap ++ [.csr 3 dcaAddr]) |
    throw "skipped cycle"
  unless skipped.ext.cache.word 0 == 0 && skipped.ext.cache.word 1 == 11 &&
      skipped.ext.cache.word 2 == 12 && skipped.tcsMem[3] == 12 do throw "increment by access"
  let some narrow := run ([mode 1,.clo dcaAddr 1 .next,.clo dcdAddr 0xefab .next,
    .clo dcaAddr 1 .next] ++ gap ++ [.csr 3 dcdAddr]) s | throw "narrow read"
  unless narrow.tcsMem[3] == 0xab && narrow.ext.cache.word 0 == 0xbaadabfe do throw "width"
  let d : RTMQ.Spec.DataCache := {}
  for p in [masterCache,rspCache,flexCache] do
    unless (d.select p 0 (BitVec.ofNat 32 (p.bytes-4))).isSome &&
      (d.select p 0 (BitVec.ofNat 32 p.bytes)).isNone &&
      (d.configure p (BitVec.ofNat 32 (2^p.countBits))).isNone do throw "profile bounds"
  for bad in [[mode 3],[.chi dcfAddr 0x200,.clo dcfAddr 0 .next],
      [.clo dcaAddr 1 .next,.clo dcdAddr 0 .next],
      [mode 2,.clo dcaAddr 1 .next] ++ gap ++ [.csr 3 dcdAddr],
      [.clo dcaAddr 0 .next,.nop .pause,.nop .next,.csr 3 dcdAddr],
      [.clo dcfAddr 1 .next,.clo dcaAddr 0 .next,.nop .next,.clo dcdAddr 0 .next],
      [.clo dcfAddr 2 .next,.clo dcaAddr 0xffffc .next],
      [.clo dcaAddr 0 .next,.amk dcdAddr (.xp 1 0) (.imm 1) .next]] do
    if (run bad).isSome then throw "invalid DCH sequence"

open RTMQ.IR RTMQ.Lowering

private def allocated : Except String Unit := do
  let fn : RTFunc .master := ⟨2,0,#[⟨0,[],.ret []⟩]⟩
  let x := Value.localSlot 0
  let y := Value.localSlot 1
  let seed : AllocState := {csrReady := (Vector.replicate 256 0).set dcdAddr.toFin 11}
  let some code := [RTStmt.constant x 0xdeadbeef,.storeDch 0xffffc x,
    .loadDch y 0xffffc,.alu .add x (.value y) (.literal 1)].foldlM (allocStmt fn) seed |
      throw "DCH allocation"
  let seq : List (RTStmt .master) := [.constant x 0xdeadbeef,.storeDch 0xffffc x,
    .loadDch y 0xffffc,.alu .add x (.value y) (.literal 1),.waitCycles 15,.waitTimer 37]
  let some final := LocalTiming.allocate fn seed seq | throw "mixed cost admission"
  unless seq.all directCost && final.cycles == 86 && codeCycles final.words.toList == 86 &&
      (LocalTiming.allocate fn seed (seq ++ [.waitTimer 10])).isNone do
    throw "direct costs disagree with the complete instruction stream"
  let some out := runImage (code.words.map encode) code.words.size {boot with ext.cache.flags := 0x40000001} | throw "DCH replay"
  unless out.ext.cache.word 262143 == 0xdeadbeef && out.tcsMem[21] == 0xdeadbeef &&
      out.tcsMem[20] == 0xdeadbef0 && out.ext.cache.flags == 0 && out.wallClock == 34 && code.cycles == out.wallClock &&
      code.csrReady[dcdAddr.toFin] == 32 do throw "DCH schedule or result"
  for op in [RTStmt.loadDch x 2,.storeDch 0x100000 y,.loadDch (.localSlot 2) 0] do
    if (allocStmt fn {} op).isSome then throw "invalid allocation"
  unless (Dch.words .rsp 0x80000 (.load 2)).isNone &&
    (Dch.words (.flex Flex.installed) 0x20000 (.store 5)).isNone &&
    (Dch.words .master 0 (.load 1)).isNone do throw "invalid DCH operand"

private def writebacks : Except String Unit := do
  let x := Value.localSlot 0
  let y := Value.localSlot 1
  let plus := RTStmt.alu (kind := .master) .add x (.value x) (.value y)
  let compile (body : List (RTStmt .master)) : Except String AllocState := do
    let fn : RTFunc .master := ⟨2,0,#[⟨0,body,.ret []⟩]⟩
    let some u := LocalTiming.allocate fn {} body | throw "writeback plan"
    unless codeCycles u.words.toList == u.cycles do throw "writeback costs"
    return u
  let seq := [RTStmt.constant x 7,.constant y 8,plus]
  let u ← compile seq
  let some out := run u.words.toList | throw "overlapped GLO replay"
  unless u.cycles == 5 && out.tcsMem[20] == 15 && readTcs out.toCoreState 20 == some 15 &&
      (run (u.words.toList.eraseIdx 2)).isNone do throw "missing RAW rejection or exit fence"
  let closed ← compile (seq ++ [.waitCycles 2])
  unless closed.cycles == 8 do throw "overlap crossed a booked wait"
  let q ← compile [.constant x 3,.operands x (.literal 4),.result .plo y,.constant x 8,plus]
  let some done := run q.words.toList | throw "OPL release"
  unless readTcs done.toCoreState 20 == some 20 do throw "pipeline writeback"
  let mem ← compile [.constant x 5,.storeDch 0 x,.loadDch y 0,plus]
  let some m := run mem.words.toList | throw "DCH dependency"
  unless readTcs m.toCoreState 20 == some 10 && m.wallClock == mem.cycles do
    throw "DCH source or destination clobbered"

def check : IO Unit := IO.ofExcept (manual *> allocated *> writebacks)
end Tests.DataCache
