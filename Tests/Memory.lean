import Tests.Entry.Fixture
import CatSeq.DSL.Buffer
import CatSeq.DSL.Entry
import CatSeq.DSL.RTDef

namespace Tests.Memory
open CatSeq CatSeq.Source RTMQ.IR

private abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.rsp,0,fun _ => 0⟩]⟩
private def table : Buffer rack .constant 2 .dac := ⟨0,1⟩
private def input : Buffer rack .input 2 := ⟨0,2⟩
private def data : Buffer rack .mutable 2 := ⟨0,3⟩

#check_failure (input.store 0 (.lit 1) : ProgramM rack Unit)
#check_failure (table.store 0 (.lit 1) : ProgramM rack Unit)
#check_failure (do data.store 0 (← table.load 1) : ProgramM rack Unit)

rtdef sample := do
  let x ← table.load 1
  return x

private def snapshot : ProgramM rack Unit := do
  let before ← data.load 0
  data.store 0 (.lit 92)
  let after ← data.load 0
  data.store 1 before
  data.store 0 after

private def source : Except String Unit := do
  let ps : List (Memory.Placement rack) := [⟨table.object,.dch 16⟩, ⟨input.object,.scp 13⟩]
  let counter : Memory.Counter rack := ⟨0,1,2⟩
  unless (← Memory.address ps 0 table.object (.fixed 1)) == .dch 20 none &&
      (← Memory.address ps 0 input.object (.fixed 1)) == .scp 27 none &&
      (← Memory.address ps 0 table.object (.current counter)) == .dch 16 (some counter) &&
      (← Memory.address ps 0 input.object (.current counter)) == .scp 26 (some counter) do
    throw "incorrect local address units"
  if (Memory.address ps 1 table.object (.fixed 0)).isOk then throw "remote address"
  discard sample.fixedTrace
  let (_,b) ← snapshot.run
  let trace ← b.schedule (.fixed 0) (.fixed 0)
  let [.memory (.load _ _ x),.memory (.store _ _ _),.memory (.load _ _ y),
       .memory (.store _ _ (.result i)),.memory (.store _ _ (.result j))] :=
    trace.events.map Prod.fst | throw "buffer trace"
  unless x != y && x == i.serial && y == j.serial && trace.cursor.lower == 0 do
    throw "collapsed or retimed snapshots"
  let branch (i : Fin 2) : ProgramM rack Unit := data.store i (.lit 1)
  let (_,a) ← (branch 0).run
  let (_,other) ← (branch 1).run
  let (_,read) ← (data.load 0 : ProgramM rack _).run
  let parOk (left right : Block rack (arguments []) (UserOp rack)) :=
    ((Block.par left right).schedule (.fixed 0) (.fixed 0)).isOk
  unless parOk a other && parOk read read && !parOk a a && !parOk a read do
    throw "wrong memory conflict"
  let forged : Source.Memory.Op rack (arguments []) := .store input.object (.fixed 1) (.lit 2#32)
  if forged.check.isOk then throw "forged input write"

#check_failure fun (x : Expr (arguments []) .index) => (data.loadAt x : ProgramM rack _)
#check_failure fun (x : Buffer.Index rack 3) => (data.loadAt x : ProgramM rack _)

private def bounded : Except String Unit := do
  let a : Buffer rack .constant 20 := ⟨0,4⟩
  let b : Buffer rack .mutable 20 := ⟨0,5⟩
  let other : Buffer rack .mutable 20 := ⟨1,5⟩
  let mixed := Source.define (r := rack) "mix" [] (do
    let x ← (⟨0,8⟩ : Buffer rack .constant 1 .index).load 0
    let y ← (⟨1,9⟩ : Buffer rack .constant 1 .index).load 0
    return Expr.binary .addIndex x y)
  let .error "[mix] snapshot consumed on a different board" := mixed.body
    | throw "accepted a mixed-owner expression"
  let counter : Memory.Counter rack := ⟨1,4,20⟩
  let check (op : Memory.Op rack (arguments [])) (msg : String) := do
    let action : ProgramM rack Unit := Build.loop (.indexed counter) (Build.add (.emit (.memory op)))
    let .error why := (Source.define "counter" [] action).body
      | throw "remote counter in definition"
    unless why == "[counter] " ++ msg do throw why
    let .error cause := Tests.installed action 0 | throw "remote counter in local entry"
    unless cause == msg do throw cause
  check (.load b.object (.current counter) 1) "buffer load outside shape"
  check (.store b.object (.current counter) (.lit (1 : RTMQ.Spec.Word))) "invalid buffer store"
  let copy (out : Buffer rack .mutable 20) : ProgramM rack Unit :=
    a.forEachIndex fun i => do out.storeAt i (← a.loadAt i)
  let (_,loop) ← (copy b).run
  loop.checkIndices []
  let (_,invalid) ← (copy other).run
  if (invalid.checkIndices []).isOk then throw "remote iteration"
  let escaped : ProgramM rack Unit := do discard (a.loadAt ⟨0,13⟩)
  let (_,bad) ← escaped.run
  if (bad.checkIndices []).isOk then throw "unbound counter"
  for i in [0,19,20,2^32] do
    let op : Source.Memory.Op rack (arguments []) := .load a.object (.fixed i) 1
    unless op.check.isOk == (i < 20) do throw "wrong index bound"
  let huge : Buffer rack .constant (2^32) := ⟨0,4⟩
  let over : ProgramM rack Unit := huge.forEachIndex fun _ => pure ()
  if over.run.isOk then throw "counter wrapped"

open RTMQ.Spec

rtdef readAndStore := do
  let saved ← data.load 0
  data.store 0 (← input.load 1)
  return saved

private def run (c : CatSeq.Entry.Compiled rack) (s : NodeState MasterExt) :
    Except String (NodeState MasterExt) := do
  let mut u := s
  for _ in [:8000] do
    if u.holdAt.isSome then return u
    let some v := fetchStep c.image.words u | throw s!"memory fetch {u.pc} at {u.wallClock}"
    u := v
  throw "memory execution timeout"

private def target : Except String Unit := do
  let init : NodeState MasterExt := {ext.board := {}, ext.cache.words := ({} : Std.TreeMap Nat Word).insert 8 42}
  let ps : List (Source.Memory.Placement rack) := [⟨data.object,.dch 32⟩,⟨input.object,.scp 91⟩]
  let snap ← Tests.installed snapshot 0 [] ps
  let s ← run snap init
  unless s.ext.cache.word 8 == 92 && s.ext.cache.word 9 == 42 do throw "reevaluated load"
  let callProgram (dt : Duration) : ProgramM rack Unit := do
    let x ← wordVar 0 "saved"
    callInto readAndStore () x
    wait dt
  let call ← Tests.installed (callProgram 2·us) 0 [] ps
  let some s := receiveData init 0 91 10 20 | throw "input"
  let done ← run call s
  let some saved := call.locals.lookup ⟨0,"saved"⟩ | throw "missing result"
  unless done.tcsMem[saved.toNat]! == 42 && done.ext.cache.word 8 == 20 &&
      done.wallClock == 502 && call.image.symbols.length == 1 do throw s!"CALL result {done.wallClock}"
  let src : Buffer rack .input 20 := ⟨0,11⟩
  let dst : Buffer rack .mutable 20 := ⟨0,12⟩
  let copy (dt : Duration) : ProgramM rack Unit :=
    src.forEachIndex (fun i => do dst.storeAt i (← src.loadAt i)) (some dt)
  let mut initial := init
  for j in [:20] do
    let v := BitVec.ofNat 32 (j+19)
    initial := {initial with
      ext.cache.words := initial.ext.cache.words.insert (100+j) v,
      ext.scratch := initial.ext.scratch.set! (2*123+j) v}
  let mut elapsed := none
  for loc in [Source.Memory.Location.dch 400,.scp 123] do
    let layout := [Source.Memory.Placement.mk src.object loc,⟨dst.object,.dch 64⟩]
    let c ← Tests.installed (copy 1·us) 0 [] layout
    let u ← run c initial
    for j in [:20] do
      unless u.ext.cache.word (16+j) == BitVec.ofNat 32 (19+j) do throw s!"table element {j}"
    if let some t := elapsed then
      unless u.wallClock == t do throw "placement changed period"
    elapsed := some u.wallClock
    if (Tests.installed (copy 8·ns) 0 [] layout).isOk then throw "short period"
  let box : Inbox rack := ⟨0,91⟩
  if (Tests.installed box.arrived.await 0 [] ps).isOk then throw "shared SCP slot"
  if (Tests.installed (callProgram 8·ns) 0 [] ps).isOk then throw "short CALL"
  for layout in [[], ps ++ ps, [⟨data.object,.dch 1⟩], [⟨data.object,.scp 0⟩],
      [⟨data.object,.dch 0⟩,⟨input.object,.dch 4⟩]] do
    if (Tests.installed snapshot 0 [] layout).isOk then throw "invalid placement"

def check : IO Unit := IO.ofExcept (source *> bounded *> target)
end Tests.Memory
