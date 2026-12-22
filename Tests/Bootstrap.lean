import Pipeline.RTMQ.Bootstrap

namespace Tests.Bootstrap
open CatSeq RTMQ.IR RTMQ.Controller.Recovery

private abbrev rig : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.rwg .f1,0,fun _ => 0⟩]⟩
private def fab : SyncFabric rig := .coordinated
  ⟨0,rfl,[(1,⟨.rtlink,{},0,0,20,0⟩)],65535,7,16,by decide,by decide,by decide⟩
private def rf : RfChan rig := .onPort 1 .f1 0
private def level := Amp.permille 300
private def idle : IdleInvariant rig := {board := fun i =>
  if i == 0 then {} else {
    pdm := 0x1110, protection := {floors := [(0,1)]}
    nominal := fun j => if j == 0 then some (0,level.toAp0) else none }}
private def muted : Snapshot rig
  | ⟨0,_⟩ | ⟨1,_⟩ => {ext := {board := {}}, stk := 256, rsm := 4}

private def init (a : Amp) : ProgramM rig Unit := do
  rf.set 0·Hz a
  wait 1·us
  rf.on
  wait 1·us

private def cycle : ProgramM rig Unit := do
  rf.set 0·Hz 0.2·FS
  wait 1·us
  rf.set 0·Hz level
  wait 1·us

private def receipts (stage : Stage) (g := 12) : List (Receipt rig) :=
  [⟨0,g,stage,true⟩,⟨1,g,stage,true⟩]

private def logged (record : Bool) : WriterT (Array Duration) (ProgramM rig) Unit := do
  rf.set 0·Hz 0.2·FS
  wait 1·us
  if record then tell #[← currentCursor]

private def task (record : Bool) : ProgramM rig (Array Duration) := do
  let (_,log) ← (logged record).run
  -- The caller appends the normal return and keeps the original result.
  rf.set 0·Hz level
  wait 1·us
  return log

private def results (b : CatSeq.Bootstrap fab idle) (dirty : Snapshot rig)
    (plain : CheckedTransition fab idle idle) : Except String Unit := do
  let table : TaskTable rig (Array Duration) := ⟨#[("quiet",task false),("marked",task true)]⟩
  let rs := receipts .bootExit
  let rows ← b.handoffWithResults rs b.predicted table
  unless rows.map Prod.fst == #[#[],#[1·us]] do throw "task result order"
  for (_,slot) in rows do
    for mem in fab.members.attach do
      let h := (fab.mem_members _).mp mem.property
      let ⟨words,run⟩ := slot.replay.runAt mem.val h
      let ⟨expected,reference⟩ := plain.replay.runAt mem.val h
      unless words == expected && run.exit.wallClock == reference.exit.wallClock do
        throw "task metadata changed execution"
  if (b.handoffWithResults rs.tail b.predicted table).isOk ||
      (b.handoffWithResults rs dirty table).isOk then throw "metadata skipped admission"
  let bad : ProgramM rig (Array Duration) := do
    rf.set 0·Hz 0.2·FS
    wait 1·us
    return #[]
  let invalid := {table with tasks := table.tasks.push ("missingReturn",bad)}
  if (b.handoffWithResults rs b.predicted invalid).isOk then throw "partial registration"

def check : Except String Unit := do
  let boot (certs : List (Receipt rig)) (initial : Snapshot rig) (program : ProgramM rig Unit) :=
    CatSeq.Bootstrap.prepare fab idle (fun _ => {}) 12 certs initial (program *> currentCursor)
  let rs := receipts .bootEntry
  let done := receipts .bootExit
  let start := init level
  if (CheckedTransition.register idle "ordinary" fab muted start).isOk then throw "muted task entry"
  for bad in [rs.tail,done,receipts .bootEntry 11,[⟨0,12,.bootEntry,true⟩,⟨1,12,.bootEntry,false⟩]] do
    if (boot bad muted start).isOk then throw "missing entry evidence"
  if (boot rs muted (init (.permille 200))).isOk then throw "wrong predicted carrier"
  let (cursor,b) ← boot rs muted start
  unless cursor == 2·us do throw "lost bootstrap cursor"
  unless b.images.map Prod.fst == #[0,1] do throw "missing bootstrap image"
  let tasks : TaskTable rig := ⟨#[("cycle",cycle)]⟩
  let exit := b.predicted
  for bad in [rs,done.tail,receipts .bootExit 11,done ++ done] do
    if (b.handoff bad exit tasks).isOk then throw "missing exit evidence"
  let dirty : Snapshot rig
    | ⟨0,_⟩ => exit 0
    | ⟨1,_⟩ => {exit 1 with ext.board.pdm := 0x1111}
  if (b.handoff done dirty tasks).isOk then throw "predicted exit hid muted observation"
  let strict : Snapshot rig := fun i => {exit i with excEnable := 2}
  if (b.handoff done strict tasks).isOk then throw "unexpected handler at handoff"
  let later : Snapshot rig := fun i =>
    {exit i with wallClock := (exit i).wallClock + 10, fetchAt := (exit i).fetchAt + 10}
  let skew : Snapshot rig := fun i => if i == 0 then exit i else later i
  if (b.handoff done skew tasks).isOk then throw "unaligned handoff"
  let delayed ← b.handoff done later tasks
  let some slot := delayed[0]? | throw "missing delayed task"
  unless (slot.inputs 1).entry.wallClock == (later 1).wallClock do throw "ignored observed time"
  let table ← b.handoff done exit tasks
  let some first := table[0]? | throw "missing task"
  results b dirty first
  let s := (first.inputs 1).entry
  let t := (first.replay.runAt 1 rfl).2.exit
  unless s.wallClock > 0 && s.wallClock == (exit 1).wallClock &&
      s.ext.board.pdm == 0x1110 && s.ext.board.captured == (exit 1).ext.board.captured &&
      t.wallClock > s.wallClock && (idle.auditAt 1 t).isOk do throw "first task continuity"

end Tests.Bootstrap
