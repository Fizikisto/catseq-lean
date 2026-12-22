import Tests.ReferenceImages
import RTMQ.Controller.Execution
import Pipeline.RTMQ.Installation.Replacement
import Conversion.CatSeqToRTMQ.Func.Assembly
import CatSeq.DSL.RTDef

namespace Tests.Controller
open RTMQ
open RTMQ.Spec RTMQ.IR RTMQ.Lowering CatSeq Assembly RTMQ.Controller

private abbrev rig : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
private def fabric : SyncFabric rig := .single 0
private def entries : (i : BoardId rig) → IslandChecker.State rig.boards[i].kind
  | ⟨0,_⟩ => {ext := {board := {}}, rsm := 4, stk := 192}

private def level (restore : Bool) : ProgramM rig Unit := do
  let pin : TtlOut rig := .master 0 (p := 8)
  pin.high
  wait 160·ns
  if restore then pin.low
  wait 160·ns

private abbrev rfRig : Rig := ⟨#[⟨.rwg .full,0,fun _ => 0⟩]⟩

private def conservativeEntry : Except String Unit := do
  let inv : IdleInvariant rfRig := {board := fun _ => {}}
  let entry : (i : BoardId rfRig) → IslandChecker.State rfRig.boards[i].kind
    | ⟨0,_⟩ => {ext := {board := {}}}
  if h : ∀ i, (inv.auditAt i (entry i)).isOk = true then
    let facts ← EntryState.derive (r := rfRig) (.single 0) inv entry (fun i _ => h i)
    let wire := (facts.initial.lookup (.generator 0 0)).getD {}
    unless wire.sbg.active.tone.isNone && wire.sbg.staged.isNone &&
        rampClearOrder .full wire.sbg.active.axes.1.order true == 3 &&
        rampClearOrder .full wire.sbg.active.axes.2.order true == 3 do
      throw "idle AP0 was used to infer a known generator"
  else throw "default RWG entry"

private def verifyIdle : Except String Unit := do
  conservativeEntry
  let inv : IdleInvariant rig := {board := fun _ => {pins := ⟨256,0⟩}}
  let _ ← CheckedTransition.register inv "pulse" fabric entries (level true)
  let empty : TaskTable rig := ⟨#[]⟩
  if (empty.register inv fabric entries).isOk then throw "accepted empty table"
  let elastic : TaskTable rig := ⟨#[("elastic",(Source.Inbox.mk (0 : BoardId rig) 1).arrived.await)]⟩
  if (elastic.register inv fabric entries).isOk then throw "accepted synchronization in a task"
  let high : (i : BoardId rig) → IslandChecker.State rig.boards[i].kind
    | ⟨0,_⟩ => {ext := {board := {ttl := 256}}, rsm := 4, stk := 192}
  if (CheckedTransition.register inv "bad entry" fabric high (level true)).isOk then
    throw "accepted non-idle entry"
  let low (i : BoardId rig) : IslandChecker.State rig.boards[i].kind := {(entries i) with stk := 151}
  let overlap ← CheckedTransition.register inv "overlap" fabric low (level true)
  if ((overlap.invoke 0).run {}).isOk then throw "accepted task below STK floor"
  if (CheckedTransition.register inv "stuck" fabric entries (level false)).isOk then throw "TTL"
  if (CheckedTransition.registerPaths inv "choice" fabric entries (level true) (level false)).isOk then
    throw "bypass left marker asserted"
  let s : NodeState (RwgExt .full) := {ext := {board := {}}}
  let b := s.ext.board
  let test (board : RwgState .full) := IdleBoard.audit {} (.rwg .full) {s with ext := {s.ext with board}}
  if (test {b with pdm := 0x1110}).isOk then throw "gate"
  if (test {b with portReady := #v[0,1,0,0]}).isOk then throw "cooldown"
  let tones := b.tones.set 7 (b.tones[7].set 0 1)
  if (test {b with tones}).isOk then throw "staging"
  let captured := b.captured.set 0 (some (Vector.ofFn fun row => tones[row][0]))
  if (test {b with tones,captured}).isOk then throw "amplitude"
  let rates := b.tones.set 6 (b.tones[6].set 0 0x02000000)
  let running := b.captured.set 0 (some (Vector.ofFn fun j => rates[j][0]))
  if (test {b with tones := rates, captured := running}).isOk then throw "active derivative"
  let hot : IdleBoard := {nominal := fun i => if i == 0 then some (42,1) else none}
  if (hot.audit (.rwg .full) s).isOk then throw "nominal"
  let dsp : NodeState RspExt := {ext := {board := {dac := #v[0,7]}}}
  if (IdleBoard.audit {} .rsp dsp).isOk then throw "standby"

rtdef increment : Source.Callable ⟨#[]⟩ [("n",.index)] [.index] :=
  fun (n : .index) => do return Source.Expr.binary .addIndex n (.lit 1)

private def sharedCalls : Code Unit := do
  let x ← variableReg 5
  Assembly.call increment [x] [x]
  Assembly.call increment [x] [x]

private def checkArithmetic : Except String Unit := do
  let (_, a) ← assemble .master sharedCalls
  let (_, b) ← assemble .rsp sharedCalls
  let (_, c) ← assemble (.rwg .f1) sharedCalls
  unless a.symbols.length == 1 && a.symbols == b.symbols && a.symbols == c.symbols &&
      a.words == b.words && a.words == c.words do throw "shared arithmetic target or deduplication"
  if (assemble .rsp (Assembly.call increment [] [])).isOk then throw "invalid arithmetic ABI"
  if (assemble .master (do for _ in [:121] do discard slot : Code Unit)).isOk then
    throw "oversized Controller window"

/-- Independent assembly reference for the 380-word arithmetic replay.
Production polling is built in CatSeq.Controller.Coordinator. -/
private def referenceShots (count : Reg) (stopAddress : Storage.ScratchIndex) (shot : Code Unit) : Code Unit := do
  let remaining ← slot
  copy remaining count
  let addr ← variableReg stopAddress.val
  let stop ← slot
  let active ← slot
  loopWhile (do
    scratch stop addr
    alu .equ stop stop (.imm 0)
    alu .neq active remaining (.imm 0)
    alu .and_ active active (.reg stop)
    return active) do
      shot
      alu .sub remaining remaining (.imm 1)

private def image : Except String ((Reg × Reg) × Image) := assemble .master (reserveRing := true) do
  let total ← variableReg
  let faults ← variableReg
  let cmd ← variableReg 2
  let opcode ← slot
  let count ← slot
  let start ← mark
  waitHostCmd 1
  scratch opcode cmd
  assign cmd 3
  scratch count cmd
  assign cmd 2
  dispatch opcode #[
    referenceShots count 4 (Assembly.call increment [total] [total]),
    (do emit (List.replicate 300 (.nop .next)); alu .add total total (.imm 7))]
    (alu .add faults faults (.imm 1))
  finish (.jumpAbs start)
  return (total,faults)

private def runUntil (im : Image) (s : NodeState MasterExt) (done : NodeState MasterExt → Bool) :
    Except String (NodeState MasterExt) := do
  let mut u := s
  for _ in [:2500] do
    if done u then return u
    let some next := fetchStep im.words u | throw s!"replay failed at PC {u.pc}"
    u := next
  throw "Controller replay exceeded fetch budget"

namespace Fleet
private abbrev board : BoardDescriptor := ⟨.master,0,fun _ => 0⟩
private abbrev rig3 : Rig := ⟨#[board,board,board]⟩
private def delivery : BarrierRoute := ⟨.rtlink,⟨38,29⟩,4,0,40,4⟩
private def fab : SyncFabric rig3 := .coordinated ⟨0,rfl,[(1,delivery),(2,delivery)],65535,5,0,by decide,by decide,by decide⟩
private def domains : Except String Unit := do
  let rack : Rig := ⟨#[board,⟨.flex Flex.installed,0,fun _ => 0⟩,⟨.rwg .basic,0,fun _ => 0⟩]⟩
  let edge : BarrierRoute := ⟨.rtlink,{},0,0,20,0⟩
  let make := fun (rows : List (BoardId rack × BarrierRoute)) =>
    SyncFabric.ofRoutes (r := rack) 0 rows 65535 7 16
  let d ← make [(2,edge)]
  unless d.members == [0,2] && (SyncFabric.single (1 : BoardId rack)).members == [1] do
    throw "lost physical domain address"
  for bad in [make [], make [(0,edge)], make [(2,edge),(2,edge)], make [(1,edge)],
      make [(2,{edge with link := .ttlTrigger})], SyncFabric.ofRoutes (r := rack) 2 [(0,edge)] 1 2 3] do
    if bad.isOk then throw "invalid synchronization domain"

private def seed : NodeState MasterExt := {ext := {board := {}}}
private def entry : (i : BoardId rig3) → IslandChecker.State rig3.boards[i].kind
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => {seed with stk := 256, rsm := 4}
private def abi : RTMQ.Controller.Protocol := {
  command := 1, args := 2, status := 3, decision := 4, state := 6, stopTag := 7,
  capacity := 8, capacityFits := by decide}

private structure Event where
  time : Nat
  node : Fin 3
  frame : Frame

private def settle (images : Array (BoardId rig3 × Image)) (start : Vector (NodeState MasterExt) 3)
    (offline : Option (Fin 3) := none) :
    Except String (Vector (NodeState MasterExt) 3) := do
  let mut states := start
  let mut queue : List Event := []
  for _ in [:30000] do
    let mut next : Option (Nat × Fin 3) := none
    for i in List.finRange 3 do
      unless images.any (·.1 == i) do continue
      let u := states[i]
      let tick := if u.holdAt.isNone then some u.wallClock
                  else if u.rsm.getLsbD 2 then u.ext.deadline else none
      if let some t := tick then
        if next.all (t < ·.1) then next := some (t,i)
    if let e :: rest := queue then
      if next.all (e.time ≤ ·.1) then
        let s := states[e.node]
        let f := e.frame
        let some u := receiveData s (max s.wallClock e.time) (f[2].truncate 20) f[1] f[0]
            (if f[2].getLsbD 20 then 4 else 0) | throw "frame delivery"
        if u.resumeMisaligned then throw "early dispatch"
        states := states.set e.node u
        queue := rest
        continue
    let some (_,i) := next | return states
    let s := states[i]
    let some (_,im) := images.find? (·.1 == i) | throw "missing image"
    let some u := if s.holdAt.isSome then timerEvent s else do
        let ins ← im.words[s.pc]?.bind decode
        stepLocal s ins false
      | throw s!"board {i} at PC {s.pc}"
    states := states.set i u
    if s.ext.sent.head? != u.ext.sent.head? then
      if let some (cycle,f) := u.ext.sent.head? then
        for dst in List.finRange 3 do
          if f[3].toNat == dst.val || (dst != 0 && f[3] == 65535 && images.any (·.1 == dst)) then
            unless images.any (·.1 == dst) do throw "unicast to inactive board"
            if offline == some dst then continue
            let t := cycle + (if i == dst then 1 else 40)
            let (before,after) := queue.span (·.time ≤ t)
            queue := before ++ ⟨t,dst,f⟩ :: after
  throw "three-board execution budget"

private def physical : AddressMap rig3 :=
  ⟨fun i => ⟨0,Fin.ofNat 65535 i.val⟩,by decide⟩

private def gap : Except String Unit := do
  domains
  let active : IdleInvariant rig3 := {
    board := fun _ => {pins := ⟨256,0⟩} }
  let skip (i : BoardId rig3) : IslandChecker.State rig3.boards[i].kind :=
    if i == 1 then {entry i with pc := 7, holdAt := some 1} else entry i
  let inactive := TtlOut.master (r := rig3) 1 (p := 8)
  let worker := TtlOut.master (r := rig3) 2 (p := 8)
  let bad : TaskTable rig3 := ⟨#[("bad",inactive.pulse 1·us)]⟩
  let tasks : TaskTable rig3 := ⟨#[("pulse",worker.pulse 1·us),("quiet",wait 1·us)]⟩
  let routes ← SyncFabric.ofRoutes (r := rig3) 0 [(2,delivery)] 65535 5 0
  if (bad.register active routes skip).isOk then throw "accepted inactive payload"
  if (tasks.register active (.single 0) skip).isOk then
    throw "accepted an inactive worker"
  let table ← tasks.register active routes skip
  let peer : Peer := ⟨2,12,22⟩
  let selector ← Experiment.compileTasks table abi
  let compile (p : Peer) (observed : Option (BoardId rig3 → Word)) := do
    let resident ← Primary.prepare routes active physical abi (fun _ _ => p) 30 observed
      (fun _ _ _ _ _ _ clocks => do unless clocks.length == 1 do throw "wrong worker count")
    resident.link (some selector)
  let adr (i : BoardId rig3) : Word := if i == 1 then 0x80000001 else BitVec.ofNat 32 i.val
  if (compile peer none).isOk || (compile peer (some fun i => BitVec.ofNat 32 i.val)).isOk ||
      (compile {peer with node := 1} (some adr)).isOk then throw "missing broadcast isolation"
  if (AddressMap.check (r := rig3) fun _ => ⟨0,0⟩).isOk then throw "alias"
  let split ← AddressMap.check (r := rig3) fun i =>
    if i == 1 then ⟨1,0⟩ else ⟨0,if i == 0 then 0 else 9⟩
  let moved := {peer with node := 9}
  let install (a : AddressMap rig3) (c : Protocol) (p : Peer) (host : Word) :=
    Primary.prepare routes active a c (fun _ _ => p) host >>= fun resident => resident.link (some selector)
  let _ ← install split abi moved 30
  let shifted ← AddressMap.check (r := rig3) fun i =>
    if i == 0 then ⟨0,7⟩ else split.resolve i
  let _ ← install shifted {abi with controller := 7} moved 30
  if (install shifted abi moved 30).isOk || (install split abi peer 30).isOk ||
      (install split abi moved 9).isOk then throw "wrong physical target"
  let images ← compile peer (some adr)
  unless images.map Prod.fst == #[0,2] do throw "changed logical indices"
  let mut s ← settle images (.replicate 3 seed)
  for (op,j) in ([0,1,2] : List Nat).zipIdx do
    let t := 30 + max s[0].wallClock s[2].wallClock
    let epoch := BitVec.ofNat 32 (j+1)
    let some m := receiveData s[0] t 2 1 epoch | throw "argument deposit"
    let some m := receiveData m (t+5) 4 epoch (BitVec.ofNat 32 op) | throw "Experiment selector"
    let command := if op == 2 then Primary.parkOpcode else Primary.runOpcode
    let some m := receiveData m (t+10) 1 epoch command | throw "command deposit"
    if j == 1 then
      let stalled ← settle images (s.set 0 m) (some 2)
      if stalled[0].ext.scratch[6] == epoch then throw "quiet task bypassed missing worker"
    s ← settle images (s.set 0 m)
    unless s[0].ext.scratch[6] == epoch do throw "missing completion"
  unless s[0].rsm == 0 && s[2].rsm == 0 && s[2].ext.board.trace.length == 2 &&
      s[1].wallClock == 0 && s[1].ext.board.trace.isEmpty do throw "sparse fleet park"

/-- Start each side case from the same armed fleet. The machine's status
    frame acknowledges the submitted epoch even for a rejection. -/
private def compare (im : Array (BoardId rig3 × Image)) (start : Vector (NodeState MasterExt) 3)
    (c : Command) (stop : Bool) (events : List (Input 2)) : Except String Unit := do
  let some ref := (Input.request c :: events).foldlM (Coordinator.step abi 1) ⟨{},.standby⟩
    | throw "invalid reference trace"
  let t := 30 + (start.toList.map (·.wallClock)).foldl max 0
  let some m := receiveData start[0] t 7 c.epoch (if stop then 1 else 0) | throw "stop deposit"
  let some m := receiveData m (t+10) 2 c.count c.argsEpoch | throw "args deposit"
  let some m := receiveData m (t+15) 4 c.epoch 0 | throw "selector"
  let some m := receiveData m (t+20) 1 c.epoch c.opcode | throw "request deposit"
  let after ← settle im (start.set 0 m)
  let m := after[0]
  unless m.ext.scratch[6] == c.epoch && m.ext.scratch[7] == ref.session.rejected &&
      m.ext.scratch[13] == ref.session.serial do throw "machine status disagrees with reference"
  let parked := ref.phase == .parked
  for s in after do
    unless (s.rsm == 0) == parked && s.holdAt.isSome && s.ext.board.ttl == 0 &&
        s.ext.board.trace.length == 2 * ref.session.serial.toNat do throw "fleet exit mismatch"
  if ref.session.serial != 0 then
    for tag in [11,12,21,22] do
      unless m.ext.scratch[2*tag]! == ref.session.serial do throw "missing worker receipt"

private def replacement {idle : IdleInvariant rig3} (primary : Primary.Resident fab idle)
    (payload : Experiment.Package fab idle) (a : CheckedTransition fab idle idle)
    (fleet : Array (BoardId rig3 × Image)) (result : Vector (NodeState MasterExt) 3) :
    Except String Unit := do
  let next ← Experiment.compileRun (.step a)
  let second ← primary.link (some next)
  let tick := 40 + (result.toList.map (·.wallClock)).foldl max 0
  let some args := receiveData result[0] tick 2 0 2 | throw "park args"
  let some park := receiveData args (tick+10) 1 2 Primary.parkOpcode | throw "park command"
  let parked ← settle fleet (result.set 0 park)
  let table : Source.Buffer rig3 .input 2 := ⟨0,1⟩
  let data : Install.Section rig3 := ⟨⟨table.object,.scp 100⟩,#[0,0]⟩
  let plan ← Primary.Replacement.plan primary payload next 7 [data]
  let evidence (old : Bool) := plan.regions.map fun x =>
    (⟨x.board,x.address,if old then plan.old else plan.new,
      if old then x.prior else x.target,0,true⟩ : Primary.Replacement.Evidence rig3)
  let snapshot (states : Vector (NodeState MasterExt) 3) : Recovery.Snapshot rig3
    | ⟨0,_⟩ => states[0]
    | ⟨1,_⟩ => states[1]
    | ⟨2,_⟩ => states[2]
  let s := snapshot parked
  let begin := Primary.Replacement.beginUpdate plan
  let old := evidence true
  let readback := evidence false
  let writes := plan.regions.map (·.writes)
  if (begin (snapshot result) old).isOk || (begin s readback).isOk then throw "unsafe park"
  for bad in [{parked[0] with excEnable := 2},{parked[0] with excFlags := 2}] do
    if (begin (snapshot (parked.set 0 bad)) old).isOk then throw "EXC at warm park"
  let staged ← begin s old
  let x :: rest := readback | throw "missing readback"
  for bad in [old,rest,x :: readback,{x with revision := plan.old} :: rest,
      {x with revision.abi := "wrong"} :: rest,{x with icf := 0x80000000} :: rest,
      {x with drained := false} :: rest,{x with ich := x.ich.pop} :: rest] do
    if (staged.commit s bad writes).isOk then throw "accepted incomplete replacement"
  let corrupt := snapshot (parked.set 0 {parked[0] with ext.scratch := parked[0].ext.scratch.set! 200 9})
  let changed := snapshot (parked.set 1 {parked[1] with tcsMem := parked[1].tcsMem.set! 32 99})
  if (begin corrupt old).isOk || (staged.commit changed readback writes).isOk ||
      (staged.commit s readback writes.tail).isOk || (staged.commit s readback (writes.map (·.pop))).isOk then
    throw "lost persistent state or partial ICH writes"
  let recovered ← begin s old
  let ready ← recovered.commit s readback writes
  let now := 40 + (parked.toList.map (·.wallClock)).foldl max 0
  let resume ← settle second #v[← ready.resume 0 now,← ready.resume 1 now,← ready.resume 2 now]
  let now := 40 + (resume.toList.map (·.wallClock)).foldl max 0
  let some args := receiveData resume[0] now 2 1 3 | throw "second args"
  let some cmd := receiveData args (now+10) 1 3 0 | throw "second command"
  let final ← settle second (resume.set 0 cmd)
  unless ready.verified.length == 3 && final[0].ext.scratch[13] == 2 &&
      final.toList.all (·.ext.board.trace.length == 6) do throw "wrong replacement history"

def check : Except String Unit := do
  let inv : IdleInvariant rig3 := {board := fun _ => {pins := ⟨256,0⟩}}
  let pulse : ProgramM rig3 Unit := parAll ((List.finRange rig3.boards.size).map fun (i : BoardId rig3) => do
    let h : rig3.boards[i].kind = .master := (by decide : ∀ j : BoardId rig3, rig3.boards[j].kind = .master) i
    let pin : TtlOut rig3 := .master i (p := 8) (h := h)
    pin.pulse ⟨40⟩)
  let tasks : TaskTable rig3 := ⟨#[("pulse",pulse),("quiet",wait 320·ns)]⟩
  let table ← tasks.register inv fab entry
  let peers (i : BoardId rig3) (_ : i ≠ fab.leader) : RTMQ.Controller.Peer :=
    ⟨⟨i.val,by have := i.isLt; change i.val < 3 at this; omega⟩,
      Fin.ofNat 8192 (10+i.val),Fin.ofNat 8192 (20+i.val)⟩
  let ready : IdleInvariant rig3 := {board := fun _ => {pins := ⟨256,0⟩,direction := 255}}
  let armed := {seed with ext.board := {dio := #v[255,0,0,0],extTtlIn := fun _ => 1}}
  let initial : (i : BoardId rig3) → IslandChecker.State rig3.boards[i].kind
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => {armed with stk := 256,rsm := 4}
  let a ← CheckedTransition.register ready "pulse" fab initial pulse
  let b ← CheckedTransition.register ready "quiet" fab initial (wait 320·ns)
  let primary ← Primary.prepare fab ready physical abi peers 30
  let trigger : TrigIn rig3 := {board := 0, source := .gpio 0}
  if (Experiment.compileRun (.seq (.awaitTrigger {trigger with readTag := true}) (.step a))).isOk then
    throw "tagged trigger without a consumer"
  if (Experiment.compileRun (.seq (.awaitTrigger ({board := 1, source := .gpio 0} : TrigIn rig3)) (.step a))).isOk then
    throw "worker trigger escaped ownership"
  let payload ← Experiment.compileRun (.seq (.awaitTrigger trigger) (.choose 0 (.times 2 (.step a)) (.step b)))
  let fleet ← primary.link (some payload)
  let start ← settle fleet (.replicate 3 armed)
  let atTick := 30 + (start.toList.map (·.wallClock)).foldl max 0
  let some args := receiveData start[0] atTick 2 1 1 | throw "run args"
  let some launch := receiveData args (atTick+10) 1 1 Primary.runOpcode | throw "run"
  let held ← settle fleet (start.set 0 launch)
  unless held[0].rsm == 0x80 && held[0].ext.scratch[6] == 0 do throw "missing Experiment wait"
  let some go := resumeAt held[0] (held[0].wallClock + 200) | throw "trigger"
  let result ← settle fleet (held.set 0 go)
  let observed := result[0].ext.board.trace.map (·.cycle)
  unless observed.length == 4 && result[0].ext.scratch[6] == 1 &&
      result.toList.all (fun u => u.ext.board.trace.map (·.cycle) == observed &&
        u.ext.board.ttl == 0 && u.stk == 0) do throw s!"Experiment exit {observed}"
  replacement primary payload a fleet result
  let one := peers 1 (by decide)
  if (abi.checkLayout [one,one]).isOk ||
      (abi.checkLayout [{one with accepted := abi.command}]).isOk ||
      (abi.checkLayout [{one with accepted := one.completed}]).isOk ||
      (abi.checkLayout [{one with node := abi.controller}]).isOk then
    throw "accepted aliased control layout"
  let service ← Primary.prepare fab inv physical abi peers 30
  let picked ← Experiment.compileTasks table abi
  let changed ← Experiment.compileTasks table {abi with decision := 700}
  if (service.link (some changed)).isOk then throw "accepted wrong selector ABI"
  let installed ← service.link (some picked)
  let instrumented ← Primary.prepare fab inv physical abi peers 30 none
    (fun _ _ _ _ _ _ clocks => do unless clocks.length == 2 do throw "worker timing receipts")
  let im ← instrumented.link (some picked)
  unless installed.map (·.2.words) == im.map (·.2.words) do throw "independent task link drift"
  let mut s ← settle im (.replicate 3 seed)
  for bad in ([⟨2,0,1,2⟩,⟨1,0,1,0⟩,⟨1,3,1,1⟩,⟨1,0,9,1⟩] : List Command) do
    compare im s bad false []
  compare im s ⟨1,0,0,1⟩ false [.poll false]
  compare im s ⟨1,0,2,1⟩ true [.poll true]
  compare im s ⟨1,0,1,1⟩ false [.poll false,.accepted 0,.accepted 1,.release,
    .returned,.completed 0 1,.completed 1 1,.report,.poll false]
  compare im s ⟨1,1,0,1⟩ false [.parkAck 0,.parkAck 1,.report]
  for ((op,n),j) in ([(0,2),(1,1),(0,1),(2,0)] : List (Nat × Nat)).zipIdx do
    let epoch := BitVec.ofNat 32 (j+1)
    let t := 30 + (s.toList.map (·.wallClock)).foldl max 0
    let some m := receiveData s[0] t 2 (BitVec.ofNat 32 n) epoch | throw "argument deposit"
    let some m := receiveData m (t+5) 4 epoch (BitVec.ofNat 32 op) | throw "Experiment selector"
    let command := if op == 2 then Primary.parkOpcode else Primary.runOpcode
    let some m := receiveData m (t+10) 1 epoch command | throw "command deposit"
    s ← settle im (s.set 0 m)
    unless s[0].ext.scratch[7] == 0 && s[0].ext.scratch[6] == epoch do throw "command ack"
  let edges := s[0].ext.board.trace.map (·.cycle)
  -- IS1 positive-ICH layout. See ADR 11 for the reviewed stream change.
  checkReference "Controller fleet" "a675d5aff40b0c2013a5df6ae0f357137c3cc275d3c9a05feb614ba9600ca728"
    (im.map (·.2.words))
  unless edges == [4329,4289,1852,1812,891,851] && s.toList.all (fun u => u.rsm == 0 && u.holdAt.isSome &&
      u.ext.board.ttl == 0 && u.ext.board.trace.map (·.cycle) == edges) do
    throw "expected three synchronized pulses on all three boards"
  -- A warm restart preserves epoch 4 and serial 4. The next pulse must be shot 5.
  let wake := 40 + (s.toList.map (·.wallClock)).foldl max 0
  for i in List.finRange 3 do
    let some u := resumeAt s[i] wake | throw "warm restart failed"
    s := s.set i u
  s ← settle im s
  let t := 30 + (s.toList.map (·.wallClock)).foldl max 0
  let some m := receiveData s[0] t 2 1 5 | throw "restart args"
  let some m := receiveData m (t+5) 4 5 0 | throw "restart selector"
  let some m := receiveData m (t+10) 1 5 0 | throw "restart command"
  s ← settle im (s.set 0 m)
  unless s[0].ext.scratch[6] == 5 && s[0].ext.scratch[7] == 0 && s[0].ext.scratch[13] == 5 &&
      s.toList.all (fun u => u.holdAt.isSome && u.ext.board.trace.length == 8) do
    throw "warm restart lost session state"
end Fleet

/-- Exercise the exact signed range and both arms through real fetches.
    The two trips must agree on duration, including the exit pad. -/
private def checkTransfers : Except String Unit := do
  let sym : SymTab := ⟨#[0,127,128,ichCapacity-1,ichCapacity],ichCapacity⟩
  unless relative sym 0 1 == some 127 && relative sym 0 2 == none &&
      relative sym 128 0 == some 128 && relative sym 129 0 == none &&
      (absolute sym 3).isSome && (absolute sym 4).isNone do throw "PTR reach"
  let table := RelocTerm.indexedAbs 32 0 2
  unless (resolveTerm ⟨#[10,11,12],20⟩ 0 table).isSome &&
      (resolveTerm ⟨#[10,12,13],20⟩ 0 table).isNone &&
      (resolveTerm ⟨#[10,11,13],20⟩ 0 table).isNone do throw "dispatch stride"
  for (n,form) in [(124,LoopFooter.direct),(125,.viaJump)] do
    unless LoopFooter.fits n == (form == .direct) do throw "footer reach"
    let blocks := #[LinkBlock.mk [.glo 18 2,.nop .next] (.fallthrough 1),
      ⟨List.replicate n (.nop .next) ++ form.update 18 19,form.test 19 1 1⟩,
      ⟨[],form.back 1 1⟩,⟨form.exitPad,.haltHold⟩]
    let some (_,im) := linkProgram blocks | throw "footer layout"
    let s : Master.State := {ext.board := {}}
    let some mid := runImage im (2+n+5+(if form == .direct then 0 else 1)) s
      | throw "backedge"
    let some done := runImage im (n+5+(if form == .direct then 3 else 1)) mid
      | throw "exit pad"
    unless mid.pc == 2 && mid.wallClock == 2+n+form.cycles && done.pc+1 == im.size &&
        done.wallClock == mid.wallClock+n+form.cycles do throw "unequal loop costs"

def check : Except String Unit := do
  checkTransfers
  Fleet.check
  Fleet.gap
  checkArithmetic
  verifyIdle
  let inv : IdleInvariant rig := {board := fun _ => {pins := ⟨256,0⟩}}
  let tasks : TaskTable rig := ⟨#[("pulse",level true)]⟩
  let slots ← tasks.register inv fabric entries
  let (_,imageWithSlot) ← assemble .master (reserveRing := true) do
    let op ← variableReg
    Experiment.dispatch slots 0 op (pure ())
  let endState ← runUntil imageWithSlot {ext := {board := {}},rsm := 4} (·.holdAt.isSome)
  unless endState.ext.board.ttl == 0 && endState.ext.board.trace.length == 2 && endState.stk == 0 do
    throw "linked slot CALL did not restore idle"
  let ((total,faults),im) ← image
  -- IS1 positive-ICH layout. See ADR 11 for the reviewed stream change.
  checkReference "Controller calls" "990a16908e1609c72db22a65a362fbccc8fc70fb76d6cfaf6d8d132ad27ed151"
    #[imageWithSlot.words,im.words]
  unless im.window == 11 && im.peak == 43 && im.words.size == 380 &&
      im.symbols == [("increment",373)] do throw "Controller arithmetic layout changed"
  let park s := runUntil im s fun u => u.holdAt.isSome
  let cmd (s : NodeState MasterExt) (op count : Word) := receiveData s (s.wallClock+40) 1 op count
  let mut s ← park {ext := {board := {}}}
  for (op,n,expected) in [(1,1,7),(0,4,11),(1,1,18),(99,1,18),(0,0,18)] do
    let some u := cmd s op n | throw "command wake"
    s ← park u
    unless s.tcsMem[total.toNat]! == expected do throw s!"opcode {op}, expected {expected}"
  unless s.tcsMem[faults.toNat]! == 1 do throw "invalid opcode"
  let some u := cmd s 0 9 | throw "command wake"
  let u ← runUntil im u fun v => v.tcsMem[total.toNat]! == 19
  let some u := receiveData u u.wallClock 2 1 0 | throw "silent stop deposit"
  let u ← park u
  unless u.tcsMem[total.toNat]! == 19 && !u.resumeMisaligned do throw "mid-loop stop"

end Tests.Controller
