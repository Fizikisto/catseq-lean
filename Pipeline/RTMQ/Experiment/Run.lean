import Pipeline.RTMQ.Controller
import Pipeline.RTMQ.Experiment.Transition
import Pipeline.RTMQ.Onboard.Replay
import Conversion.CatSeqToRTMQ.Memory.Layout
import RTMQ.Assembly.Control
import RTMQ.Assembly.Communication
import RTMQ.Assembly.Arithmetic

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
variable {r : Rig} {s : Schema} {inst : Installation r s}

/-- One table, one Master. The immutable input holds the live slot (including
    checked timer words), run and epoch for each row. -/
structure LocalScan (inst : Installation r s) where
  private mk ::
  owner : BoardId r
  master : r.boards[owner].kind = .master
  first : Nat
  stride : Nat
  count : Nat
  words : Array Word
  start : Nat
  finish : Nat
  arms : Array (LinkedArm s words)

namespace LocalScan
open RTMQ.Assembly

structure Boundary where
  host : Word
  results : RTMQ.Storage.FrameTag
  stop : RTMQ.Storage.FrameTag
  request : Bool

private def poll (remaining : Reg) (c : Boundary) : Code Unit := do
  assign 2 (RTMQ.Storage.scratchWord c.stop 1).val
  scratch 3 2
  alu .equ 3 3 (.imm 0)
  alu .and_ remaining remaining (.reg 3)

end LocalScan
end Pipeline.RTMQ.Onboard

namespace CatSeq.Experiment
open Source RTMQ RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Assembly
open Pipeline.RTMQ.Onboard RTMQ.Controller.Onboard
variable {r : Rig} {fab : SyncFabric r} {a b z : IdleInvariant r}

private inductive Action {r : Rig} (fab : SyncFabric r)
  | transition {a b : IdleInvariant r} (t : CheckedTransition fab a b)
  | sample (inv : IdleInvariant r) (pin : Fin 32)
  | select {a : IdleInvariant r} (table : Choices fab a) (abi : Controller.Protocol)
  | beginRows (first stride : Nat) (boundary : Option LocalScan.Boundary)
  | row (p : Plan s) (stride : Nat)
  | endRows

private abbrev Body {r : Rig} (fab : SyncFabric r) := Build r (arguments []) (Action fab) Unit

private def action (x : Action fab) : Body fab := Build.add (.emit (.external x 0 {}))

/-- The builder carries the exact entry and return invariants. Only the
checked constructors can introduce a transition or a coherent decision. -/
structure Run {r : Rig} (fab : SyncFabric r) (a b : IdleInvariant r) where
  private mk ::
  private program : Body fab

def Run.step (t : CheckedTransition fab a b) : Run fab a b :=
  ⟨action (.transition t)⟩

def Run.seq (x : Run fab a b) (y : Run fab b z) : Run fab a z :=
  ⟨x.program *> y.program⟩

def Run.times (n : Nat) (x : Run fab a a) : Run fab a a :=
  ⟨Build.loop (.counted n) x.program⟩

private def decision (fab : SyncFabric r) := Cell.mk fab.leader "decision"

def Run.choose (pin : Fin 32) (yes no : Run fab a b) : Run fab a b :=
  ⟨action (.sample a pin) *>
    Build.branch (.nonzero (decision fab)) yes.program no.program .path⟩

def Run.awaitTrigger (input : TrigIn r) : Run fab a a := ⟨waitTrigger input⟩

/-- The reserved range begins just after the Controller variables and
    ends before the first possible task-relative variable (STK + 32). -/
private def counter (depth : Nat) : Code Reg := do
  unless depth < fixedGprLimit do throw "Experiment counters exceed reserved window"
  return BitVec.ofNat 8 (RegisterWindow.taskFloor + depth)

private def selection {fab : SyncFabric r} (table : Choices fab idle)
    (abi : Controller.Protocol) (i : BoardId r) : Code Unit := do
  if i == fab.leader then
    let address ← counter 0
    let observed ← counter 1
    assign address (Storage.scratchWord abi.decision 0).val
    scratch observed address
    assign address (Storage.scratchWord abi.args 1).val
    scratch condReg address
    alu .neq condReg condReg (.reg observed)
    whenMask condReg do
      emit [lowRsm 0]
      finish .haltHold
    assign address (Storage.scratchWord abi.decision 1).val
    scratch condReg address
  Primary.resync fab i .decision
  -- Dispatch temporaries start above the resident window. Each arm
  -- establishes its own audited STK and restores STK zero on return.
  emit (writeWord stkAddr (BitVec.ofNat 32 RegisterWindow.driverWidth) ++
    List.replicate stkReadGap (.nop .next))
  let index ← slot
  copy index condReg
  dispatch table i index (do emit [lowRsm 0]; finish .haltHold)

private structure Window where
  stride : Nat
  boundary : Option LocalScan.Boundary

private structure Frame where
  depth : Nat := 0
  rows : Option Window := none
  span : Option (Nat × Nat) := none
  resume : Option Nat := none

private def emitAction (i : BoardId r) (s : Frame) : Action fab → Code Frame
  | .transition t => do t.invoke i; return s
  | .sample inv pin => do
    unless (inv.board fab.leader).direction.getLsbD pin.val do throw "decision pin must be input"
    if i == fab.leader then
      let mask ← counter s.depth
      assign mask (2^pin.val)
      readCSR condReg ttlAddr
      alu .and_ condReg condReg (.reg mask)
      alu .neq condReg condReg (.imm 0)
    Primary.resync fab i .decision
    return s
  | .select table abi => do selection table abi i; return s
  | .beginRows first stride boundary => do
    emit (writeWord stkAddr (BitVec.ofNat 32 slotBase) ++ List.replicate stkReadGap (.nop .next))
    assign (window stride) first
    return {s with rows := some ⟨stride,boundary⟩}
  | .endRows => do
    emit leave
    return {s with rows := none}
  | .row p stride => do
    let ptr := window stride
    for j in [:stride] do
      scratch (window j) ptr
      alu .add ptr ptr (.imm 1)
    emit [runningRsm]
    let start ← mark
    let finish := start+p.blocks.size
    for b in p.blocks do
      emit b.body
      RTMQ.Assembly.finish (b.term.relocate start)
    RTMQ.Assembly.finish (.jumpAbs (finish+1+p.service.size))
    for b in p.service do
      emit b.body
      RTMQ.Assembly.finish (b.term.relocate start)
    return {s with span := some (start,finish)}

/-- The row epilogue can stop the shared counted loop early. Only an
explicit request suspends it, and resumption polls stop again. -/
private def checkpoint (s : Frame) (remaining : Reg) : Code Frame := do
  let some ⟨stride,some c⟩ := s.rows | return s
  assign 2 c.host.toNat
  assign 3 c.results.val
  send 2 3 (window (stride-2)) (window (stride-1))
  LocalScan.poll remaining c
  if !c.request then return s
  alu .neq condReg remaining (.imm 0)
  let block ← whenMask condReg do
    let block ← awaitCut [lowRsm 0] [runningRsm]
    LocalScan.poll remaining c
    return block
  return {s with resume := some block}

private def emitter (fab : SyncFabric r) (i : BoardId r) :
    ControlIR.Emitter r (arguments []) (Action fab) Frame where
  enter := fun _ s => pure s
  flush := pure
  leaf := fun op s => do
    match op with
    | .emit (.external x 0 _) => emitAction i s x
    | .emit (.sync (.trigger input start)) =>
      if i == fab.leader then
        discard (Entry.boundary i ({} : Entry.Frame r) (.trigger input start))
      Primary.resync fab i .wake
      return s
    | .wait t =>
      unless t.lower == 0 && t.upper == 0 do throw "unexpected timed policy operation"
      return s
    | _ => throw "unsupported Experiment operation"
  branch := fun policy test _ _ yes no s _ => do
    unless policy == .path && test == .nonzero (decision fab) do throw "invalid Experiment decision"
    discard (Assembly.choose .mask condReg (fun _ _ => yes s) (fun _ _ => no s))
    return s
  iterate := fun kind period setup _ _ body s _ => do
    let .counted count := kind | throw "expected counted policy loop"
    let .wait t := setup | throw "unexpected Experiment loop setup"
    unless t.lower == 0 && t.upper == 0 && period.isNone do throw "unexpected Experiment loop timing"
    unless count < 2^32 do throw "Experiment count overflow"
    if count == 0 then return s
    let k ← match s.rows with
      | some w => pure (window (w.stride+1))
      | none => counter s.depth
    assign k count
    let top ← mark
    let out ← body {s with depth := s.depth+1}
    alu .sub k k (.imm 1)
    let out ← checkpoint out k
    alu .neq condReg k (.imm 0)
    whenMask condReg do finish (.jumpAbs top)
    return {out with depth := s.depth}
  monitor := fun _ _ _ _ => throw "unsupported Experiment monitor"
  select := fun _ _ _ _ _ _ => throw "unsupported Experiment selection"

private def rows (fab : SyncFabric r) (p : Plan s) (first count stride : Nat)
    (boundary : Option LocalScan.Boundary) : Body fab := do
  action (.beginRows first stride boundary)
  Build.loop (.counted count) (action (.row p stride))
  action .endRows

private def assemble (program : Body fab) (returning : Bool) :
    Except String (Array (BoardId r × Frame × Assembly.Object)) := do
  let (_,block) ← @Build.run _ _ _ _ program .shell
  let ir ← ControlIR.prepare (fun _ => {localState := true}) block
  fab.members.toArray.mapM fun i => do
    let (f,obj) ← prepareObject r.boards[i].kind (do
      if returning then readCSR retryReg lnkAddr
      let out ← (emitter fab i).assemble ir.shell {}
      if returning then finish (.retReg retryReg)
      return out)
    let entries := f.resume.toList.map fun b => ("ParameterRequest",b)
    return (i,f,{obj with entries := entries ++ obj.entries})

end CatSeq.Experiment

namespace Pipeline.RTMQ.Onboard.LocalScan
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard RTMQ.Assembly
variable {r : Rig} {s : Schema} {inst : Installation r s}

def compile (inst : Installation r s) (table : Buffer r .input n) (frame : Nat) :
    Except String (LocalScan inst) := do
  let .single i := inst.fabric | throw "board-local scan requires a single Master"
  unless inst.schedule.epochs.cuts.isEmpty do throw "scan rows require one rigid epoch"
  unless i == table.owner do throw "remote scan table"
  Memory.checkLayout [⟨table.object,.scp frame⟩] []
  let p := (← inst.image i).plan
  let stride := 2+p.inputs.size+p.timers.size
  unless stride+2 ≤ RTMQ.RegisterWindow.driverWidth && n > 0 && n % stride == 0 do throw "invalid scan dimensions"
  if h : r.boards[i].kind = .master then
    let #[(_,f,obj)] ← Experiment.assemble
      (Experiment.rows (.single i) p (2*frame) (n/stride) stride none) false | throw "scan member"
    let some (start,finish) := f.span | throw "missing scan body"
    let some (sym,words) := linkProgram obj.blocks | throw "scan link failed"
    discard (obj.finish .master true sym words)
    let pc (j : Nat) := (sym.entryPc[j]?).elim (.error "scan symbol" : Except String Nat) .ok
    let arms ← p.arms.mapM fun a => do placeArm words a (← pc (start+a.block))
    return ⟨i,h,2*frame,stride,n/stride,words,← pc start,← pc finish,arms⟩
  throw "scan needs a Master"

theorem dimensions {n : Nat} {table : Buffer r .input n} {frame : Nat} {job : LocalScan inst}
    (ok : compile inst table frame = .ok job) :
    Memory.checkLayout [⟨table.object,.scp frame⟩] [] = .ok () ∧
    job.first = 2*frame ∧ job.count = n/job.stride ∧ 0 < job.count ∧
    ∃ im, inst.image job.owner = .ok im ∧ job.stride = 2+im.plan.inputs.size+im.plan.timers.size := by
  unfold compile at ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨_,memory,h⟩ := Source.Block.bind_ok ok
  obtain ⟨im,installed,h⟩ := Source.Block.bind_ok h
  split at h <;> try contradiction
  rename_i legal
  split at h <;> try contradiction
  obtain ⟨fleet,_,h⟩ := Source.Block.bind_ok h
  rcases fleet with ⟨xs⟩
  rcases xs with _ | ⟨⟨i,f,obj⟩,_|⟨y,ys⟩⟩ <;> try contradiction
  delta compile.match_5 at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := Source.Block.bind_ok h
  obtain ⟨_,_,h⟩ := Source.Block.bind_ok h
  obtain ⟨_,_,h⟩ := Source.Block.bind_ok h
  obtain ⟨_,_,h⟩ := Source.Block.bind_ok h
  cases h
  refine ⟨memory,rfl,rfl,?_,im,installed,rfl⟩
  have dims : n > 0 ∧ n % (2 + im.plan.inputs.size + im.plan.timers.size) = 0 := by
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at legal
    exact ⟨legal.1.2,legal.2⟩
  apply Nat.div_pos _ (by omega)
  apply Nat.le_of_not_gt
  intro small
  rw [Nat.mod_eq_of_lt small] at dims
  omega

structure Table (scan : LocalScan inst) where
  private mk ::
  rows : Array (Shot inst)
  data : Array Word

/-- Bind the entire table before admitting any row. This does not relink. -/
def bind (scan : LocalScan inst) (session : Session) (run : Word)
    (rows : Array (List (String × Template.Value))) : Except String (Table scan) := do
  unless rows.size == scan.count && run != 0 do throw "wrong scan length or run"
  let mut data := #[]
  let mut points := #[]
  for (args,j) in rows.toList.zipIdx do
    let epoch := BitVec.ofNat 32 (j+1)
    let shot ← inst.bind {session,run,epoch,count := 1} args
    let [(_,_,slot)] := shot.vectors | throw "scan projection"
    data := data ++ slot.toArray ++ #[run,epoch]
    points := points.push shot
  return ⟨points,data⟩

structure Result where
  ticket : Ticket
  positions : List (String × LogicalPosition)
  trace : Replay.Trace

/-- Preload and verify once. From the first fetch through the final park the
    only state transitions are machine instructions, including the back edge. -/
def replay (scan : LocalScan inst) (table : Table scan) (key : Session)
    (idle : IdleBoard) (entry : NodeState MasterExt) : Except String (Array Result) := do
  let some first := table.rows[0]? | throw "empty scan"
  unless first.ticket.session == key && entry.pc == 0 && entry.stk == 0 && entry.holdAt.isNone do
    throw "wrong session or entry"
  idle.audit .master entry
  let mut u := entry
  for (w,j) in table.data.toList.zipIdx do
    u := {u with ext.scratch := u.ext.scratch.set! (scan.first+j) w}
  let mut results := #[]
  let mut origin := none
  let mut events := #[]
  for _ in [:(scan.count+1)*scan.words.size] do
    if u.holdAt.isSome then break
    if u.pc == scan.start then
      let some shot := table.rows[results.size]? | throw "extra scan row"
      let [(_,_,slot)] := shot.vectors | throw "invalid scan slot"
      let live := slot ++ [shot.ticket.run,shot.ticket.epoch]
      unless live.zipIdx.all (fun (w,j) => readTcs u.toCoreState (window j) == some w) do
        throw "incorrect scan slot"
      origin := some u.wallClock
      events := #[]
    if u.pc == scan.finish then
      let some t := origin | throw "missing scan start"
      let some shot := table.rows[results.size]? | throw "invalid scan end"
      unless (u.wallClock-t : Nat) == shot.duration.cycles.toNat && u.ext.deadline.isNone do
        throw "scan duration"
      idle.audit .master u
      results := results.push (⟨shot.ticket,shot.positions,{start := t,elapsed := u.wallClock-t,events}⟩ : Result)
      origin := none
    let some op := scan.words[u.pc]?.bind decode | throw "missing scan word"
    let some v := fetchStep scan.words u | throw s!"scan PC {u.pc}"
    if let some t := origin then
      let out ← ImageReplay.outputs u.wallClock u.toCoreState op .master v.ext.board
      events := events ++ out.map fun e => {e with cycle := e.cycle-t}
    u := v
  unless results.size == scan.count && u.holdAt.isSome && u.stk == 0 do throw "scan failed to park"
  return results

end Pipeline.RTMQ.Onboard.LocalScan

namespace CatSeq
open RTMQ RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Assembly
variable {r : Rig} {fab : SyncFabric r} {idle : IdleInvariant r}

namespace Experiment

private inductive Imports
  | closed
  | selector (args decision : Storage.FrameTag)
  | scan (tags : List Storage.FrameTag) (host : Word)

private def tags (a : Controller.Protocol) :=
  [a.command,a.args,a.status,a.stopTag,a.state,a.decision]

private def Imports.accepts (abi : Controller.Protocol) (host : Word) : Imports → Bool
  | .closed => true
  | .selector a d => abi.args == a && abi.decision == d
  | .scan layout destination => tags abi == layout && destination == host

/-- Relocatable per-member blocks, sealed with only the Controller fields
used by the Experiment. Installation never traverses the source again. -/
structure Package {r : Rig} (fab : SyncFabric r) (idle : IdleInvariant r) where
  private mk ::
  boards : Array (BoardId r × Assembly.Object)
  private imports : Imports
  members : boards.toList.map Prod.fst = fab.members

private theorem assembled_order {b : Body fab} {rows} (h : assemble b true = .ok rows) :
    (rows.map fun (i,_,obj) => (i,obj)).toList.map Prod.fst = fab.members := by
  unfold assemble at h
  obtain ⟨⟨_,block⟩,_,h⟩ := Source.Block.bind_ok h
  obtain ⟨ir,_,h⟩ := Source.Block.bind_ok h
  simp only [Array.toList_map,List.map_map]
  refine (Primary.order (expected := id) h ?_).trans (List.map_id _)
  intro i y done
  obtain ⟨⟨_,_⟩,_,eq⟩ := Source.Block.bind_ok done
  cases eq
  rfl

private def package (program : Body fab) (required : Imports) :
    Except String (Package fab idle) :=
  match h : assemble program true with
  | .error e => .error e
  | .ok boards => .ok ⟨boards.map (fun (i,_,obj) => (i,obj)),required,assembled_order h⟩

def compileRun (run : Run fab idle idle) : Except String (Package fab idle) :=
  package run.program .closed

def compileTasks (tasks : Choices fab idle) (abi : Controller.Protocol) :
    Except String (Package fab idle) := do
  if tasks.isEmpty then throw "empty task table"
  package (action (.select tasks abi)) (.selector abi.args abi.decision)

end Experiment

def Primary.Resident.combined (obj payload : Assembly.Object) :=
  obj.blocks ++ payload.blocks.map fun b => {b with term := b.term.relocate obj.blocks.size}

def Primary.Resident.link {fab : SyncFabric r} (resident : Primary.Resident fab idle)
    (program : Option (Experiment.Package fab idle)) : Except String (Array (BoardId r × Image)) := do
  let some pkg := program | throw "no Experiment installed"
  unless pkg.imports.accepts resident.abi resident.host do throw "incompatible Experiment imports"
  resident.boards.mapM fun (i,obj) => do
    let some payload := pkg.boards.toList.lookup i | throw "incomplete Experiment"
    let blocks := Primary.Resident.combined obj payload
    let some (sym,words) := linkProgram blocks | throw "unresolved Experiment"
    let entries := obj.entries ++ payload.entries.map (fun (n,b) => (n,obj.blocks.size+b))
    return (i,← {obj with entries}.finish r.boards[i].kind true sym words)

theorem Primary.Resident.linked_members {a : Primary.Resident fab idle}
    {pkg : Experiment.Package fab idle} {fleet} (ok : a.link (some pkg) = .ok fleet) :
    fleet.toList.map Prod.fst = fab.members := by
  unfold link at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rw [← a.members]
  rw [← Array.toArray_toList (xs := a.boards)] at ok
  apply Primary.order ok
  intro i y h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_,_,eq⟩ := Source.Block.bind_ok h
  cases eq
  rfl

namespace Experiment
open Pipeline.RTMQ.Onboard RTMQ.Controller.Onboard
variable {inst : Installation r s}

structure ScanImage (scan : LocalScan inst) where
  private mk ::
  image : Image

structure ScanProgram {i : BoardId r} (idle : IdleInvariant r) (scan : LocalScan inst) where
  private mk ::
  package : Package (.single i) idle

/-- A complete single-Master run. The timed body can only touch declared
    output pins in balanced pairs. The atom hold survives each such pair. -/
def compileScan {i : BoardId r} (abi : Controller.Protocol) (host : Word)
    (scan : LocalScan inst) (load : CheckedTransition (.single i) idle live)
    (restore : CheckedTransition (.single i) live idle)
    (resultTag : Storage.FrameTag) (request : Bool) : Except String (ScanProgram (i := i) idle scan) := do
  unless i == scan.owner do throw "remote scan"
  let layout := resultTag :: tags abi
  discard (Storage.layout .master (.input (scan.first/2) ((scan.stride*scan.count+1)/2) ::
    layout.map fun t => .mailbox t.val))
  let pins := (live.board i).pins
  let mut value := pins.value
  let some effects := inst.island.ttlWrites i | throw "non-TTL scan"
  for (mask,v) in effects do
    unless mask &&& pins.mask == mask && mask &&& (pins.value ||| (live.board i).direction) == 0 do
      throw "scan needs declared outputs"
    if v == mask then value := value ||| mask
    else if v == 0 then value := value &&& ~~~mask
    else throw "unsupported scan write"
  unless value == pins.value do throw "scan failed to restore live state"
  let control : LocalScan.Boundary := ⟨host,resultTag,abi.stopTag,request⟩
  let plan := (← inst.image i).plan
  let body : Body (.single i) := do
    action (.transition load)
    rows (.single i) plan scan.first scan.count scan.stride (some control)
    action (.transition restore)
  return ⟨← package body (.scan (tags abi) host)⟩

def ScanProgram.link {i : BoardId r} {scan : LocalScan inst}
    (program : ScanProgram (i := i) idle scan) (resident : Primary.Resident (.single i) idle) :
    Except String (ScanImage scan) := do
  let #[(_,image)] ← resident.link (some program.package) | throw "wrong membership"
  return ⟨image⟩

/-- Only the explicit request PC admits a new binding. The supervisor
    reads back the inactive row before releasing the suspended program.
    Epoch and run in the previous slot belong to the held invocation. -/
def release (scan : LocalScan inst) (bound : ScanImage scan) (key : Session) (next : Shot inst)
    (u : NodeState MasterExt) : Except String (NodeState MasterExt) := do
  unless bound.image.symbols.lookup "ParameterRequest" == some u.pc && u.holdAt.isSome &&
      u.rsm == 0 && u.stk.toNat == slotBase && u.ext.deadline.isNone && !u.pendingResume &&
      u.toCoreState.excClean do
    throw "not at a parameter request"
  let some run := readTcs u.toCoreState (window (scan.stride-2)) | throw "missing run"
  let some last := readTcs u.toCoreState (window (scan.stride-1)) | throw "missing epoch"
  let some ptr := readTcs u.toCoreState (window scan.stride) | throw "missing row pointer"
  unless next.ticket.run == run && next.ticket.count == 1 && last.toNat < scan.count &&
      ptr.toNat == scan.first + last.toNat*scan.stride do throw "wrong run or position"
  let [(_,inputs,slot)] := next.vectors | throw "invalid membership"
  let values := (List.range scan.stride).map fun j => u.ext.scratch[ptr.toNat+j]!
  unless values == slot ++ [run,next.ticket.epoch] do throw "incomplete parameter row"
  let receipt : Receipt := ⟨next.ticket,0,scan.owner.val,inputs,values.take slot.length⟩
  let phase := step key (.idle last.toNat) (.prepare next.request)
  unless step key phase (.commit [receipt]) == .running next.request 0 do throw "uncommitted snapshot"
  let some resumed := resumeAt u (u.wallClock+holdArmCycles) | throw "failed resume"
  return resumed

/-- Public compatibility statement without exposing the private import descriptor. -/
def Package.accepts (pkg : Package fab idle) (abi : Controller.Protocol) (host : Word) :=
  pkg.imports.accepts abi host

variable {pkg : Package fab idle}

/-- The assembled payload contains exactly one returned object per member
in fabric order. The private builder cannot be forged by a client. -/
def Produced (pkg : Package fab idle) (program : Body fab) : Prop :=
  ∃ boards, assemble program true = .ok boards ∧
    pkg.boards = boards.map (fun (i,_,obj) => (i,obj)) ∧
    pkg.boards.toList.map Prod.fst = fab.members

private theorem produced {b : Body fab} {req : Imports} (ok : package b req = .ok pkg) :
    Produced pkg b ∧ pkg.imports = req := by
  unfold package at ok
  split at ok <;> try contradiction
  rename_i rows assembled
  cases ok
  exact ⟨⟨rows,assembled,rfl,assembled_order assembled⟩,rfl⟩

theorem compiled_run {run : Run fab idle idle} (ok : compileRun run = .ok pkg) :
    Produced pkg run.program ∧ ∀ abi host, pkg.accepts abi host := by
  obtain ⟨fromRun,h⟩ := produced (req := .closed) ok
  exact ⟨fromRun,fun _ _ => by simp [Package.accepts,h,Imports.accepts]⟩

theorem compiled_tasks {tasks : Choices fab idle} {abi : Controller.Protocol}
    (ok : compileTasks tasks abi = .ok pkg) :
    Produced pkg (action (.select tasks abi)) ∧ tasks.isEmpty = false ∧ ∀ other host, pkg.accepts other host ↔
      other.args = abi.args ∧ other.decision = abi.decision := by
  unfold compileTasks at ok
  split at ok
  · contradiction
  rename_i h
  obtain ⟨fromTasks,imports⟩ := produced (req := .selector abi.args abi.decision) ok
  exact ⟨fromTasks,by simpa using h,fun other host => by
    simp [Package.accepts,imports,Imports.accepts]⟩

theorem scan_compiled {i : BoardId r} {scan : LocalScan inst} {abi : Controller.Protocol}
    {host : Word} {load : CheckedTransition (.single i) idle live}
    {restore : CheckedTransition (.single i) live idle} {resultTag : Storage.FrameTag}
    {request : Bool} {pr : ScanProgram (i := i) idle scan}
    (ok : compileScan abi host scan load restore resultTag request = .ok pr) :
    i = scan.owner ∧
    (Storage.layout .master (.input (scan.first/2) ((scan.stride*scan.count+1)/2) ::
      (resultTag :: tags abi).map fun t => .mailbox t.val)).isOk ∧
    (∃ body, Produced pr.package body) ∧ pr.package.accepts abi host := by
  simp only [compileScan] at ok
  split at ok <;> try contradiction
  rename_i eq
  obtain ⟨_,layout,rest⟩ := Source.Block.bind_ok ok
  split at rest <;> try contradiction
  obtain ⟨value,h,step⟩ := Source.Block.bind_ok rest
  split at step <;> try contradiction
  obtain ⟨plan,_,finish⟩ := Source.Block.bind_ok step
  obtain ⟨pkg,actual,rfl'⟩ := Source.Block.bind_ok finish
  cases rfl'
  refine ⟨eq_of_beq eq,?_,⟨_,(produced actual).1⟩,?_⟩
  · have checked {α} {x : Except String α} {u : Unit} (h : discard x = .ok u) : x.isOk := by
      cases x <;> first | rfl | contradiction
    exact checked layout
  · simp [Package.accepts,(produced actual).2,Imports.accepts]

theorem linked_scan {i : BoardId r} {scan : LocalScan inst}
    {pr : ScanProgram (i := i) idle scan} {resident : Primary.Resident (.single i) idle}
    {out : ScanImage scan} (ok : pr.link resident = .ok out) :
    ∃ j, resident.link (some pr.package) = .ok #[(j,out.image)] := by
  unfold ScanProgram.link at ok
  obtain ⟨fleet,h,eq⟩ := Source.Block.bind_ok ok
  rcases fleet with ⟨l⟩
  rcases l with _ | ⟨⟨j,x⟩,_|⟨y,ys⟩⟩
  · contradiction
  · change Except.ok (α := ScanImage scan) ⟨x⟩ = .ok out at eq
    cases eq
    exact ⟨j,h⟩
  · contradiction
end Experiment
end CatSeq
