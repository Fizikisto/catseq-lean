import Conversion.CatSeqToRTMQ.Indexed.Feedback
import RTMQ.Checker.IslandChecker
import RTMQ.Checker.TaskProtection
import Conversion.CatSeqToRTMQ.Indexed.Point
import Conversion.CatSeqToRTMQ.Indexed.EntryState

namespace CatSeq
open RTMQ
open RTMQ.Spec RTMQ.IR RTMQ.Lowering IslandChecker

/-- A protected handle can first appear after a write through an alias.
    Check any additional requirements against the whole linked task. -/
def CheckedTransition.additionalProtection (s : SeqState r) (initial : EntryState r)
    (i : BoardId r) : RwgProtection where
  openPorts := s.rf.resident.toList.filterMap fun (e, _) => match e with
    | .rwgPdm b p => if b == i && !initial.protectedPorts.contains e then some p else none
    | _ => none
  floors := s.rf.floors.toList.filterMap fun (e, v) => match e with
    | .generator b lane =>
      if b == i && (initial.floors.lookup e).getD 0 < v then some (lane, v) else none
    | _ => none


def CheckedTransition.elaborate (fab : SyncFabric r) (name : String) (program : CompileM r Unit)
    (facts : EntryState r) :=
  ((CompileM.withLabel name program *> CompileM.flushIsland).run {
    master := some fab.leader, shadow := facts.initial, islandEntryShadow := facts.initial,
    rf := {resident := facts.protectedPorts, floors := facts.floors}}).mapError (s!"{name}: " ++ ·)

def CheckedTransition.rigid (name : String) (s : SeqState r) :
    Except String (RigidIsland r pointDomain) := do
  let mut body : RigidIsland r pointDomain := {logicalDuration := .fixed 0, sites := fun _ => []}
  for node in s.nodes.reverse do
    let .island m := node | throw s!"{name}: expected rigid slot, register control paths separately"
    body := body.seq m
  return body

/-- The sealed result binds both endpoint audits to the same linked replay. -/
structure CheckedTransition {r : Rig} (fab : SyncFabric r) (inv target : IdleInvariant r) where
  private mk ::
  body : RigidIsland r pointDomain
  inputs : RigInput r
  replay : PointRun .loopFixed3Word body inputs fab.participates
  entryIdle : ∀ i, fab.participates i → (inv.auditAt i (inputs i).entry).isOk = true
  exitIdle : ∀ i (h : fab.participates i), (target.auditAt i (replay.runAt i h).2.exit).isOk = true
  protectedRun : ∀ i (h : fab.participates i), (inv.board i).protection.check (replay.runAt i h).1
    (replay.runAt i h).2.fetches _ (inputs i).entry = true

  /-- The extra checks are tied to the same elaboration and image. This
  evidence is erased, including the compiler environment. -/
  coverage : ∃ (name : String) (program : CompileM r Unit) (facts : EntryState r) (s : SeqState r),
    EntryState.derive fab inv (fun i => (inputs i).entry) entryIdle = .ok facts ∧
    CheckedTransition.elaborate fab name program facts = .ok ((),s) ∧
    CheckedTransition.rigid name s = .ok body ∧
    (∃ tapes, Servo.verify fab inv target tapes s replay = .ok ()) ∧
    (∀ i, (inputs i).functions = (s.env i).functions ∧
      (inputs i).callerWidth = (s.env i).callerWidth) ∧
    (∀ row ∈ EntryState.pdmRows fab target, s.shadow.lookup row.1 = some row.2) ∧
    ∀ i (h : fab.participates i), (CheckedTransition.additionalProtection s facts i).check
      (replay.runAt i h).1 (replay.runAt i h).2.fetches _ (inputs i).entry = true

namespace CheckedTransition

private def record (x : Except String α) : Except String {v // x = .ok v} :=
  match x with
  | .ok v => .ok ⟨v,rfl⟩
  | .error e => .error e

/-- Retain the pointwise evidence from a short-circuiting check, including
its original first-failing-row diagnostic. -/
private def requireRows (ok : α → Bool) (failure : α → String) :
    (rows : List α) → Except String { _u : Unit // ∀ x ∈ rows, ok x = true }
  | [] => .ok ⟨(),by simp⟩
  | x :: xs => do
    if h : ok x then
      let ⟨_,rest⟩ ← requireRows ok failure xs
      return ⟨(),by
        intro a mem
        rcases List.mem_cons.mp mem with rfl|tail
        · exact h
        · exact rest a tail⟩
    else throw (failure x)

private def endpointName : WireEndpoint r → String
  | .input i _ => s!"board {i.val} input"
  | .output i n => s!"board {i.val} output {n}"
  | .generator i n => s!"board {i.val} SBG {n}"
  | .servo i ch => s!"board {i.val} servo {ch}"
  | .rwgPdm i p => s!"board {i.val} port {p}"

/-- Target validator shared by placed, bootstrap and task-table slots. -/
def checkMachine (inv target : IdleInvariant r) (name : String) (fab : SyncFabric r)
    (entry : (i : BoardId r) → IslandChecker.State r.boards[i].kind)
    (program : CompileM r Unit) (tapes : Option (List (Servo.Input r)) := none) :
    Except String (CheckedTransition fab inv target) := do
  let program := if tapes.isSome then
    (modify (fun s : SeqState r => {s with feedback := some []}) *> program)
    else program
  if he : ∀ i, fab.participates i → (inv.auditAt i (entry i)).isOk = true then
    let ⟨facts,hf⟩ ← record (EntryState.derive fab inv entry he)
    let ⟨((),s),hs⟩ ← record (elaborate fab name program facts)
    let ⟨_,shadow⟩ ← requireRows (fun row => s.shadow.lookup row.1 == some row.2)
      (fun row => s!"{name}: {endpointName row.1} idle shadow") (EntryState.pdmRows fab target)
    let ⟨body,hb⟩ ← record (rigid name s)
    let inputs : RigInput r := fun i => ⟨(s.env i).functions, entry i, (s.env i).callerWidth⟩
    let some replay := checkPoint .loopFixed3Word body inputs fab.participates | throw s!"{name}: linked slot replay failed"
    let ⟨(),verified⟩ ← record (Servo.verify fab inv target tapes s replay)
    let ⟨_,more⟩ ← requireRows (fun mem : fab.Member =>
      let run := replay.runAt mem.val ((fab.mem_members mem.val).mp mem.property)
      (additionalProtection s facts mem.val).check run.1 run.2.fetches _ (entry mem.val))
      (fun mem => s!"{name}: board {mem.val.val}: channel protection violated during task")
      fab.members.attach
    if hx : ∀ i (h : fab.participates i), (target.auditAt i (replay.runAt i h).2.exit).isOk = true then
      if hp : ∀ i (h : fab.participates i), (inv.board i).protection.check (replay.runAt i h).1
          (replay.runAt i h).2.fetches _ (inputs i).entry = true then
        return ⟨body,inputs,replay,he,hx,hp,name,program,facts,s,hf,hs,hb,⟨tapes,verified⟩,fun _ => ⟨rfl,rfl⟩,
          fun row h => eq_of_beq (shadow row h),
          fun i h => more ⟨i,(fab.mem_members i).mpr h⟩ (List.mem_attach ..)⟩
      throw s!"{name}: RWG protection violated during task"
    for mem in fab.members.attach do
      let i := mem.val
      have h := (fab.mem_members i).mp mem.property
      (target.auditAt i (replay.runAt i h).2.exit).mapError (s!"{name}: exit board {i.val}: " ++ ·)
    throw s!"{name}: idle audit failed"
  else
    for i in fab.members do
      (inv.auditAt i (entry i)).mapError (s!"{name}: entry board {i.val}: " ++ ·)
    throw s!"{name}: idle entry audit failed"

def check (inv target : IdleInvariant r) (name : String) (fab : SyncFabric r)
    (entry : (i : BoardId r) → IslandChecker.State r.boards[i].kind)
    (program : ProgramM r Unit) : Except String (CheckedTransition fab inv target) :=
  checkMachine inv target name fab entry program.lower

/-- One rigid task, with external RSP assumptions and both endpoint
contracts verified against the selected linked execution. -/
def checkFeedback (inv target : IdleInvariant r) (name : String) (fab : SyncFabric r)
    (entry : (i : BoardId r) → IslandChecker.State r.boards[i].kind)
    (tapes : List (Servo.Input r)) (program : ProgramM r Unit) :
    Except String (CheckedTransition fab inv target) :=
  checkMachine inv target name fab entry program.lower (some tapes)

def register (inv : IdleInvariant r) (name : String) (fab : SyncFabric r)
    (entry : (i : BoardId r) → IslandChecker.State r.boards[i].kind)
    (program : ProgramM r Unit) : Except String (CheckedTransition fab inv inv) :=
  check inv inv name fab entry program

/-- Register both sides before emitting the decision. An empty bypass preserves
    the entry contract without installing an additional peripheral pulse. -/
structure Alternatives {r : Rig} (fab : SyncFabric r) (inv : IdleInvariant r) where
  normal : CheckedTransition fab inv inv
  bypass : CheckedTransition fab inv inv

def registerPaths (inv : IdleInvariant r) (name : String) (fab : SyncFabric r)
    (entry : (i : BoardId r) → IslandChecker.State r.boards[i].kind)
    (normal bypass : ProgramM r Unit) : Except String (Alternatives fab inv) := do
  return ⟨← register inv (name ++ "/normal") fab entry normal,
          ← register inv (name ++ "/bypass") fab entry bypass⟩

end CheckedTransition
end CatSeq
namespace CatSeq.CheckedTransition
open RTMQ RTMQ.Spec RTMQ.IR RTMQ.Lowering IslandChecker
variable {r : Rig} {fab : SyncFabric r} {inv target : IdleInvariant r}
/-- Each endpoint retained after elaboration is covered either by the
initial policy or by the selected extra check. A zero lower bound imposes
no constraint. protectRf introduces strictly positive bounds. -/
def Covered (s : SeqState r) (i : BoardId r) (k : BoardKind) (u : State k) : Prop :=
  (∀ j, (.rwgPdm i j,()) ∈ s.rf.resident.toList →
    RwgProtection.valid {openPorts := [j]} k u) ∧
  (∀ j v, (.generator i j,v) ∈ s.rf.floors.toList → 0 < v →
    RwgProtection.valid {floors := [(j,v)]} k u)

private theorem onePort {p : RwgProtection} {k : BoardKind} {u : State k}
    (ok : p.valid k u) (take : j ∈ p.openPorts ∨
      ∃ row ∈ p.floors, EntryState.lanePort row.1 = j) :
    RwgProtection.valid {openPorts := [j]} k u := by
  cases k <;> simp [RwgProtection.valid,RwgProtection.empty,RwgProtection.holds] at ok ⊢
  all_goals try simp [ok] at take
  rcases take with h|⟨l,⟨v,h⟩,rfl⟩
  · exact ok.1 _ h
  · exact (ok.2 l v h).1.1.2

private theorem lower {p : RwgProtection} {k : BoardKind} {u : State k}
    (ok : p.valid k u) (mem : (j,x) ∈ p.floors) (positive : 0 < v) (le : v ≤ x) :
    RwgProtection.valid {floors := [(j,v)]} k u := by
  cases k <;> simp [RwgProtection.valid,RwgProtection.empty,RwgProtection.holds] at ok ⊢
  all_goals try simp [ok] at mem
  obtain ⟨⟨⟨a,b⟩,_⟩,rest⟩ := ok.2 j x mem
  refine ⟨⟨⟨a,b⟩,positive⟩,?_⟩
  simp [Option.any_eq_true] at rest ⊢
  obtain ⟨t,h,p,q⟩ := rest
  exact ⟨t,h,⟨p.1,Nat.le_trans le p.2⟩,q⟩

theorem covered {s : SeqState r} {st : EntryState r} {i : BoardId r} {k : BoardKind} {u : State k}
    (initial : st.Inherited inv) (a : (inv.board i).protection.valid k u)
    (more : (additionalProtection s st i).valid k u) : Covered s i k u := by
  constructor
  · intro j mem
    by_cases h : st.protectedPorts.contains (.rwgPdm i j)
    · exact onePort a (initial.port i j h)
    apply onePort more
    exact .inl (List.mem_filterMap.mpr ⟨_,mem,by simp [h]⟩)
  intro j v mem pos
  by_cases h : (st.floors.lookup (.generator i j)).getD 0 < v
  · exact lower more (x := v) (List.mem_filterMap.mpr ⟨_,mem,by simp [h]⟩) pos (Nat.le_refl v)
  cases eq : st.floors.lookup (.generator i j) with
  | none => simp [eq,pos] at h
  | some x => exact lower a (initial.floor i j x eq) pos (by simpa [eq] using h)

theorem protection (t : CheckedTransition fab inv target) :
    ∃ name program facts s,
      EntryState.derive fab inv (fun i => (t.inputs i).entry) t.entryIdle = .ok facts ∧
      elaborate fab name program facts = .ok ((),s) ∧ rigid name s = .ok t.body ∧
      (∀ row ∈ EntryState.pdmRows fab target, s.shadow.lookup row.1 = some row.2) ∧
      ∀ i (h : fab.participates i) n (u : State r.boards[i].kind),
        n ≤ (t.replay.runAt i h).2.fetches →
        runImage (t.replay.runAt i h).1 n (t.inputs i).entry = some u →
        (inv.board i).protection.valid _ u ∧ (additionalProtection s facts i).valid _ u ∧ Covered s i _ u := by
  obtain ⟨a,b,c,d,h,e,f,_,_,g,k⟩ := t.coverage
  exact ⟨a,b,c,d,h,e,f,g,fun i p _ _ le run =>
    ⟨RwgProtection.checked_prefix (t.protectedRun i p) le run,
     RwgProtection.checked_prefix (k i p) le run,
     covered (EntryState.inherited h) (RwgProtection.checked_prefix (t.protectedRun i p) le run)
       (RwgProtection.checked_prefix (k i p) le run)⟩⟩
end CatSeq.CheckedTransition
