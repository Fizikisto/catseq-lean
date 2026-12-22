import Conversion.CatSeqToRTMQ.Control.Entry
import Conversion.CatSeqToRTMQ.Indexed.Point
import RTMQ.Conversion.ProgramToMachine.RTProgramCompiler

namespace CatSeq
open RTMQ.IR RTMQ.Lowering RTProgramCompiler RTMQ.Spec

/-- Concrete resources for local effects. They do not select timing or
placement. The same region can run with different routes and addresses. -/
structure Deployment (r : Rig) where
  routes : Source.Routes r := []
  placements : List (Source.Memory.Placement r) := []

inductive DomainInfo (r : Rig) where
  | scheduled (env : RigEnv r) (program : RTProgram r pointDomain)
  | control (entry : Entry.Compiled r)

structure DomainArtifact (fab : SyncFabric r) where
  private mk ::
  plans : fab.Member → ProgramCFG.ImageFamily pointDomain
  info : DomainInfo r

variable {r : Rig} {fab : SyncFabric r}

def DomainArtifact.image (a : DomainArtifact fab) (i : fab.Member) : Array Word := (a.plans i).image 0

def DomainArtifact.primary (a : DomainArtifact fab) :=
  a.image ⟨fab.leader,(fab.mem_members _).mpr fab.leader_active⟩

theorem DomainArtifact.linked (a : DomainArtifact fab) (i : fab.Member) :
    linkProgram (ProgramCFG.blocksAt (a.plans i).blocks 0) =
      some ((a.plans i).sym,a.image i) := (a.plans i).linked 0

/-- Inactive boards have no entry in the linked domain. Boards outside
the domain remain the responsibility of the launch environment. -/
theorem DomainArtifact.inactive (a : DomainArtifact fab) {i : BoardId r}
    (off : fab.participates i = false) :
    ∀ im, ¬ ∃ j : fab.Member, j.val = i ∧ a.image j = im := by
  rintro im ⟨j,rfl,_⟩
  have active := (fab.mem_members j.val).mp j.property
  rw [off] at active
  contradiction

/-- A routed epoch supplies the same elaboration as an indexed program.
Materialize all member objects before handing them to relocation. -/
def DomainArtifact.compileScheduled (fab : SyncFabric r)
    (built : Except String (Unit × RTProgram r pointDomain × (Σ env : RigEnv r, Libraries env))) :
    Except String (DomainArtifact fab) := do
  let (_,k,⟨env,_⟩) ← built
  let blocks ← prepareMembers fab env k
  return ⟨← linkMembers fab blocks,.scheduled env k⟩

private structure Draft (fab : SyncFabric r) (region : Entry.Region r) (retain : Bool) where
  blocks : MemberBlocks fab pointDomain
  describe : ProgramCFG.ImageFamily pointDomain → Except String (DomainInfo r)
  scheduled : ∀ plan env k, describe plan = .ok (.scheduled env k) →
    ∃ placed, Source.ControlIR.Authorized region retain fab.participates placed ∧
    (∃ cache, (ProgramM.lowerRegion () placed).elaborateForLink
      (master := some fab.leader) = .ok ((),k,⟨env,cache⟩)) ∧
    prepareMembers fab env k = .ok blocks

private def plan (fab : SyncFabric r) (region : Entry.Region r) (deployment : Deployment r) (retain : Bool) :
    Except String (Draft fab region retain) := do
  let control ← Source.ControlIR.prepare Entry.needs region
  let selected ← control.execution (!(r.boards[fab.leader].kind matches .flex _))
    retain fab.participates
  match selected with
  | .framed frame => do
    let .single i := fab | throw "local control requires a singleton domain"
    let entry ← Entry.prepare control frame i deployment.routes deployment.placements
    let fixed ← prepareFixed fab entry.object.blocks (d := pointDomain)
    let describe (linked : ProgramCFG.ImageFamily pointDomain) : Except String (DomainInfo r) := do
      let image ← entry.object.finish r.boards[i].kind true linked.sym (linked.image 0)
      return .control (entry.describe image)
    return ⟨fixed,describe,by
      intro plan env k ok
      simp only [describe,bind,Except.bind,pure,Except.pure] at ok
      split at ok <;> cases ok⟩
  | .scheduled body trace stream => do
    unless deployment.routes.isEmpty && deployment.placements.isEmpty do
      throw "local resources without an entry"
    let action := ProgramM.lowerEpochs stream.chain
    match h : action.elaborateForLink (master := some fab.leader) with
    | .error e => throw e
    | .ok ((),k,⟨env,cache⟩) =>
      match placed : prepareMembers fab env k with
      | .error e => throw e
      | .ok blocks =>
        return ⟨blocks,fun _ => .ok (.scheduled env k),by
          intro _ _ _ ok
          cases ok
          refine ⟨body,trace,?_⟩
          rw [← ProgramM.stream_eq stream]
          exact ⟨⟨cache,h⟩,placed⟩⟩

/-- One elaboration, one region plan and one relocation per member.
    A failed projection never falls back to a different execution contract. -/
def compile [res : Source.ControlIR.Result α] (fab : SyncFabric r) (program : ProgramM r α) (deployment : Deployment r := {}) :
    Except String (α × DomainArtifact fab) := do
  let (x,region) ← program.planned
  let draft ← plan fab region deployment
    (res.closed.isNone || !deployment.routes.isEmpty || !deployment.placements.isEmpty)
  let plans ← linkMembers fab draft.blocks
  let info ← draft.describe (plans ⟨fab.leader,(fab.mem_members _).mpr fab.leader_active⟩)
  return (x,⟨plans,info⟩)

theorem compile_result [res : Source.ControlIR.Result α] {fab : SyncFabric r} {program : ProgramM r α}
    {deployment : Deployment r} {x : α} {a : DomainArtifact fab}
    (ok : compile fab program deployment = .ok (x,a)) :
    ∃ region, program.planned = .ok (x,region) ∧
      ∀ env k, a.info = .scheduled env k →
        ∃ placed, Source.ControlIR.Authorized region
          (res.closed.isNone || !deployment.routes.isEmpty || !deployment.placements.isEmpty)
          fab.participates placed ∧
        ProgramM.AccountedEpochs placed.epochs ∧
        (∃ exit : SeqState r, ProgramM.IndexedRun placed.epochs {master := some fab.leader} exit) ∧
        (∃ cache, (ProgramM.lowerRegion () placed).elaborateForLink
          (master := some fab.leader) = .ok ((),k,⟨env,cache⟩)) ∧
        layoutMembers fab env k = .ok a.plans := by
  unfold compile at ok
  cases h : program.planned with
  | error e => simp [h, bind, Except.bind] at ok
  | ok pair =>
    obtain ⟨result,region⟩ := pair
    simp only [h, bind, Except.bind, pure, Except.pure] at ok
    split at ok <;> try contradiction
    rename_i draft hd
    split at ok <;> try contradiction
    rename_i plans hl
    split at ok <;> try contradiction
    rename_i info hi
    cases ok
    refine ⟨region,rfl,?_⟩
    intro env k same
    change info = _ at same
    rw [same] at hi
    obtain ⟨source,trace,⟨cache,built⟩,placed⟩ := draft.scheduled _ _ _ hi
    obtain ⟨exit,body⟩ := CompileM.elaborated_result built
    obtain ⟨_,accounted,run⟩ := ProgramM.lowerRegion_source body
    refine ⟨source,trace,accounted,⟨exit,run⟩,⟨cache,built⟩,?_⟩
    unfold layoutMembers
    rw [placed]
    exact hl

theorem compile_control_sites [Source.ControlIR.Result α] {fab : SyncFabric r} {program : ProgramM r α}
    {deployment : Deployment r} {x : α} {a : DomainArtifact fab}
    (ok : compile fab program deployment = .ok (x,a))
    (info : a.info = .scheduled env k) (i : fab.Member) :
    ∃ stop, ControlSites (Placed (a.plans i) 0) (env i.val).callerWidth k 0 1 stop := by
  obtain ⟨_,_,origin⟩ := compile_result ok
  obtain ⟨_,_,_,_,_,layout⟩ := origin env k info
  exact member_sites layout 0 i.property

private theorem prepared_entry {region : Entry.Region r}
    {control : Source.ControlIR.Region Entry.needs region} {frame : Source.ControlIR.FramePlan region} {i : BoardId r}
    {d : Deployment r} {p : Entry.Prepared r}
    (ok : Entry.prepare control frame i d.routes d.placements = .ok p) (im : RTMQ.Assembly.Image) :
    (p.describe im).image = im ∧ (p.describe im).board = i ∧
    (p.describe im).routes = d.routes ∧ (p.describe im).placements = d.placements ∧
    (p.describe im).mailboxes = (Source.Memory.mailboxes region).eraseDups ∧
    Source.Memory.checkLayout d.placements (p.describe im).mailboxes = .ok () := by
  simp only [Entry.prepare, bind, Except.bind, pure, Except.pure] at ok
  repeat first | contradiction | split at ok
  all_goals cases ok; exact ⟨rfl,rfl,rfl,rfl,rfl,by assumption⟩

private theorem finish_words {obj : RTMQ.Assembly.Object} {kind : BoardKind}
    {sym : SymTab} {im : Array Word} {image : RTMQ.Assembly.Image}
    (h : obj.finish kind true sym im = .ok image) : image.words = im := by
  simp only [RTMQ.Assembly.Object.finish,bind,Except.bind,pure,Except.pure] at h
  repeat' first | contradiction | split at h
  all_goals cases h; rfl

/-- Local control retains both its source deployment and its final relocation.
The entry and the executable member reference the same instruction bytes. -/
theorem compile_control_result [Source.ControlIR.Result α] {fab : SyncFabric r} {program : ProgramM r α}
    {d : Deployment r} {x : α} {a : DomainArtifact fab} {c : Entry.Compiled r}
    (ok : compile fab program d = .ok (x,a)) (info : a.info = .control c) :
    ∃ (region : Entry.Region r) (control : Source.ControlIR.Region Entry.needs region)
      (p : Entry.Prepared r) (fixed : MemberBlocks fab pointDomain),
      fab = .single c.board ∧ program.planned = .ok (x,region) ∧
      Source.ControlIR.prepare Entry.needs region = .ok control ∧
      (∃ frame, Entry.prepare control frame c.board d.routes d.placements = .ok p) ∧
      prepareFixed fab p.object.blocks = .ok fixed ∧ linkMembers fab fixed = .ok a.plans ∧
      p.object.finish r.boards[c.board].kind true
        (a.plans ⟨fab.leader,(fab.mem_members _).mpr fab.leader_active⟩).sym a.primary = .ok c.image ∧
      c.image.words = a.primary ∧ c.routes = d.routes ∧ c.placements = d.placements ∧
      c.mailboxes = (Source.Memory.mailboxes region).eraseDups ∧
      Source.Memory.checkLayout d.placements c.mailboxes = .ok () := by
  unfold compile at ok
  cases h : program.planned with
  | error e => simp [h, bind, Except.bind] at ok
  | ok pair =>
    obtain ⟨result,region⟩ := pair
    simp only [h, bind, Except.bind, pure, Except.pure] at ok
    split at ok <;> try contradiction
    rename_i draft hd
    split at ok <;> try contradiction
    rename_i plans hl
    split at ok <;> try contradiction
    rename_i desc hi
    cases ok
    change desc = _ at info
    rw [info] at hi
    simp only [plan,bind,Except.bind,pure,Except.pure] at hd
    split at hd <;> try contradiction
    rename_i control origin
    split at hd <;> try contradiction
    split at hd
    · split at hd <;> try contradiction
      split at hd <;> try contradiction
      rename_i p built
      split at hd <;> try contradiction
      rename_i fixed mapped
      cases hd
      simp only at hi
      split at hi <;> try contradiction
      rename_i image finished
      cases hi
      obtain ⟨e,b,rest⟩ := prepared_entry (d := d) built image
      refine ⟨region,control,p,fixed,by rw [b],rfl,origin,by rw [b]; exact ⟨_,built⟩,mapped,hl,?_,?_,rest⟩
      · simp only [b,e]; exact finished
      · rw [e]; exact finish_words finished
    · repeat' first | contradiction | split at hd
      all_goals cases hd; cases hi

end CatSeq
