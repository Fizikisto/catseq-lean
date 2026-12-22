import Pipeline.RTMQ.Concrete
import Conversion.CatSeqToRTMQ.Observation.Epoch
import RTMQ.Checker.ShotHistory

namespace CatSeq.Observation
open RTMQ.IR RTMQ.Spec RTMQ.Lowering RTProgramCompiler ShotHistory

def fullPath {a : LinkedArtifact r d} {q : ShotRequest a j P} (c : q.Certificate) :
    MachinePath a.fab (a.imagesAt j) q.entries c.shot.exits :=
  (c.shot.prolog.append (c.shot.body.toLeg.append c.shot.parked.val)).steps

/-- The oracle gets the original program and entries, never the compiled plan. -/
abbrev Oracle (r : Rig) (α : Type) :=
  ProgramM r α → BoardStates r → BoardId r → Option (List Item)

/-- A single Master shot starts at the declared entry clock. The oracle
derives normalization from source effects before inspecting any execution. -/
def masterOracle : Oracle r α := fun p entries i => do
  if h : r.boards[i].kind = .master then
    let initial := asMaster h (entries i)
    let x ← masterExposure p Template.Schema.empty.lowerBinding {} i
      (.shot initial.wallClock) initial.ext.board.ttl
    return x.events.map Item.effect ++ [.broadcast]
  else none

/-- Contract for a complete uninterrupted Master shot. Producers must
supply the linked image, a legal entry, and the terminal protocol cost.
Neither the witness history nor a trace-dependent origin is an input. -/
def RefinesMaster [Source.Vocabulary r Γ E] (p : Source.Build r Γ E α) (b : Template.Binding Γ.schema)
    (input : Inputs r E) (i : BoardId r) (image : Array Word)
    (entry : ImageReplay.Machine .master) (terminal : Nat) : Prop :=
  ∃ a x result fetches exit,
    observe p b input (masterLevels i entry.ext.board.ttl) = some (a,.last x) ∧
    projectMaster i (.shot entry.wallClock) entry.ext.board.ttl x.region = some result ∧
    ImageReplay.Observed .master image fetches entry exit result.events ∧
    (∀ pin : Fin 32, ∀ h : r.boards[i].kind = .master,
      exit.ext.board.ttl.getLsbD pin.val = x.exit (.master i h pin)) ∧
    exit.holdAt = some (result.timing.finish + terminal) ∧ exit.stk = entry.stk ∧
    exit.rsm = 0 ∧ exit.pendingResume = false ∧ exit.resumeMisaligned = false

section
variable {r : Rig} {a : PointArtifact r} {P α : Type}

structure Agreement (p : ProgramM r α) (q : ShotRequest a 0 P) (expect : Oracle r α) where
  cert : q.Certificate
  exactTrace : ∀ i, ∃ xs, expect p q.entries i = some xs ∧ Records i (fullPath cert) xs

/-- Optional translation validation. Reconstruct the executions from the
    certified inputs. Reject any missing board, unexpected cut or extra effect. -/
def checkHistory (p : ProgramM r α) (q : ShotRequest a 0 P) (expect : Oracle r α) :
    Option (Agreement p q expect) := do
  let cert ← q.certify
  let traces ← gather r.boards.size fun i => record i (fullPath cert)
  if h : ∀ i, expect p q.entries i = some (traces i).val then
    return ⟨cert,fun i => ⟨_,h i,(traces i).property⟩⟩
  else none

/-- Successful compilation and observation certification for the same
    source and request. Movable setup and call bodies are executed, but
    only observable effects and synchronization cuts constrain the oracle. -/
theorem compilePoint_refined {p : ProgramM r α} {fab : BroadcastPlan r} {env : RigEnv r}
    {q : ShotRequest a 0 P} {expect : Oracle r α}
    (ok : compileWithResult fab p env = .ok (x,a)) (accepted : (checkHistory p q expect).isSome) :
    IndexedOrigin fab p env x ∧
    (∃ cache, (p.lower).elaborateForLink env (some fab.master) =
      .ok (x,a.rtProgram,⟨a.env,cache⟩)) ∧
    ∃ c : q.Certificate, c.shot.inputs = q.inputs ∧
      a.rtProgram.reference q.io 0 q.initial = some c.shot.refExit ∧
      MachineRTProgramRun fab (a.imagesAt 0) q.entries c.shot.exits ∧
      ∀ i, (∀ off, off < c.shot.body.blockCount i → ∃ b, (a.plans i).blocks[1+off]? = some b ∧
        Nonempty (BlockPlacement (a.imagesAt 0 i) (a.plans i).sym (b.atIndex 0) (1+off))) ∧
        (c.shot.exits i).holdAt.isSome ∧ (c.shot.exits i).resumeMisaligned = false ∧
        (c.shot.exits i).stk = (q.entries i).stk ∧
        observeIsland _ (c.shot.exits i).ext.board = c.shot.refExit.observation i ∧
        ∃ xs, expect p q.entries i = some xs ∧ Records i (fullPath c) xs ∧
          ∀ ys, Records i (fullPath c) ys → xs = ys := by
  let evidence := (checkHistory p q expect).get accepted
  obtain ⟨source,lowered,ref,run,final⟩ := compilePoint_certified ok evidence.cert
  refine ⟨source,lowered,evidence.cert,evidence.cert.inputs_eq,ref,run,fun i => ?_⟩
  obtain ⟨held,aligned,stack,_⟩ := evidence.cert.sound.2.2 i
  obtain ⟨xs,hx,hs⟩ := evidence.exactTrace i
  exact ⟨evidence.cert.shot.body.placed i,held,aligned,stack,final i,xs,hx,hs,fun _ => hs.unique⟩

end
end CatSeq.Observation
