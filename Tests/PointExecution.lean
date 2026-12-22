import Pipeline.RTMQ.Observation.Point
import Tests.HostMaster
namespace Tests.PointExecution
open CatSeq CatSeq.Template CatSeq.Source CatSeq.Source.Mono CatSeq.Observation
open RTMQ.Spec RTMQ.IR RTMQ.Lowering RTProgramCompiler Pipeline.RTMQ.Point

private def fab := HostMaster.fabric
private def localFab := SyncFabric.single (0 : BoardId rack)
private def gate := HostMaster.gate
private def shot (n : Nat) : ProgramM rack Unit := gate.pulse ⟨Int.ofNat (n+1)⟩
private def pulse (n : Nat) : Fixed := .pulse gate (.fixed ⟨Int.ofNat (n+1)⟩)
private def epoch (n : Nat) : Fixed := .seq (pulse n) (.wait (.fixed 0))
private def entry : Master.State := {ext.board.ttl := 4}

private theorem launch : Master.Launch entry :=
  ⟨⟨⟨⟨rfl,rfl,rfl,by decide +kernel⟩,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
def edits (n : Nat) : List Edit := [⟨0,1,1⟩,⟨n+1,1,0⟩]
def pins (n : Nat) : Observation.Region rack :=
  ⟨⟨n+1⟩,[cmd 0 0 true,cmd (n+1) 0 false]⟩

private theorem order (n : Nat) :
    (pins n).ordered pinOffset = [cmd 0 0 true,cmd (n+1) 0 false] := by
  simp only [pins,Region.ordered,List.foldr_cons,List.foldr_nil,Region.ordered.insert]
  split <;> first | rfl | skip
  rename_i contra
  apply False.elim; apply contra
  change (0 : Int) ≤ ((n:Int)+1) - 0 - 0 - 0
  omega


private theorem admits (n : Nat) (w : Word) : Supported (shot n) Schema.empty.lowerBinding w := by
  have run : Observation.execute (arguments []).schema.lowerBinding {} 0 [0] 0 0 (pulse n) = some (pins n) := by
    unfold pulse
    rw [Observation.execute.eq_def]
    dsimp only
    rw [Time.eval_fixed]
    have zero (a : Duration) : (0 : Duration) + a = a := by
      cases a; change Duration.mk (0+_) = _;rw [Int.zero_add]
    rw [zero]
    simp [guard,pins];exact ⟨rfl,rfl⟩
  have full : Observation.execute (arguments []).schema.lowerBinding {} 0 [] 0 0 (epoch n) =
      some (pins n) := by
    rw [epoch,Observation.execute,run]
    simp only [Option.bind_eq_bind,Option.bind_some,Observation.execute,Time.eval_fixed]
    have zero (d : Duration) : d + (0 : Duration) = d := by
      cases d;change Duration.mk (_+0) = _;rw [Int.add_zero]
    simp [Region.append,zero,guard,pins]
    rfl
  have fst : Burst 0 0 [cmd 0 0 true] 1 1 := .first rfl
  have snd : Burst (n+1) 0 [cmd (n+1) 0 false] 1 0 := .first rfl
  have g : Bursts ((pins n).ordered pinOffset) (edits n) := by
    rw [order]
    exact .cons fst (by unfold withinNibble;decide) (by unfold withinNibble;decide)
      (.cons snd (by unfold withinNibble;decide) (by unfold withinNibble;decide) .nil)

  refine ⟨(),pulse n,epoch n,pins n,edits n,rfl,rfl,.seq .pulse .wait,full,by rfl,g,?_⟩
  simp [Chronological,edits]

theorem dense {n : Nat} {a : PointArtifact rack} (ok : compileWithResult fab (shot n) = .ok ((),a))
    {s : Master.State} (start : Master.Launch s) :
    Correct (shot n) (a.imagesAt 0 0) s :=
  broadcast ok (admits n _) start

theorem single {n : Nat} {a : DomainArtifact localFab} {env k}
    (ok : CatSeq.compile localFab (shot n) = .ok ((),a)) (scheduled : a.info = .scheduled env k)
    {s : Master.State} (start : Master.Launch s) :
    Correct (shot n) a.primary s :=
  domain ok scheduled (admits n _) start

private def exposure : ProgramM rack Unit := do
  Build.add (.lead (.fixed ⟨500⟩) (.emit (.edge HostMaster.marker true)))
  Build.add (.pulse gate (.fixed ⟨231⟩))
  Build.add (.emit (.edge HostMaster.marker false))

private theorem supported (w : Word) : Supported exposure Schema.empty.lowerBinding w := by
  let epoch : Fixed := .seq (.lead (.fixed ⟨500⟩) (.emit (.edge HostMaster.marker true)))
    (.seq (.pulse gate (.fixed ⟨231⟩))
      (.seq (.emit (.edge HostMaster.marker false)) (.wait (.fixed 0))))
  refine ⟨(),_,epoch,HostMaster.region ⟨231⟩,HostMaster.edits 231,rfl,rfl,
    .seq (.offset .edge) (.seq .pulse (.seq .edge .wait)),by rfl,by rfl,
    HostMaster.groups 231,?_⟩
  simp [Chronological,HostMaster.edits]

theorem multi_pin {a : DomainArtifact localFab} {env k}
    (ok : CatSeq.compile localFab exposure = .ok ((),a)) (scheduled : a.info = .scheduled env k) :
    ∀ s, Master.Launch s → Correct exposure a.primary s :=
  fun _ start => domain ok scheduled (supported _) start

theorem multi_broadcast {a : PointArtifact rack}
    (ok : compileWithResult fab exposure = .ok ((),a)) :
    ∀ s, Master.Launch s → Correct exposure (a.imagesAt 0 0) s :=
  fun _ start => broadcast ok (supported _) start

private def forked : ProgramM rack Unit :=
  Build.add (.par (.emit (.edge gate true)) (.emit (.edge HostMaster.marker true)))

private def blank : ProgramM rack Unit := pure ()

private def quiet : ProgramM rack Unit := Build.add (.wait (.fixed ⟨500⟩))

private theorem forked_ok : Supported forked Schema.empty.lowerBinding entry.ext.board.ttl := by
  let epoch : Fixed := .seq (.par (.emit (.edge gate true))
    (.emit (.edge HostMaster.marker true))) (.wait (.fixed 0))
  let reg : Region rack := ⟨0,[cmd 0 0 true,cmd 0 1 true]⟩
  have head : Burst 0 0 [cmd 0 0 true] 1 1 := .first rfl
  have pair : Burst 0 0 reg.commands 3 3 := .more (p := 1) (v := true) head rfl rfl
  refine ⟨(),_,epoch,reg,[⟨0,3,3⟩],rfl,rfl,.seq (.par .edge .edge) .wait,by rfl,
    by rfl,?_,by simp [Chronological]⟩
  exact .cons pair (by unfold withinNibble;decide) (by unfold withinNibble;decide) .nil

theorem parallel_path {a : DomainArtifact localFab} {env k}
    (ok : CatSeq.compile localFab forked = .ok ((),a)) (scheduled : a.info = .scheduled env k) :
    Correct forked a.primary entry :=
  domain ok scheduled forked_ok launch

example {a : PointArtifact rack} (ok : compileWithResult fab blank = .ok ((),a)) :
    Correct blank (a.imagesAt 0 0) entry := by
  exact broadcast ok ⟨(),_,_,⟨0,[]⟩,[],rfl,rfl,.seq .wait .wait,rfl,rfl,.nil,.nil⟩ launch

def matched (p : ProgramM rack Unit) (size : Nat) : Bool := Id.run do
  let .ok (_,a) := CatSeq.compile localFab p | return false
  let .scheduled .. := a.info | return false
  let .ok (_,b) := compileWithResult fab p | return false
  return a.primary == b.imagesAt 0 0 && a.primary.size ≤ size

example : matched (shot 999999999) 9 = true := by rfl'
example : matched exposure 13 = true := by rfl'
example : matched forked 5 = true := by rfl'
example : matched blank 4 = true := by rfl'
example : matched quiet 7 = true := by rfl'

/-- Two simultaneous source writes become one commit, with the unrelated
initial bit retained. Discharge compilation and layout as well as launch. -/
theorem merged :
    ∃ a : DomainArtifact localFab, CatSeq.compile localFab forked = .ok ((),a) ∧
      ∃ z : Master.State, runImage a.primary z.pc entry = some z ∧ Straight.Stopped z ∧
        Pipeline.RTMQ.Host.observed (Master.view z) = [⟨2,.ttl 7⟩] := by
  have compiled : matched forked 5 = true := by rfl'
  unfold matched at compiled
  simp only [Id.run] at compiled
  split at compiled <;> try contradiction
  split at compiled <;> try contradiction
  rename_i _ a ok _ env k schedule
  obtain ⟨exp,z,reference,run,stop,_,_,_,trace,_⟩ := parallel_path ok schedule
  have result : exp.events = [⟨2,.ttl 7⟩] := by
    have same := congrArg (Option.map (·.events)) reference
    exact Option.some.inj same.symm
  exact ⟨a,ok,z,run,stop,trace.trans result⟩
end Tests.PointExecution
