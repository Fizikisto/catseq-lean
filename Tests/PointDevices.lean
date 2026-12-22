import Pipeline.RTMQ.Observation.PointDevices
namespace Tests.PointDevices
open CatSeq CatSeq.Source CatSeq.Template RTMQ.Spec RTMQ.IR RTMQ.Lowering
open Pipeline.RTMQ.Point Pipeline.RTMQ.Host.Coherent RTProgramCompiler

private abbrev rig := rack .f1
private def laser : Lane .f1 := ⟨32,by decide⟩
private def shot : ProgramM rig Unit := do
  wait 1·us
  laser.rf.on
  (dac .f1 2).set (.lit 0x12345)
  wait 2·us
  laser.rf.off
  (dac .f1 2).set (.lit 0xabcde)
  wait 1·us

private def gs : List Switch := [⟨250,1,true⟩,⟨750,1,false⟩]
private def ds : List SetDac := [⟨250,2,0x12345⟩,⟨750,2,0xabcde⟩]
private def initial : Fleet .f1 := ⟨{ext.board := {}},{ext.board := {}},{ext.board := {}}⟩

private theorem start : Launch initial 2 := by
  refine ⟨⟨⟨⟨⟨rfl,rfl,rfl,by decide +kernel⟩,rfl⟩,rfl,rfl,rfl,rfl⟩,?_,rfl⟩,
    ⟨⟨⟨⟨rfl,rfl,rfl,by decide +kernel⟩,rfl⟩,rfl,rfl,rfl,rfl⟩,?_,rfl⟩,
    ⟨⟨⟨⟨rfl,rfl,rfl,by decide +kernel⟩,rfl⟩,rfl,rfl,rfl,rfl⟩,?_,rfl⟩,rfl⟩
  all_goals intro e he;cases he

private theorem source : SourceRun shot gs ds 1000 := by
  refine ⟨⟨by simp [gs],by simp [ds]⟩,by decide,(),_,rfl,_,rfl,?_,rfl⟩
  exact .gate (.analog (.gate (.analog .done)))


theorem broadcast_run {a : PointArtifact rig}
    (ok : compileWithResult (fabric .f1) shot = .ok ((),a)) :
    Executes (a.imagesAt 0) initial 2 gs ds 1000 := broadcast_devices ok source start

theorem scheduled_run {a : DomainArtifact (cluster .f1)} {env k}
    (ok : CatSeq.compile (cluster .f1) shot = .ok ((),a)) (sched : a.info = .scheduled env k) :
    Executes (fun i => a.image ⟨i,(coordinated_end i).1⟩) initial 2 gs ds 1000 :=
  domain_devices ok sched source start

private def boundary : ProgramM rig Unit := do
  laser.rf.on
  (dac .f1 2).set (.lit 0x12345)
  wait 2·us
  laser.rf.off
  (dac .f1 2).set (.lit 0xabcde)

private def replay (program : ProgramM rig Unit) (first parked : Nat) : Except String Unit := do
  let (_,a) ← CatSeq.compile (cluster .f1) program
  let .scheduled .. := a.info | throw "Point did not select scheduled compilation"
  let (_,b) ← compileWithResult (fabric .f1) program
  let im := b.imagesAt 0
  for i in List.finRange rig.boards.size do
    unless a.image ⟨i,(coordinated_end i).1⟩ == im i do throw "scheduled/broadcast mismatch"
  let some u := runImage (im 0) (im 0).size initial.master | throw "master failed"
  let [frame] := u.ext.sent | throw "expected one barrier"
  let resume {k : BoardKind} (i : Nat) (s : ImageReplay.Machine k) :
      Except String (Option (ImageReplay.Machine k)) := do
    if i > 0 then return none
    let some step := ProgramCFG.deliverFrame 7 65535 route frame s | throw "barrier did not wake worker"
    return some step
  let r ← ImageReplay.replay (.rwg .f1) (im 1) initial.rf (im 1).size (resume (k := .rwg .f1))
  let d ← ImageReplay.replay .rsp (im 2) initial.analog (im 2).size (resume (k := .rsp))
  unless u.wallClock+1 == parked && u.holdAt == some parked && r.parkedAt == parked && d.parkedAt == parked do
    throw "Point shutdown"
  unless r.events == #[⟨first,.pdm 0x1101⟩,⟨first+500,.pdm 0x1111⟩] &&
      d.events == #[⟨first,.dac 2 0x12345⟩,⟨first+500,.dac 2 0xabcde⟩] do
    throw "missing or shifted Point command"
  let last := encode (.clo dacInpAddr 0xabcde .next)
  let corrupted := (im 2).map fun x => if x == last then encode (.clo dacInpAddr 0x12345 .next) else x
  let stale ← ImageReplay.replay .rsp corrupted initial.analog corrupted.size (resume (k := .rsp))
  unless stale.events == #[⟨first,.dac 2 0x12345⟩,⟨first+500,.dac 2 0x12345⟩] &&
      stale.parkedAt == d.parkedAt do throw "timing alone cannot detect stale DAC data"

  -- A late worker can still rejoin at exactly the expected terminal HOLD.
  let shifted := {initial.analog with wallClock := 1, fetchAt := 1}
  let late ← ImageReplay.replay .rsp (im 2) shifted (im 2).size (resume (k := .rsp))
  unless late.events == #[⟨first+1,.dac 2 0x12345⟩,⟨first+501,.dac 2 0xabcde⟩] &&
      late.parkedAt == parked do throw "worker launch must be checked before the final barrier"

def check : Except String Unit := do
  replay shot 252 1020
  -- Two boot cycles plus two cycles of pre-roll. The last issue adds a drain cycle.
  replay boundary 4 523

end Tests.PointDevices
