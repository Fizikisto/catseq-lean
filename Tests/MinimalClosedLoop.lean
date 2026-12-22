import Examples.ClosedLoop

namespace Tests.MinimalClosedLoop
open RTMQ.Spec RTMQ.IR RTMQ.Lowering CatSeq RTProgramCompiler

export Examples.ClosedLoop (pair rig wide fabric loopFabric ttlFabric rf0 ttl0 trig0 program closedLoop ttlArtifact)

private theorem layoutAccepted : (closedLoop loopFabric).isOk := by decide +kernel

private def ofOk (result : Except String α) (ok : result.isOk) : α :=
  match result with
  | .ok value => value

def linked := ofOk (closedLoop loopFabric) layoutAccepted

private def masterEntry (qualifyAt : Nat) : NodeState MasterExt :=
  let tape (t : Nat) : Word := (if t == 100 then 1 else 0) ||| (if t ≥ qualifyAt then 2 else 0)
  {ext := {board := {ttl := 1, dio := #v[255,0,1,0], extTtlIn := tape}}}

private def feedbackEntries : BoardStates rig
  | ⟨0,_⟩ => masterEntry 300
  | ⟨1,_⟩ => {ext := {board := {}}}

private def feedbackIO : RTProgramInputs rig Nat where
  islandStart := fun t _ => t
  finishIsland := Nat.add
  trigger := fun _ s => some {s with externalState := 135}
  barrier := fun phase _ s => some (if phase == .initial then
    {s with externalState := s.externalState+31} else s)
  -- The leaf reads ten cycles after issue. The next attempt also includes
  -- GPIO call/return, the wake and decision barriers, and the retry footer.
  call := fun _ _ s => some (if s.externalState+10 ≥ 300 then 2 else 0,
    {s with externalState := s.externalState+118})

private def feedbackInitial : RTProgramState rig Nat :=
  ⟨2,0,fun i => observeIsland _ (feedbackEntries i).ext.board,0⟩

private abbrev feedbackCode (j : wide.Index) :=
  shotCode linked.fab linked.env linked.plans linked.rtProgram j

private def discriminatePath (j : wide.Index) (fn : Nat) (s : NodeState MasterExt) :
    Option (CallEvidence (feedbackCode j) 0 fn s Nat) := do
  let plan := linked.plans 0
  let blocks := ProgramCFG.blocksAt plan.blocks j
  let first := (← blocks.findIdx? (fun b => b.term == .haltHold))+1
  let env := (feedbackCode j).env 0
  let lib ← compileRTFunc env.functions first s.stk.toNat env.callerWidth
  let (entry,_) ← lib.callTarget? fn
  let observe := fun (e : MasterExt) =>
    let dir := e.board.dio.getD 0 0
    let inputs := e.board.extTtlIn (s.wallClock+10) ^^^ e.board.dio.getD 1 0
    ((e.board.ttl &&& ~~~dir) ||| (inputs &&& dir)).toNat
  let semantics : PeripheralSemantics .master Nat := {
    step := fun op p => match op with
      | .ttlRead => some (p,some (BitVec.ofNat 32 p))
      | _ => none }
  let ⟨im,run⟩ ← checkReferenceRun env.functions
    (blocks.extract 0 first) semantics observe fn 1 env.callerWidth s [(entry,true)]
  if h : im = (feedbackCode j).images 0 then
    return ⟨semantics,observe,1,h ▸ run⟩
  else none

private def feedbackInputs (j : wide.Index) : ShotInputs (feedbackCode j) Nat where
  trigger := fun _ _ _ => some (100,0,0)
  call
    | ⟨0,_⟩ => discriminatePath j
    | ⟨1,_⟩ => fun _ _ => none

private def feedbackRequest (j : wide.Index) : ShotRequest linked j Nat :=
  ⟨feedbackIO, feedbackInitial, feedbackEntries, feedbackInputs j⟩

private def feedbackShot (j : wide.Index) := (feedbackRequest j).certify

def upperIdx : wide.Index := ⟨99952, by decide⟩

private theorem feedbackCertified : (feedbackShot 0).isSome := by decide +kernel
private theorem upperCertified : (feedbackShot upperIdx).isSome := by decide +kernel

private def Refines (j : wide.Index) (attempts : Nat) : Prop :=
  ∃ cert : CertifiedShot linked.fab linked.env linked.plans linked.rtProgram j feedbackIO
      feedbackInitial feedbackEntries,
    linked.rtProgram.reference feedbackIO j feedbackInitial = some cert.refExit ∧
    MachineRTProgramRun linked.fab (linked.imagesAt j) feedbackEntries cert.exits ∧
    cert.refExit.attempts = attempts ∧
    ∀ i, (cert.exits i).holdAt.isSome ∧ (cert.exits i).resumeMisaligned = false ∧
      (cert.exits i).stk = (feedbackEntries i).stk ∧
      observeIsland _ (cert.exits i).ext.board = cert.refExit.observation i

private theorem feedbackSound {j : wide.Index} (c : (feedbackRequest j).Certificate)
    (count : (linked.rtProgram.reference feedbackIO j feedbackInitial).map RTProgramState.attempts =
      some n) : Refines j n := by
  obtain ⟨ref,run,post⟩ := c.sound
  change linked.rtProgram.reference feedbackIO j feedbackInitial = some c.shot.refExit at ref
  rw [ref] at count
  exact ⟨c.shot,ref,run,Option.some.inj count,post⟩

theorem certifiedSecondAttempt : Refines 0 2 :=
  feedbackSound ((feedbackShot 0).get feedbackCertified) (by decide +kernel)

theorem certifiedUpperEndpoint : Refines upperIdx 1 :=
  feedbackSound ((feedbackShot upperIdx).get upperCertified) (by decide +kernel)

private def wire := ofOk ttlArtifact (by decide +kernel)

private def wireEntries : BoardStates (pair .master)
  | ⟨0,_⟩ => masterEntry 0
  | ⟨1,_⟩ => {ext := {board := {
      ttl := 1,dio := #v[255,0,1,0],
      extTtlIn := fun t => if t == 22 || t == 43 then 1 else 0}}}

private def wireSource : RTProgramInputs (pair .master) Unit where
  islandStart := fun _ _ => 0
  finishIsland := fun _ _ => ()
  trigger := fun _ _ => none
  call := fun _ _ _ => none
  barrier := fun _ _ s => some {s with observation := OutputPulse.project (some ⟨0,16,2⟩) s.observation}
  terminalPulse := fun _ => some ⟨0,16,23⟩

private def wireInitial : RTProgramState (pair .master) Unit :=
  ⟨(),0,fun i => observeIsland _ (wireEntries i).ext.board,0⟩

private def wireShot := certifyShot wire.fab wire.env wire.plans wire.rtProgram 0 wireSource wireInitial wireEntries
  {trigger := fun _ _ _ => none, call := fun _ _ _ => none}

theorem certifiedTtlPulse :
    ∃ out, MachineRTProgramRun wire.fab (wire.imagesAt 0) wireEntries out ∧
      (wire.rtProgram.reference wireSource 0 wireInitial).map (fun s => s.observation 0) =
        some (observeIsland _ (out 0).ext.board) := by
  let cert := wireShot.get (by decide +kernel)
  obtain ⟨_,ref,run,post⟩ := compileRTProgram_sound wire.ok cert
  exact ⟨cert.exits,run,by rw [ref]; exact congrArg some (post 0).2.2.2.symm⟩

private abbrev small : ParamDomain := ⟨48,2⟩
private def barrier := ofOk (compileLinked (dom := small) ttlFabric (fun _ => {})
  (.resyncBarrier .initial .wake)) (by decide +kernel)

private def fixedBarrier := certifyShot barrier.fab barrier.env barrier.plans barrier.rtProgram
  0 wireSource wireInitial wireEntries {trigger := fun _ _ _ => none, call := fun _ _ _ => none}

private theorem sameBarrier (j : small.Index) : barrier.imagesAt j = barrier.imagesAt 0 := by
  funext i
  match i with
  | ⟨0,_⟩ => rfl'
  | ⟨1,_⟩ => rfl'

/-- The barrier has no timed operand. Both the linked code and the reference
    execution are definitionally independent of the index, even before
    instantiating the symbolic index. -/
theorem barrierFamily (j : small.Index) :
    ∃ ref out, barrier.rtProgram.reference wireSource j wireInitial = some ref ∧
      MachineRTProgramRun barrier.fab (barrier.imagesAt j) wireEntries out ∧
      ∀ i, (out i).holdAt.isSome ∧ (out i).resumeMisaligned = false ∧
        (out i).stk = (wireEntries i).stk ∧
        observeIsland _ (out i).ext.board = ref.observation i := by
  rw [sameBarrier j]
  let cert := fixedBarrier.get (by decide +kernel)
  obtain ⟨_,ref,run,post⟩ := compileRTProgram_sound barrier.ok cert
  have same : barrier.rtProgram.reference wireSource j wireInitial =
      barrier.rtProgram.reference wireSource 0 wireInitial := by rfl'
  exact ⟨cert.refExit,cert.exits,same.trans ref,run,post⟩

def checkMissingTrigger : Except String Unit := do
  let q := feedbackRequest upperIdx
  unless ({q with inputs.trigger := fun _ _ _ => none} : ShotRequest linked upperIdx Nat).certify.isNone do
    throw "accepted missing trigger at the upper endpoint"

end Tests.MinimalClosedLoop
