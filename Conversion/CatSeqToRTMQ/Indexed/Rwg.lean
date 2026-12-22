import Conversion.CatSeqToRTMQ.Func.Call
import Conversion.CatSeqToRTMQ.Indexed.Output
import Conversion.CatSeqToRTMQ.Device.Commit
import Conversion.CatSeqToRTMQ.Device.Expansion

namespace CatSeq
/-- A ramp endpoint is a prediction, never evidence for patch omission. -/
private def SbgShadow.needsCapture (s : SbgShadow r) (ch : RfChan r) (t : StaticTone) : Bool :=
  match s.read ch with
  | some (.held prior) =>
    Source.needsCapture s.active.axes.1.order s.active.axes.2.order (.literal prior) (.literal t)
  | _ => true

theorem SbgShadow.omit_active {s : SbgShadow r} {ch : RfChan r} {t : StaticTone}
    (silent : s.needsCapture ch t = false) :
    s.read ch = some t.mode ∧ s.active.axes.1.order = 0 ∧ s.active.axes.2.order = 0 ∧ t.phaseReset = false := by
  unfold needsCapture at silent
  split at silent
  · obtain ⟨reset,freq,amp,eq⟩ := Source.needsCapture_omit silent
    rename_i prior _
    cases t
    cases prior
    simp [Source.Tone.literal] at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
    exact ⟨by assumption,freq,amp,reset⟩
  · contradiction

/-- A logical edit and its physical stop obligations use one snapshot. -/
def SbgShadow.edit (s : SbgShadow r) (ch : RfChan r) (p : TonePatch) :
    Except String (StaticTone × Bool) := do
  let some m := s.read ch | throw "RF tone shadow is unknown"
  let some t := m.held? | throw "expected steady tone"
  let (target,keep) ← Source.applyEdit ch t p
  return (target,keep || Source.owesStop s.active.axes.1.order s.active.axes.2.order)

/-- An omission remains valid in each covered arm or retry. In particular
equal frequencies alone cannot justify inheriting a different carrier. -/
theorem SbgShadow.edit_silent {s actual : SbgShadow r} {ch : RfChan r} {t : StaticTone}
    {p : TonePatch} (ok : s.edit ch p = .ok (t,false)) (covers : s.covers actual) :
    actual.active.tone = some (Source.carrierId ch,t.mode) ∧ t.phaseReset = false ∧
      actual.active.axes.1.order = 0 ∧ actual.active.axes.2.order = 0 := by
  unfold edit at ok
  cases h : s.read ch with
  | none => simp [h] at ok
  | some m =>
    cases m with
    | segment => simp [h,ToneState.held?] at ok
    | held prior =>
      simp only [h,ToneState.held?,Source.applyEdit_spec,bind,Except.bind,pure,Except.pure,
        Except.ok.injEq,Prod.mk.injEq,Bool.or_eq_false_iff] at ok
      obtain ⟨eq,dirty,stop⟩ := ok
      simp only [dirty,Bool.false_eq_true,ite_false] at eq
      subst t
      have reset : prior.phaseReset = false := by
        have quiet := Source.needsCapture_omit dirty
        have clean := quiet.1
        rw [← quiet.2.2.2] at clean
        exact clean
      have same := SbgShadow.read_iff.mp h
      simp [SbgShadow.covers,same] at covers
      simp [Source.owesStop] at stop
      exact ⟨by grind [StaticTone.mode],reset,by omega,by omega⟩

theorem Expansion.grid_quiet {s : SbgShadow r} {ch : RfChan r} {t} (ok : Expansion.grid ch s none = .ok (some t))
    (silent : s.needsCapture ch t = false) :
    s.read ch = some (.held t) ∧ s.active.axes.1.order = 0 ∧ s.active.axes.2.order = 0 ∧
    t.phaseReset = false ∧ t.amp = .zero := by
  obtain ⟨held,freq,amp,reset⟩ := SbgShadow.omit_active silent
  exact ⟨held,freq,amp,reset,(Expansion.grid_mute ok).1⟩

/-- Protected levels and uncommitted staging apply even to silent edits. -/
private def admitStatic (uses : RfUses rig) (ch : RfChan rig) (sbg : SbgShadow rig)
    (floor : Nat) (t : StaticTone) : Except String (RfUses rig) := do
  let bound := RfUses.level t.amp (some t.amp) (!t.phaseReset)
  unless floor ≤ bound do throw "protected tone amplitude or phase reset"
  unless sbg.staged.isNone do throw "uncommitted RF tone"
  return uses.observe (.generator ch.board ch.sbg) (some bound)

end CatSeq

namespace CatSeq.CompileM
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

open Internal

private def promote (w : WireState rig) : WireState rig :=
  {w with sbg := w.sbg.promote}

def commitRf (ch : RfChan rig) (updates : List (RwgCommit ch.board)) : CompileM rig Unit := do
  let op ← liftM (commitTogether updates)
  let authorized (idx : Fin 128) := updates.any fun u =>
    u.parUpd.getLsbD (idx.val / 32) && u.commitTarget.all (· == idx)
  Core.withLead ch.sbgDelay <|
    site ch.board ch.port.val (.peripheral (ch.kindEq.symm ▸ op)) none authorized
  for u in updates do
    if let some idx := u.commitTarget then
      require (authorized idx) "strobe target outside port"
      update (.generator ch.board idx) promote
    else if u.parUpd != 0 then
      for (e, w) in (← get).shadow.toList do
        if let .generator board idx := e then
          if board == ch.board && authorized idx && w.sbg.staged.isSome then update e promote
    for p in List.finRange 4 do
      if u.markMask.getLsbD p.val then
        update (.output ch.board p.val) fun w => {w with rfGate := some (u.markValue.getLsbD p.val)}

def commitPort (ch : RfChan rig) : CompileM rig Unit :=
  commitRf ch [{parUpd := 1 <<< ch.port.val}]

/-- A resident source enters the sequence with its port open. Preserve that
    entry contract when constructing full-board PDM writes for other ports. -/
def protectPort (board : BoardId rig) (p : Fin 4) (safety : RfSafetyMode) : CompileM rig Unit := do
  if safety == .muteOnStop then return ()
  let e := WireEndpoint.rwgPdm board p
  let s ← get
  if s.rf.resident.contains e then return ()
  if let some w := s.shadow.lookup e then
    require (w.pdmOpen == some true) "resident source requires an open port"
  else
    require (!s.pdmWrittenBoards.contains board)
      "declare resident ports before a full-board PDM write"
  let seed (sh : RigShadow rig) :=
    if (sh.lookup e).isSome then sh else sh.insert e {pdmSource := some 0}
  set {s with
    rf.resident := s.rf.resident.insert e ()
    newPorts := s.newPorts.insert e ()
    shadow := seed s.shadow
    islandEntryShadow := seed s.islandEntryShadow}

/-- Apply the cumulative requirements before looking up a cached body. -/
def protectRf (request : RfRequest rig α) : CompileM rig α := do
  let s ← get
  let prepared ← liftM (request.resolve s.rf.wiring s.rf.resident)
  let claims := prepared.1
  for port in claims.required do protectPort port.1 port.2 (.keepNominal .zero none)
  modify fun st => {st with rf := {st.rf with
    wiring := claims.wiring, floors := RfClaims.strongest st.rf.floors claims.floors
    uses := st.rf.uses.union claims.uses}}
  return prepared.2

def Internal.requiredFloor (ch : RfChan rig) : CompileM rig Nat := do
  protectRf (.carrier ch)
  return ((← get).rf.floors.lookup (.generator ch.board ch.sbg)).getD 0

def stageTone (ch : RfChan rig) (spec : ToneSpec) (mode : OutputMode) (parked := false) : CompileM rig Unit := do
  let floor ← requiredFloor ch
  liftM (ch.checkControls spec.fte spec.ape)
  let prior := (← wire (.generator ch.board ch.sbg)).sbg
  require (prior.agrees ch.passFactor spec mode) "RWG mode lacks matching loaded bases"
  let bound := RfUses.level mode.amp.start mode.amp.endpoint (!mode.phaseReset)
  require (floor ≤ bound) "protected tone amplitude or phase reset"
  modify fun s => {s with rf.uses := s.rf.uses.observe (.generator ch.board ch.sbg) (some bound)}
  require (spec.fitsCaps ch.caps) "tone exceeds RWG ramp capability"
  require (mode.phaseReset == spec.fte.getLsbD 4 &&
    mode.freq.steady == (spec.fte.extractLsb' 25 3 == 0) &&
    mode.amp.steady == (spec.ape.extractLsb' 25 3 == 0))
      "RWG mode disagrees with tone control words"
  let spec := prior.stageSpec ch.caps spec mode
  Core.withLead ch.sbgDelay <|
    site ch.board ch.port.val (.peripheral (ch.kindEq.symm ▸ RwgOp.rwgStage ch.sbg spec)) mode
      (parked := if parked then 1 <<< ch.port.val else 0)
  update (.generator ch.board ch.sbg) fun w => {w with sbg := prior.stage ch spec mode}

def tuning (ch : RfChan rig) (f : Freq) : CompileM rig Word := do
  let some ftw := f.toFtw? ch.passFactor | throw "RF frequency outside the tuning range"
  return ftw

def active (ch : RfChan rig) : CompileM rig OutputMode := do
  protectRf (.carrier ch)
  let some m := (← wire (.generator ch.board ch.sbg)).sbg.read ch | throw "RF tone shadow is unknown"
  return m

def endpointTone (ch : RfChan rig) (target : Option StaticTone := none) : CompileM rig StaticTone := do
  let m ← active ch
  if let some t := target then return t
  let some f := m.freq.endpoint | throw "explicit frequency endpoint required"
  let some a := m.amp.endpoint | throw "explicit amplitude endpoint required"
  return ⟨f, a, m.phase, m.phaseReset⟩

def known (ch : RfChan rig) : CompileM rig StaticTone := do
  let some t := (← active ch).held? | throw "expected steady tone"
  return t

def rebindParked (ch : RfChan rig) : CompileM rig Bool := do
  let s ← get
  let key := WireEndpoint.generator ch.board ch.sbg
  let gate := WireEndpoint.rwgPdm ch.board ch.port
  let w := (s.islandEntryShadow.lookup key).getD {}
  let first := !s.latest.contains key && !s.latest.contains gate && !s.rf.resident.contains gate
  let closed := (s.islandEntryShadow.lookup gate).any (·.pdmOpen == some false)
  let zero := (w.sbg.active.tone.bind (·.2.held?)).any fun t => (Source.Tone.literal t).parkable
  let (wiring,rebound) := s.rf.wiring.establish ch ⟨first,closed,zero⟩
  if rebound then set {s with rf.wiring := wiring, shadow := s.shadow.insert key {}}
  return rebound

def stageDiff (ch : RfChan rig) (spec : ToneSpec) (m : OutputMode) (parked := false) : CompileM rig Unit := do
  protectRf (.carrier ch)
  let sbg := (← wire (.generator ch.board ch.sbg)).sbg
  let axes := sbg.active.axes
  let fte := axes.1.resolve ch.caps (spec.ft0,spec.pof) spec.fte m.phaseReset
  let ape := axes.2.resolve ch.caps (0,spec.ap0) spec.ape false
  stageTone ch {spec with fte, ape} m parked

def stageStatic (ch : RfChan rig) (t : StaticTone) (parked := false) : CompileM rig Unit := do
  stageDiff ch (constTone (← tuning ch t.freq) t.amp.toAp0 t.phase.toPof) t.mode parked

def writeTone (ch : RfChan rig) (t : StaticTone) (mark : Option Bool := none)
    (phaseReset := t.phaseReset) : CompileM rig Unit := do
  let mut updates := [RwgCommit.strobe ch]
  if let some b := mark then
    let some pin := ch.markPin | throw "RF channel has no paired mark"
    updates := .mark pin b :: updates
  let parked ← rebindParked ch
  stageStatic ch {t with phaseReset} parked
  commitRf ch updates

def setTone (ch : RfChan rig) (frequency : Freq) (amp : Amp) (phase : Phase)
    (mark : Option Bool := none)
    (phaseReset := false) : CompileM rig Unit :=
  writeTone ch ⟨frequency, amp, phase, phaseReset⟩ mark

abbrev setStaticTone {rig} (ch : RfChan rig) (t : StaticTone) := writeTone ch t

def changed (ch : RfChan rig) (t : StaticTone) : CompileM rig Bool := do
  let floor ← requiredFloor ch
  let sbg := (← wire (.generator ch.board ch.sbg)).sbg
  let uses ← liftM (admitStatic (← get).rf.uses ch sbg floor t)
  modify fun s => {s with rf.uses := uses}
  return sbg.needsCapture ch t

/-- A source omission may still owe a physical stop. In particular a
forwarded input has its new logical tone and its old committed axes. -/
def patched (ch : RfChan rig) (p : TonePatch) : CompileM rig (Option StaticTone) := do
  let floor ← requiredFloor ch
  let sbg := (← wire (.generator ch.board ch.sbg)).sbg
  let (target,keep) ← liftM (sbg.edit ch p)
  let uses ← liftM (admitStatic (← get).rf.uses ch sbg floor target)
  modify fun s => {s with rf.uses := uses}
  if keep then return some target
  update (.generator ch.board ch.sbg) id
  return none

def updateTone (ch : RfChan rig) (p : TonePatch) : CompileM rig Unit := do
  if let some t ← patched ch p then writeTone ch t

def assertTone (ch : RfChan rig) (t : StaticTone) : CompileM rig Unit :=
  do require ((← known ch) == t) "unexpected tone"

def assertTtl (ch : TtlOut rig) (b : Bool) : CompileM rig Unit := do
  require ((← wire ch.endpoint).ttlState == some b) "unexpected TTL state"

def gate (ch : RfChan rig) (b : Bool) : CompileM rig Unit := do
  let some p := ch.markPin | throw "RF channel has no paired mark"
  commitRf ch [.mark p b]

private def writePdm (i : BoardId rig) (h : rig.boards[i].kind = .rwg caps) (p : Fin 4)
    (delay : Duration)
    (on_ : Bool) (flexible := false) : CompileM rig Unit := do
  let op : BoardOp rig.boards[i].kind := h.symm ▸ RwgOp.pdmWrite (pdmValue p on_)
  if flexible then
    let s ← get
    let gap ← liftM (Pending.follow i (s.sites i) s.cursor.b delay p.val op)
    if gap != 0 then Core.wait ⟨gap⟩
  let s ← get
  let wiring ← liftM (s.rf.wiring.port i p delay)
  set {s with rf := {s.rf with wiring, uses := s.rf.uses.gate i p on_}}
  update (.rwgPdm i p) fun w => {w with pdmSource := some (if on_ then 0 else 1)}
  Core.withLead delay <| emit i p.val op

def setPdm (i : BoardId rig) (h : rig.boards[i].kind = .rwg caps) (p : Fin 4) (delay : Duration)
    (on_ : Bool) (flexible := false) : CompileM rig Unit := do
  require (on_ || !(← get).rf.resident.contains (.rwgPdm i p))
    "protected RF port cannot be muted"
  writePdm i h p delay on_ flexible

def forceOff (ch : RfChan rig) : CompileM rig Unit :=
  writePdm ch.board ch.kindEq ch.port ch.pdmDelay false

def hotPort (i : BoardId rig) (p : Fin 4) : CompileM rig Unit := do
  let e := WireEndpoint.rwgPdm i p
  let w ← wire e
  let implicitGate := !(← get).shadow.contains e
  require (implicitGate || w.pdmOpen == some true)
    "open the RWG port with rfOn first"
  modify fun s => {s with
    pdmReads := s.pdmReads.insert e ()
    rf.uses := if implicitGate then s.rf.uses.depend i {hot := Source.portMask p} else s.rf.uses}

theorem setPdm_issued {r : Rig} {i : BoardId r} {caps} {h : r.boards[i].kind = .rwg caps}
    {p : Fin 4} {s u : SeqState r} {v : Bool}
    (ok : setPdm i h p 0 v false s = .ok ((),u)) :
    ∃ x, x.due.b = s.cursor.b ∧ x.channel = p.val ∧
      x.op = .peripheral (h.symm ▸ RwgOp.pdmWrite (pdmValue p v)) ∧
      u.sites i = x :: s.sites i ∧ (∀ j, i ≠ j → u.sites j = s.sites j) ∧
      u.grids = s.grids ∧ u.nodes = s.nodes ∧ u.islandEntryShadow = s.islandEntryShadow ∧
      u.newPorts = s.newPorts := by
  unfold setPdm writePdm at ok
  simp only [Bool.false_eq_true,ite_false,bind,StateT.bind,Except.bind,liftM,monadLift,MonadLift.monadLift,StateT.lift,
    get,getThe,MonadStateOf.get,StateT.get,pure,Except.pure,set,MonadStateOf.set,
    StateT.set,update,wire] at ok
  split at ok <;> try contradiction
  rename_i _ hf
  unfold require at hf
  split at hf <;> try contradiction
  cases hf
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i _ hw _ _ hu
  split at hw <;> try contradiction
  cases hw
  split at hu <;> try contradiction
  rename_i _ he
  generalize ha : checkAccess _ _ _ _ = result at he
  cases result <;> try contradiction
  cases he
  cases hu
  cases ok
  let x : Pending r.boards[i].kind :=
    ⟨⟨s.cursor.b + 0⟩,p.val,.peripheral (h.symm ▸ RwgOp.pdmWrite (pdmValue p v)),
      s.label,none,fun _ => false,{},1,(0,0),0⟩
  refine ⟨x,by simp [x],rfl,rfl,?_,?_,rfl,rfl,rfl,rfl⟩
  · change (if h : i = i then (h ▸ x) :: s.sites i else s.sites i) = _
    simp
  intro j ne
  change (if h : i = j then (h ▸ x) :: s.sites j else s.sites j) = _
  rw [dite_eq_right ne]

end CatSeq.CompileM
