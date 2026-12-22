import RTMQ.Dialect.Schedule.RigidIsland
import RTMQ.Conversion.ScheduleToMachine.Wait

namespace RTMQ.Lowering
open RTMQ.Spec RTMQ.IR

/-- Offsets include entry transfer and window prologue. Literal propagation
    recovers the mask and value of a split strobe from the leased registers, including dynamic scratch 18 and 19. -/
private structure SummaryState where
  clock : Nat := 0
  boundary : CallBoundary := {}
  bank : Option (Fin 128) := none
  consumed : List (Fin 128) := []
  scratch : Vector (Option Word × Option Bool) CallABI.leafBase :=
    .replicate CallABI.leafBase (none,none)
  pdmWrites : List PdmWrite := []

private def SummaryState.literal (s : SummaryState) (r : Reg) : Option Word :=
  if r == 0 then some 0 else if r == 1 then some (-1)
  else (s.scratch.getD r.toNat (none,none)).1

private def SummaryState.phase (s : SummaryState) (r : Reg) : Option Bool :=
  (s.literal r).map (·.getLsbD 4) <|> (s.scratch.getD r.toNat (none,none)).2

private def SummaryState.bitArg (s : SummaryState) : RegOrImm8 → Option Bool
  | .reg r => s.phase r
  | .imm i => some (i.getLsbD 4)

/-- Scaled FTE uses SHL then OR. Neither operation produces a
literal certificate for a strobe mask. -/
private def SummaryState.aluPhase (s : SummaryState) (op : AluOp) (a b : RegOrImm8) :=
  match op,b with
  | .shl,.imm n => if n.toNat % 32 > 4 then some false else none
  | .bor,_ => (· || ·) <$> s.bitArg a <*> s.bitArg b
  | _,_ => none

theorem phase_shift (x : Word) (n : BitVec 8) (h : n.toNat % 32 > 4) :
    (aluValue .shl x (n.signExtend 32)).getLsbD 4 = false := by
  have e : (n.signExtend 32).toNat % 32 = n.toNat % 32 := by
    rw [BitVec.toNat_signExtend,BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32)]
    split <;> omega
  simp [aluValue,e,Nat.not_le.mpr h]

theorem phase_or (x y : Word) :
    (aluValue .bor x y).getLsbD 4 = (x.getLsbD 4 || y.getLsbD 4) := by simp [aluValue]

private def SummaryState.assign (s : SummaryState) (r : Reg) (w : Option Word)
    (bit : Option Bool := none) :=
  if h : r.toNat < CallABI.leafBase then {s with scratch := s.scratch.set r.toNat (w,bit) h} else s

private def demand (w : Scheduling.ResourceWindow) (t : Nat) : Option Scheduling.ResourceWindow := do
  guard (w.fits {firstNeed := some t} 0)
  return {w with firstNeed := w.firstNeed.orElse fun _ => some t}

/-- Between writes to a lane's reset bit, a strobe may consume that
request once. The same audit spans consecutive periodic traversals. -/
def consumePhase (consumed armed : List (Fin 128)) (bits : Word) : Option (List (Fin 128)) := do
  let hits := armed.filter fun j => bits.getLsbD (4 * (j.val / 32))
  guard (hits.all fun j => !consumed.contains j)
  return hits ++ consumed

theorem consumePhase_once {used armed next : List (Fin 128)} {bits : Word}
    (ok : consumePhase used armed bits = some next) (lane : Fin 128)
    (reset : lane ∈ armed) (strobe : bits.getLsbD (4 * (lane.val / 32))) :
    lane ∉ used ∧ lane ∈ next := by
  unfold consumePhase at ok
  simp [guard,Option.bind_eq_some_iff] at ok
  obtain ⟨fresh,rfl⟩ := ok
  exact ⟨fresh lane reset strobe, List.mem_append_left _ (List.mem_filter.mpr ⟨reset,strobe⟩)⟩

private def SummaryState.commit (s : SummaryState) (bits : Word) : Option SummaryState := do
  let mut c := s.boundary
  for p in List.finRange 4 do
    let update := bits.getLsbD (4*p.val)
    if update || bits.getLsbD (4*p.val+1) then
      let w ← demand c.strobe[p] s.clock
      let release := some (s.clock+parUpdCycles)
      c := {c with strobe := c.strobe.set p {w with lastRelease := release}}
      if update then c := {c with tone := c.tone.set p {c.tone[p] with lastRelease := release}}
  return {s with boundary := c, consumed := ← consumePhase s.consumed c.phaseArmed bits}

/-- Only an overwrite of FTE bit 4 can discharge a prior reset.
An unknown source can set the bit. CHI cannot touch it. -/
def phaseAfter (before : List (Fin 128)) (lane : Fin 128)
    (reset : Option Bool) : List (Fin 128) :=
  match reset with
  | none => before
  | some set =>
    let rest := before.filter (· != lane)
    if set then lane :: rest else rest

theorem phaseAfter_mem (before : List (Fin 128)) (lane j : Fin 128) (reset : Option Bool) :
    j ∈ phaseAfter before lane reset ↔
      if j = lane then reset.getD (decide (j ∈ before)) else j ∈ before := by
  cases reset with
  | none => simp [phaseAfter]
  | some b => cases b <;> by_cases h : j = lane <;> simp [phaseAfter,h]

def phaseEdit (mask : Word) (value : Option Bool) : Option Bool :=
  if mask.getLsbD 4 then some (value.getD true) else none

theorem phaseAfter_masked (before : List (Fin 128)) (lane : Fin 128)
    (old mask actual : Word) (known : Option Bool)
    (prior : old.getLsbD 4 → lane ∈ before) (agrees : ∀ w ∈ known, w = actual.getLsbD 4)
    (armed : (masked old mask actual).getLsbD 4) :
    lane ∈ phaseAfter before lane (phaseEdit mask known) := by
  rw [phaseAfter_mem]
  cases m : mask.getLsbD 4
  · simp at m prior
    simp [masked,m] at armed
    simpa [phaseEdit,m] using prior armed
  · simp at m prior
    simp [masked,m] at armed
    cases known with
    | none => simp [phaseEdit,m]
    | some w => simp [phaseEdit,m,agrees w (by simp),armed]

theorem phaseAfter_cleared (before : List (Fin 128)) (lane : Fin 128)
    (old mask actual : Word) (known : Option Bool)
    (prior : lane ∈ before → old.getLsbD 4 = false)
    (agrees : ∀ w ∈ known, w = actual.getLsbD 4)
    (cleared : lane ∈ phaseAfter before lane ((phaseEdit mask known).map (!·))) :
    (masked old mask actual).getLsbD 4 = false := by
  rw [phaseAfter_mem] at cleared
  cases m : mask.getLsbD 4
  · simp at m prior
    simp [phaseEdit,m] at cleared
    simp [masked,m,prior cleared]
  · simp at m
    cases known with
    | none => simp [phaseEdit,m] at cleared
    | some w =>
      simp [phaseEdit,m,agrees w (by simp)] at cleared
      simp [masked,m,cleared]

theorem phaseAfter_low (before : List (Fin 128)) (lane : Fin 128)
    (hi : BitVec 12) (lo : BitVec 20) :
    lane ∈ phaseAfter before lane (some (lo.getLsbD 4)) ↔ (hi ++ lo).getLsbD 4 := by
  rw [BitVec.getLsbD_append]
  simp [phaseAfter_mem]

private def SummaryState.writeTone (s : SummaryState) (reset : Option Bool := none) : Option SummaryState := do
  let lane ← s.bank
  let p : Fin 4 := ⟨lane.val/32,by omega⟩
  let w ← demand s.boundary.tone[p] s.clock
  return {s with consumed := phaseAfter s.consumed lane (reset.map fun _ => false)
                 boundary.tone := s.boundary.tone.set p w
                 boundary.phaseArmed := phaseAfter s.boundary.phaseArmed lane reset
                 boundary.phaseCleared := phaseAfter s.boundary.phaseCleared lane (reset.map (!·))}

private def toneAddress (a : CsrAddr) := pofAddr ≤ a && a ≤ ap3Addr

private def auditIssue (s : SummaryState) : Instr → Option SummaryState
  | .glo r lo => some (s.assign r (some (lo.signExtend 32)))
  | .ghi r hi => some (s.assign r ((s.literal r).map fun w => hi ++ w.extractLsb' 0 20))
  | .alu op r a b => some (s.assign r none (s.aluPhase op a b))
  | .csr r _ | .mulDiv _ r => some (s.assign r none)
  | .sfs a selector => do
    if a != fteAddr then return s
    let .direct bank := selector | none
    if h : bank.toNat < 128 then return {s with bank := some ⟨bank.toNat,h⟩}
    else none
  | .chi a _ => if stagesToneHigh a then s.writeTone else some s
  | .clo a lo _ => do
    if a == pdmAddr then
      let value := lo.zeroExtend 32 &&& 0x7777
      return {s with pdmWrites := ⟨s.clock,value⟩ :: s.pdmWrites}
    if a == sbgAddr then return ← s.commit (lo.zeroExtend 32)
    if a == fteAddr then return ← s.writeTone (some (lo.getLsbD 4))
    if toneAddress a then return ← s.writeTone
    return s
  | .amk a mask src _ => do
    if a != sbgAddr && a != pdmAddr && !toneAddress a then return s
    let m ← match mask with
      | .xp x p => some (CoreDefs.xpVal x p)
      | .reg r => s.literal r
    if m == 0 then return s
    let value := match src with
      | .xp x p => some (CoreDefs.xpVal x p)
      | .reg r => s.literal r
      | .imm x => some (x.signExtend 32)
      | .csr _ => none
    if a == sbgAddr then return ← s.commit (m &&& (← value))
    guard (a != pdmAddr)
    if a == fteAddr then
      let bit := match src with
        | .reg r => s.phase r
        | _ => value.map (·.getLsbD 4)
      return ← s.writeTone (phaseEdit m bit)
    s.writeTone
  | _ => some s

/-- PDM does not append an L0 trace event. Keep its write offsets beside the
    fixed-size port summary for the separate cross-board edge comparison. -/
structure BodySummary extends CallBoundary where
  pdmWrites : List PdmWrite := []
  finalWrite : finalPdm = pdmWrites.head?.map PdmWrite.value
  preserves : ∀ p : Fin 4, preservesOpen[p] = (pdmWrites.all fun w => w.value.extractLsb' (4*p.val) 3 == 0)

theorem BodySummary.protected_sound (s : BodySummary) {w : PdmWrite} (p : Fin 4) (ok : s.preservesOpen[p])
    (write : w ∈ s.pdmWrites) : w.value.extractLsb' (4*p.val) 3 = 0 := by
  rw [s.preserves] at ok
  exact eq_of_beq (List.all_eq_true.mp ok _ write)

private def SummaryState.finish (s : SummaryState) : BodySummary :=
  let c := {s.boundary with finalPdm := s.pdmWrites.head?.map PdmWrite.value
                            preservesOpen := Vector.ofFn fun p : Fin 4 =>
                              s.pdmWrites.all fun w => w.value.extractLsb' (4*p.val) 3 == 0}
  ⟨c,s.pdmWrites,rfl,fun p => by simp [c]⟩

/-- Audit the encoded bank and CHI prefix, including repeated writes. Function
    arguments cannot select servo banks or change routing behind the caller. -/
private def rspWrites (words : List Instr) : Option (List ServoWrite) := do
  let mut owners : Vector (Option (Fin 2)) 256 := .replicate 256 none
  let mut high : Option (CsrAddr × BitVec 12) := none
  let mut writes := []
  for word in words do
    let prior := high
    high := none
    match word with
    | .chi a h => high := some (a,h)
    | .sfs a sel =>
      if [rfgInpAddr,muaAddr,mixAddr,cnvAddr,acuAddr,dgtCfgAddr].contains a then
        let .direct n := sel | none
        guard (n.toNat < 2)
        owners := owners.set a.toFin (some ⟨n.toNat%2,by omega⟩)
      else guard (rspSelector a == a)
    | .clo a lo _ =>
      if rspSubfile a && a != dacInpAddr then
        let bank ← owners[(rspSelector a).toFin]
        let hi := prior.filter (·.1 == a) |>.map Prod.snd
        guard (hi.isSome || rspFieldMask a >>> 20 == 0)
        writes := ⟨bank,a,(hi.getD 0 ++ lo) &&& rspFieldMask a⟩ :: writes
    | .amk a _ _ _ => guard (!rspSubfile a || a == dacInpAddr)
    | _ => pure ()
  let ordered := writes.reverse
  guard ((checkServoOrder ordered).isOk)
  return ordered

-- Register-level diagnostics may deliberately interrupt a pair. A CALL
-- cannot use such a prefix to bypass the committing tone's board guards.
private def pairedTones : List Instr → Bool
  | [] => true
  | .chi a _ :: rest =>
    (!toneAddress a || (rest.head?.any fun i => match i with
      | .clo b .. => a == b
      | _ => false)) && pairedTones rest
  | _ :: rest => pairedTones rest

private def auditGroups (k : BoardKind) (window : Bool) (words : List Instr) (groups : List TimedWord) : Option BodySummary := do
  if k matches .rsp then
    return ({boundary.servoWrites := ← rspWrites words} : SummaryState).finish
  let .rwg _ := k | return ({} : SummaryState).finish
  guard (pairedTones words)
  let start : SummaryState := {clock := CallABI.entry (!window)}
  let s ← groups.foldlM (init := start) fun s atom => do
    let out ← match atom with
      | .timer .. => some s
      | .issue i => auditIssue s i
    return {out with clock := s.clock+atom.cycles}
  return s.finish

def auditCallWords (k : BoardKind) (window : Bool) (words : List Instr) :=
  auditGroups k window words (parseTimedWords words)

/-- Share the parse between the raw cost check and the device audit.
Neither half may supply an unrelated grouping. -/
def auditCallCost (k : BoardKind) (window : Bool) (words : List Instr) (cost : Nat) :
    Option {s // auditCallWords k window words = some s ∧ codeCycles words = cost} := do
  let groups := parseTimedWords words
  if h : (groups.map TimedWord.cycles).sum = cost then
    let some s := (auditGroups k window words groups).attach | none
    return ⟨s.val,s.property,h⟩
  else none

end RTMQ.Lowering
