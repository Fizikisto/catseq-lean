import Conversion.CatSeqToRTMQ.Device.Shadow
import Conversion.CatSeqToRTMQ.Device.Timed
import RTMQ.Dialect.Schedule.RigidIsland
import Scheduling.Timeline

namespace CatSeq.Device
open RTMQ.IR RTMQ.Spec

/-- The adapters supply a comparison over *all* bindings and a key for
sorting. A key alone never proves equality or order. -/
structure Clock (τ : Type) where
  shift : τ → Nat → τ
  key : τ → Int
  before : τ → τ → Bool

/-- RTFunc and indexed point issues both have one concrete coordinate. -/
def Clock.concrete (shift : τ → Nat → τ) (read : τ → Int) : Clock τ :=
  ⟨shift, read, fun a b => decide (read a ≤ read b)⟩

structure State where
  pdm : Word := 0x1111
  unknown : Word := 0
  /-- Selectors constrained by entry or a physical write. Untouched ports may be caller-owned. -/
  written : Word := 0
  needs : PdmNeeds := {}
  buffers : Std.TreeMap (Fin 128) SbgBuffer := {}
  servo : Servo.Inputs := some (.replicate 2 {})

/-- Prepared and committed lanes may be represented by different rows.
The attachment keeps symbolic operands or a source call edge for delivery. -/
structure Row (τ α : Type) (k : BoardKind) where
  timed : TimedOp τ (IslandOp k)
  attachments : List α
  present : attachments ≠ []
  pdmMask : Word := 0
  stages : List (Fin 128 × SbgLatch) := []
  authorized : Fin 128 → Bool := fun _ => false
  parked : BitVec 4 := 0
  boundary : CallBoundary := {}
  pdmInput : Word × Word := (0,0)
  invalidates : List (Fin 128) := []
  label : String := ""

variable {τ α : Type} {k : BoardKind} {r : Rig}

def Row.tick (c : Clock τ) (x : Row τ α k) := c.shift x.timed.desired x.timed.delay

/-- An attachment is one source contribution, including its calibrated
issue tick. Equal physical issues can share one machine operation. -/
def Row.effects (c : Clock τ) (read : τ → Int) (x : Row τ α k) :=
  x.attachments.map fun a => (read (x.tick c),a)

def Faithful (c : Clock τ) (read : τ → Int) : Prop :=
  ∀ a b, c.before a b → c.before b a → read a = read b

/-- Exact data delivered by a same-issue combination, including the
payload and staging records. This definition is also used by the producer. -/
def combine (a b : Row τ α k) (op : BoardOp k) : Row τ α k :=
  { timed := (a.timed.releaseOwner b.timed).withPayload (.peripheral op)
    attachments := a.attachments ++ b.attachments
    present := by simp [a.present]
    pdmMask := a.pdmMask ||| b.pdmMask, parked := a.parked ||| b.parked
    stages := a.stages ++ b.stages, authorized := fun j => a.authorized j || b.authorized j
    label := a.label ++ b.label}

inductive Joined (i : BoardId r) (c : Clock τ) (a b : Row τ α k) : Row τ α k → Prop where
  | commit (ab : c.before (a.tick c) (b.tick c)) (ba : c.before (b.tick c) (a.tick c))
      (ka : a.timed.kind = .commit) (kb : b.timed.kind = .commit)
      (ha : a.timed.payload = .peripheral x) (hb : b.timed.payload = .peripheral y)
      (distinct : a.stages.any (fun x => b.stages.any (·.1 == x.1)) = false)
      (merged : TimedOp.merge i .commit (some (a.pdmMask,b.pdmMask)) k x y = .ok op) :
      Joined i c a b (combine a b op)

theorem Joined.effects {a b z : Row τ α k} (h : Joined i c a b z)
    (read : τ → Int) (faithful : Faithful c read) :
    z.effects c read = a.effects c read ++ b.effects c read := by
  cases h with
  | @commit _ _ op ab ba =>
    have same := faithful _ _ ab ba
    have tick : read ((combine a b op).tick c) = read (a.tick c) := by
      simp only [combine,Row.tick,TimedOp.withPayload,TimedOp.releaseOwner]
      split
      · exact same.symm
      · rfl
    unfold Row.effects
    rw [tick,← same]
    exact List.map_append

/-- One pin observes at most one value from a masked instruction.
A write of the previous value is still a write. -/
def pinEdits (c : Clock τ) (read : τ → Int) (bit : Fin 32) (x : Row τ α .master) :
    List (Int × Bool) :=
  match x.timed.payload with
  | .peripheral (.ttlWrite m v) =>
    if m[bit] then [(read (x.tick c),v[bit])] else []
  | _ => []

theorem latch_bit (old m v : Word) (bit : Fin 32) :
    (masked old m v)[bit] = if m[bit] then v[bit] else old[bit] := by
  cases h : m[bit.val] <;> simp [masked,h]

theorem conflict (i : BoardId r) (masks : Option (Word × Word)) (m v p w : Word) (overlap : m &&& p ≠ 0) :
    TimedOp.merge i .commit masks .master (.ttlWrite m v) (.ttlWrite p w) =
      .error "same-cycle pin collision" := by
  change (if m &&& p == 0 then _ else _) = _
  exact ite_eq_right (fun h => overlap (beq_iff_eq.mp h))

private theorem masterMerge {i : BoardId r} {a b op : MasterOp}
    (ok : mergeOps i .master a b = .ok op) :
    ∃ m v p w : Word, a = .ttlWrite m v ∧ b = .ttlWrite p w ∧ m &&& p = 0 ∧
      op = .ttlWrite (m ||| p) ((v &&& m) ||| (w &&& p)) := by
  cases a <;> try contradiction
  cases b <;> try contradiction
  rename_i m v p w
  change (if m &&& p == 0 then Except.ok (ε := String)
    (MasterOp.ttlWrite (m ||| p) ((v &&& m) ||| (w &&& p))) else .error "same-cycle pin collision") = _ at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨m,v,p,w,rfl,rfl,by simpa using ‹(m &&& p == 0) = true›,rfl⟩

theorem Joined.pinEdits {a b z : Row τ α .master} (h : Joined i c a b z)
    (read : τ → Int) (faithful : Faithful c read) (bit : Fin 32) :
    Device.pinEdits c read bit z =
      Device.pinEdits c read bit a ++ Device.pinEdits c read bit b := by
  cases h with
  | @commit x y op ab ba _ _ ha hb _ merged =>
    obtain ⟨m,v,p,w,rfl,rfl,apart,rfl⟩ := masterMerge (i := i) (a := x) (b := y) (op := op) merged
    have same := faithful _ _ ab ba
    have disjoint := congrArg (fun z : Word => z[bit]) apart
    simp at disjoint
    simp only [Device.pinEdits,ha,hb,combine,Row.tick,TimedOp.withPayload,TimedOp.releaseOwner]
    by_cases late : a.timed.delay < b.timed.delay <;> simp only [late,↓reduceIte] <;>
      cases hm : m[bit] <;> cases hp : p[bit] <;> simp_all [Row.tick]

private def merge (i : BoardId r) (c : Clock τ) (a b : Row τ α k)
    (ab : c.before (a.tick c) (b.tick c)) (ba : c.before (b.tick c) (a.tick c)) :
    Except String {z : Row τ α k // Joined i c a b z} := do
  match ka : a.timed.kind, kb : b.timed.kind with
  | .commit,.commit =>
    match ha : a.timed.payload, hb : b.timed.payload with
    | .peripheral x,.peripheral y =>
      if clash : a.stages.any (fun x => b.stages.any (·.1 == x.1)) then
        throw "same-cycle generator collision"
      else
        match merged : TimedOp.merge i .commit (some (a.pdmMask,b.pdmMask)) k x y with
        | .error e => throw e
        | .ok op => return ⟨combine a b op,.commit ab ba ka kb ha hb (by simpa using clash) merged⟩
    | _,_ => throw "incompatible simultaneous sites"
  | _,_ => throw "CALL edge shares an issue slot"

/-- A permutation of the original rows followed exclusively by adjacent
payload-preserving merges. No deletion or fresh row is possible. -/
inductive Grouping (i : BoardId r) (c : Clock τ) (xs : List (Row τ α k)) :
    List (Row τ α k) → Prop where
  | start (p : ys.Perm xs) : Grouping i c xs ys
  | join (left right : List (Row τ α k)) (earlier : Grouping i c xs (left ++ a :: b :: right))
      (h : Joined i c a b z) : Grouping i c xs (left ++ z :: right)

theorem Grouping.effects {xs ys : List (Row τ α k)} (g : Grouping i c xs ys)
    (read : τ → Int) (h : Faithful c read) :
    (ys.flatMap (Row.effects c read)).Perm (xs.flatMap (Row.effects c read)) := by
  induction g with
  | start p => exact p.flatMap_right _
  | join _ _ _ merged ih =>
    simpa only [List.flatMap_append,List.flatMap_cons,merged.effects read h,List.append_assoc] using ih

private def prep (x : Row τ α k) := x.timed.kind matches .prepare _

/-- Physical contribution order before adjacent merges. -/
def inputOrder (c : Clock τ) (xs : List (Row τ α k)) :=
  Scheduling.Placement.byDeadline (fun x => c.key (x.tick c)) (xs.filter prep ++ xs.filter (!prep ·))

/-- The accumulator holds the reversed prefix. The proof of multiplicity
and tick preservation erases, including for joins of three or more rows. -/
private def arrange (i : BoardId r) (c : Clock τ) (xs : List (Row τ α k)) :
    Except String {rows : List (Row τ α k) // Grouping i c xs rows} := do
  let time := fun x : Row τ α k => c.key (x.tick c)
  let initial := xs.filter prep ++ xs.filter (!prep ·)
  let sorted := inputOrder c xs
  have perm : sorted.Perm xs :=
    (Scheduling.Placement.byDeadline_order time initial).1.trans (List.filter_append_perm prep xs)
  go sorted [] (.start perm)
where
  go (todo out : List (Row τ α k))
      (ok : Grouping i c xs (out.reverse ++ todo)) :
      Except String {rows : List (Row τ α k) // Grouping i c xs rows} := do
    match ht : todo with
    | [] => return ⟨out.reverse,by simpa [ht] using ok⟩
    | x :: tail =>
      match hy : out with
      | [] => pure ()
      | y :: rest =>
        if ab : c.before (y.tick c) (x.tick c) then
          if ba : c.before (x.tick c) (y.tick c) then
            if !prep x && !prep y then
              let z ← (merge i c y x ab ba).mapError (x.label ++ ·)
              return ← go tail (z.val :: rest) (by
                simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
                exact .join rest.reverse tail (by simpa [ht,hy,List.reverse_cons] using ok) z.property)
      go tail (x :: out) (by simpa [ht,List.reverse_cons] using ok)

/-- At a control join retain only common gate and route facts. A
volatile buffer on either arm still constrains later sibling strobes. -/
private def joinBuffers (a b : State) : Std.TreeMap (Fin 128) SbgBuffer := Id.run do
  let mut buffers := a.buffers
  for (idx,w) in b.buffers do
    let prior := buffers[idx]?.getD {}
    buffers := buffers.insert idx ⟨SbgLatch.merge prior.active w.active,
      SbgLatch.merge prior.staged w.staged⟩
  return buffers

def State.join (a b : State) : State :=
  {buffers := joinBuffers a b,pdm := a.pdm,written := a.written ||| b.written
   unknown := a.unknown ||| b.unknown ||| (a.pdm ^^^ b.pdm)
   needs := a.needs.union b.needs, servo := Servo.common a.servo b.servo}

/-- A raw counted block reuses the same instructions. Preserve all
selector and route inputs and exclude new live siblings, including
lanes first seen in the loop. The block may change steady tones. -/
def State.reusable (entry finish : State) : Bool :=
  entry.pdm == finish.pdm && entry.unknown == finish.unknown &&
  entry.written == finish.written && entry.servo == finish.servo &&
  finish.buffers.toList.all fun (i,w) =>
    SbgLatch.covers (entry.buffers[i]?.getD {}).active w.active

theorem State.reuse_sibling {entry finish : State} (ok : entry.reusable finish)
    (mem : (i,w) ∈ finish.buffers.toList) (armed : SbgLatch.blocks w.active) :
    SbgLatch.blocks (entry.buffers[i]?.getD {}).active := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (i,w) mem
  exact SbgLatch.covers_blocks h armed

/-- Source order and calibrated issue order can differ. The published
carry must cover the actual hazards at the end of the physical span. -/
def State.latchesCovered (out : State) (shadow : RigShadow r) (i : BoardId r) :=
  out.buffers.toList.all fun (lane,w) =>
    w.staged.isNone && SbgLatch.covers ((shadow.lookup (.generator i lane)).getD {}).sbg.latch w.active

theorem State.covered_exit {out : State} {shadow : RigShadow r} {i : BoardId r}
    (h : out.latchesCovered shadow i) (mem : (lane,w) ∈ out.buffers.toList)
    (armed : SbgLatch.blocks w.active) :
    SbgLatch.blocks ((shadow.lookup (.generator i lane)).getD {}).sbg.latch := by
  have ok := List.all_eq_true.mp h (lane,w) mem
  exact SbgLatch.covers_blocks (Bool.and_eq_true_iff.mp ok).2 armed

theorem State.covered_ramp {out : State} {shadow : RigShadow r} {i : BoardId r}
    (h : out.latchesCovered shadow i) (mem : (lane,w) ∈ out.buffers.toList)
    (moving : w.active.any (·.evolving)) :
    ((shadow.lookup (.generator i lane)).getD {}).sbg.latch.any (·.evolving) := by
  have ok := List.all_eq_true.mp h (lane,w) mem
  simpa [moving] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2

/-- Read only the port bits named in the service entry contract. -/
def State.pdmAt (s : State) (mask : Word) : Option Word :=
  if s.unknown &&& mask == 0 then some (s.pdm &&& mask) else none

def State.stage (s : State) (idx : Fin 128) (mode : SbgLatch) : Except String State := do
  let next ← (s.buffers[idx]?.getD {}).stage mode
  return {s with buffers := s.buffers.insert idx next}

def State.writePdm (s : State) (mask value : Word) : Except String State := do
  let pdm ← mergePdm s.pdm 0 mask value
  let unknown := s.unknown &&& ~~~mask
  -- The mask selects an edit, but the emitted PDM write replaces all four selectors.
  if unknown != 0 then .error "unknown sibling PDM nibble"
  else .ok {s with pdm,unknown := 0,written := 0x7777
                   needs := s.needs.inheritCold s.written (0x7777 &&& ~~~mask)}

theorem State.inherits_sibling {s t : State} {mask value : Word}
    (ok : s.writePdm mask value = .ok t) {b : Nat}
    (sel : (0x7777 : Word).getLsbD b) (absent : s.written.getLsbD b = false)
    (other : mask.getLsbD b = false) : t.needs.cold.getLsbD b = true := by
  simp only [writePdm,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  have inRange : b < 32 := by
    by_cases h : b < 32
    · exact h
    rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)] at sel
    contradiction
  simp [PdmNeeds.inheritCold,inRange] at other absent sel ⊢
  simp [other,absent,sel]

def State.rampBlocked (s : State) (port : Fin 4) : Bool :=
  let mask := Source.portMask port
  s.unknown &&& mask != 0 || (s.written &&& mask != 0 && s.pdm &&& mask != 0)

def State.wholePdm (s : State) : Prop := s.unknown = 0 ∧ s.written = 0x7777

/-- Admission at each selected buffer. This checks native evolving captures.
    A sampled fallback and a zero derivative are static writes in this IR. -/
def State.checkGate (s : State) (port : Fin 4) (w : SbgBuffer) : Except String Unit :=
  if w.staged.any (·.evolving) && s.rampBlocked port then
    .error "ramp requires an open RF port"
  else .ok ()

theorem State.closed_rejected {s : State} (known : s.wholePdm) {port : Fin 4}
    (closed : s.pdm &&& Source.portMask port ≠ 0) {w : SbgBuffer}
    (live : w.staged.any (·.evolving)) :
    s.checkGate port w = .error "ramp requires an open RF port" := by
  have covered : ((0x7777 : Word) &&& Source.portMask port != 0) = true := by
    exact (by decide : ∀ p : Fin 4, ((0x7777 : Word) &&& Source.portMask p != 0) = true) port
  unfold checkGate rampBlocked
  rw [known.2]
  simp only [live,covered,bne_iff_ne.mpr closed,Bool.true_and,Bool.or_true,ite_true]

private def State.captured (s : State) (ports : BitVec 4) (authorized : Fin 128 → Bool) :
    Except String (Std.TreeMap (Fin 128) SbgBuffer × PdmNeeds) := do
  let mut buffers := s.buffers
  let mut needs := s.needs
  for (idx,w) in buffers do
    let port : Fin 4 := ⟨idx.val/32,by omega⟩
    if !ports.getLsbD port.val then continue
    s.checkGate port w
    if w.staged.any (·.evolving) then
      needs := {needs with hot := needs.hot ||| (Source.portMask port &&& ~~~s.written)}
    let reason := if w.staged.isSome then "" else
      if w.active.any (·.evolving) then "mid-ramp " else "phaseReset "
    buffers := buffers.insert idx (← (w.capture (authorized idx)).mapError (reason ++ ·))
  return (buffers,needs)

def State.capture (s : State) (ports : BitVec 4) (authorized : Fin 128 → Bool) :
    Except String State := do
  let (buffers,needs) ← s.captured ports authorized
  return {s with buffers,needs}

private def staged (s : State) (x : Row τ α (.rwg caps)) :
    Except String (Std.TreeMap (Fin 128) SbgBuffer × PdmNeeds) := do
  let mut board := s
  for (idx,mode) in x.stages do
    let port : Fin 4 := ⟨idx.val/32,by omega⟩
    let mask := Source.portMask port
    if x.parked.getLsbD port.val then
      if s.unknown &&& mask != 0 || s.pdm &&& mask == 0 then
        throw "rebind requires a physically parked port"
      board := {board with needs := board.needs.inheritCold s.written mask}
    board ← board.stage idx mode
  return (board.buffers,board.needs)

private def callBuffers (protect : Fin 4 → Bool) (s : State) (x : Row τ α (.rwg caps)) :
    Except String (Std.TreeMap (Fin 128) SbgBuffer) := do
  let mut buffers := s.buffers
  let (mask,required) := x.pdmInput
  if (s.unknown &&& mask) != 0 || ((s.pdm ^^^ required) &&& mask) != 0 then
    throw "call entry PDM differs on the physical timeline"
  for p in List.finRange 4 do
    if protect p && !x.boundary.preservesOpen[p] then
      throw "subroutine switches a protected RF port"
  for (idx,w) in buffers do
    let port : Fin 4 := ⟨idx.val/32,by omega⟩
    let captures := x.boundary.tone[port].lastRelease.isSome
    let clears := x.boundary.phaseCleared.contains idx
    if (captures || x.invalidates.contains idx) &&
        (w.pending || (SbgLatch.blocks w.active && (captures || !clears))) then
      throw "subroutine capture conflicts with a live sibling SBG"
  for idx in x.invalidates do
    let active := SbgLatch.afterCall (x.boundary.phaseArmed.contains idx)
    buffers := if active.isSome then buffers.insert idx {active} else buffers.erase idx
  return buffers

private def stepRwg (protect : Fin 4 → Bool) (s : State) (x : Row τ α (.rwg caps)) :
    Except String (State × IslandOp (.rwg caps)) := do
  let (buffers,needs) ← staged s x
  let board := {s with buffers,needs}
  match x.timed.payload with
  | .callIso .. =>
    let buffers ← callBuffers protect board x
    let needs := board.needs.inheritCold s.written x.pdmInput.1
    if let some pdm := x.boundary.finalPdm then
      return ({s with buffers,needs,pdm,unknown := 0,written := 0x7777},x.timed.payload)
    return ({s with buffers,needs},x.timed.payload)
  | .peripheral (.pdmWrite value) =>
    let next ← board.writePdm x.pdmMask value
    return (next,.peripheral (.pdmWrite next.pdm))
  | .peripheral (.rwgCommit ports ..) => return (← board.capture ports x.authorized,x.timed.payload)
  | _ => return (board,x.timed.payload)

private def step (protect : Fin 4 → Bool) (s : State) :
    (k : BoardKind) → Row τ α k → Except String (State × IslandOp k)
  | .rsp, x => do
    let servo ← match x.timed.payload with
      | .callIso .. => Servo.issue s.servo x.boundary.servoWrites
      | .peripheral op => Servo.resolve s.servo op
    return ({s with servo},x.timed.payload)
  | .rwg _, x => stepRwg protect s x
  | _, x => pure (s,x.timed.payload)

/-- A PDM row carries a masked edit before resolution. The delivered
word is a full write, including every inherited sibling bit. -/
def pdmAfter (prior : Word) (x : Row τ α (.rwg caps)) : Word :=
  match x.timed.payload with
  | .callIso .. => x.boundary.finalPdm.getD prior
  | .peripheral (.pdmWrite value) => (prior &&& ~~~x.pdmMask) ||| (value &&& x.pdmMask)
  | _ => prior

def emitted (prior : Word) (x : Row τ α (.rwg caps)) : IslandOp (.rwg caps) :=
  match x.timed.payload with
  | .peripheral (.pdmWrite _) => .peripheral (.pdmWrite (pdmAfter prior x))
  | other => other

theorem Joined.pdm {a b z : Row τ α (.rwg caps)} (h : Joined i c a b z)
    (ha : a.timed.payload = .peripheral (.pdmWrite v))
    (hb : b.timed.payload = .peripheral (.pdmWrite w)) (old : Word) :
    (v ^^^ w) &&& a.pdmMask &&& b.pdmMask = 0 ∧
    pdmAfter old z = pdmAfter (pdmAfter old a) b ∧
    pdmAfter old z = pdmAfter (pdmAfter old b) a := by
  cases h with
  | @commit x y op _ _ _ _ ax by' _ merged =>
    rw [ha] at ax
    rw [hb] at by'
    cases ax; cases by'
    change (do
      let word ← mergePdm v a.pdmMask b.pdmMask w
      pure (RwgOp.pdmWrite word)) = Except.ok (ε := String) op at merged
    by_cases agree : (v ^^^ w) &&& a.pdmMask &&& b.pdmMask = 0
    case neg =>
      rw [mergePdm, ite_eq_left (bne_iff_ne.mpr agree)] at merged
      contradiction
    rw [mergePdm, ite_eq_right (mt bne_iff_ne.mp (fun ne => ne agree))] at merged
    cases merged
    refine ⟨agree,?_,?_⟩
    all_goals
      simp only [pdmAfter,combine,TimedOp.withPayload,ha,hb]
      apply BitVec.eq_of_getLsbD_eq
      intro bit inRange
      have eq := congrArg (fun x : Word => x[bit]) agree
      simp [inRange] at eq ⊢
      cases hx : a.pdmMask[bit] <;> cases hy : b.pdmMask[bit] <;> simp_all

theorem pdmConflict (i : BoardId r) (caps : RwgCaps) (m v p w : Word)
    (conflict : (v ^^^ w) &&& m &&& p ≠ 0) :
    TimedOp.merge i .commit (some (m,p)) (.rwg caps) (.pdmWrite v) (.pdmWrite w) =
      .error "conflicting same-port PDM commands" := by
  change (do
    let word ← mergePdm v m p w
    pure (RwgOp.pdmWrite word)) = Except.error (ε := String) _
  rw [mergePdm, ite_eq_left (bne_iff_ne.mpr conflict)]
  rfl

private theorem step_payload {s t : State} {x : Row τ α (.rwg caps)}
    (ok : step protect s _ x = .ok (t,op)) :
    t.pdm = pdmAfter s.pdm x ∧ op = emitted s.pdm x := by
  change stepRwg protect s x = _ at ok
  unfold stepRwg at ok
  cases hs : staged s x with
  | error e => simp [hs,Bind.bind,Except.bind] at ok
  | ok buf =>
    simp only [hs,Bind.bind,Except.bind] at ok
    cases hp : x.timed.payload with
    | callIso =>
      simp [hp,pdmAfter,emitted,Pure.pure,Except.pure] at ok ⊢
      cases f : x.boundary.finalPdm <;> simp [f] at ok ⊢ <;> grind
    | peripheral a =>
      cases a <;> simp [hp,pdmAfter,emitted,State.capture,State.writePdm,mergePdm,
        Bind.bind,Except.bind,Pure.pure,Except.pure] at ok ⊢ <;> grind

def ordered (c : Clock τ) (rows : List (Row τ α k)) :=
  (rows.zip rows.tail).all (fun (x,y) => c.before (x.tick c) (y.tick c))

/-- Each step changes only the payload. A resolved PDM word, for
example, inherits the exact issue, attachments and stage obligations. -/
private def deliver (x : Row τ α k) (op : IslandOp k) : Row τ α k :=
  {x with timed := x.timed.withPayload op}

inductive History (protect : Fin 4 → Bool) :
    State → List (Row τ α k) → State → List (Row τ α k) → Prop where
  | done : History protect s [] s []
  | next (accepted : step protect s k x = .ok (mid,op))
      (tail : History protect mid xs last ys) :
      History protect s (x::xs) last (deliver x op::ys)

def Row.setsPdm (x : Row τ α (.rwg caps)) : Bool :=
  match x.timed.payload with
  | .callIso .. => x.boundary.finalPdm.isSome
  | .peripheral (.pdmWrite _) => true
  | _ => false

private theorem step_gate {s t : State} {x : Row τ α (.rwg caps)}
    (ok : step protect s _ x = .ok (t,op)) (known : s.wholePdm ∨ x.setsPdm) : t.wholePdm := by
  change stepRwg protect s x = _ at ok
  unfold stepRwg at ok
  unfold State.wholePdm Row.setsPdm at *
  cases hs : staged s x with
  | error e => simp [hs,Bind.bind,Except.bind] at ok
  | ok buf =>
    simp only [hs,Bind.bind,Except.bind] at ok
    cases hp : x.timed.payload with
    | callIso =>
      cases f : x.boundary.finalPdm <;>
        simp [hp,f,Pure.pure,Except.pure] at ok known <;> grind
    | peripheral a =>
      cases a <;> simp [hp,State.capture,State.writePdm,mergePdm,
        Bind.bind,Except.bind,Pure.pure,Except.pure] at ok known <;> grind

/-- Every accepted prefix retains full selector knowledge after the first
    PDM write or a CALL with finalPdm, even across unrelated operations. -/
theorem History.wholePdm {entry exit : State} {xs ys : List (Row τ α (.rwg caps))}
    (h : History protect entry xs exit ys)
    (known : entry.wholePdm ∨ xs.any Row.setsPdm) : exit.wholePdm := by
  induction h with
  | done => simpa using known
  | next ok _ ih =>
    simp only [List.any_cons,Bool.or_eq_true] at known
    rcases known with h | h | h
    · exact ih (.inl (step_gate ok (.inl h)))
    · exact ih (.inl (step_gate ok (.inr h)))
    · exact ih (.inr h)

theorem History.effects {entry exit : State} {xs ys : List (Row τ α k)}
    (h : History protect entry xs exit ys) (c : Clock τ) (read : τ → Int) :
    ys.flatMap (Row.effects c read) = xs.flatMap (Row.effects c read) := by
  induction h with
  | done => rfl
  | next _ _ ih => simp only [List.flatMap_cons,ih]; rfl

/-- Independent ordered interpretation of the PDM stream. Keep one
emission per grouped row, including repeated values and call boundaries. -/
def stream (prior : Word) : List (Row τ α (.rwg caps)) → List (Row τ α (.rwg caps))
  | [] => []
  | x :: xs => deliver x (emitted prior x) :: stream (pdmAfter prior x) xs

theorem History.rwg {entry exit : State} {xs ys : List (Row τ α (.rwg caps))}
    (h : History protect entry xs exit ys) :
    ys = stream entry.pdm xs ∧ exit.pdm = xs.foldl pdmAfter entry.pdm := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | next ok _ ih =>
    obtain ⟨state,op⟩ := step_payload ok
    simp only [stream,List.foldl_cons,ih.1,ih.2,state,op,and_self]

theorem History.master {entry exit : State} {xs ys : List (Row τ α .master)}
    (h : History protect entry xs exit ys) : ys = xs ∧ exit = entry := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | @next s x mid op _ _ _ ok _ ih =>
    change Except.ok (ε := String) (s,x.timed.payload) = .ok (mid,op) at ok
    cases ok
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

private def execute (protect : Fin 4 → Bool) (entry : State) (xs : List (Row τ α k)) :
    Except String {p : State × List (Row τ α k) // History protect entry xs p.1 p.2} :=
  go entry xs [] (by intros; assumption)
where
  go (s : State) (todo out : List (Row τ α k))
      (pre : ∀ last ys, History protect s todo last ys →
        History protect entry xs last (out.reverse ++ ys)) :
      Except String {p : State × List (Row τ α k) // History protect entry xs p.1 p.2} :=
    match todo with
    | [] => .ok ⟨(s,out.reverse),by simpa using pre s [] .done⟩
    | x :: tail =>
      match h : step protect s k x with
      | .error e => .error (x.label ++ e)
      | .ok (mid,op) =>
        go mid tail (deliver x op :: out) (by
          intro last ys hs
          simpa using pre last _ (.next h hs))

structure Resolved (i : BoardId r) (c : Clock τ) (protect : Fin 4 → Bool) (entry : State)
    (input : List (Row τ α k)) where
  private mk ::
  rows : List (Row τ α k)
  exit : State
  history : ∃ grouped, arrange i c input = .ok grouped ∧
    History protect entry grouped.val exit rows
  ordered : Device.ordered c rows = true
  closed : exit.buffers.any (fun _ w => w.pending) = false

theorem Resolved.preserves {input : List (Row τ α k)} (a : Resolved i c protect entry input)
    (read : τ → Int) (h : Faithful c read) :
    (a.rows.flatMap (Row.effects c read)).Perm (input.flatMap (Row.effects c read)) := by
  obtain ⟨grouped,_,steps⟩ := a.history
  rw [steps.effects]
  exact grouped.property.effects read h

/-- Servo resolution checks transitions, but the command and all
    attached operands pass through unchanged. -/
theorem History.rsp {entry exit : State} {xs ys : List (Row τ α .rsp)}
    (h : History protect entry xs exit ys) : ys = xs := by
  induction h with
  | done => rfl
  | @next s x mid op _ _ _ ok _ ih =>
    have payload : op = x.timed.payload := by
      simp only [step] at ok
      split at ok <;> try contradiction
      all_goals repeat first | contradiction | split at ok
      all_goals simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
      all_goals split at ok <;> cases ok <;> rfl
    rw [ih,payload]
    rfl

theorem Resolved.rsp {rows : List (Row τ α .rsp)}
    (a : Resolved i c protect entry rows) : Grouping i c rows a.rows := by
  obtain ⟨grouped,_,steps⟩ := a.history
  rw [steps.rsp]
  exact grouped.property

theorem Resolved.adjacent {c : Clock τ} (a : Resolved i c protect entry (input : List (Row τ α k)))
    {x y : Row τ α k} (h : (x,y) ∈ a.rows.zip a.rows.tail) :
    c.before (x.tick c) (y.tick c) = true :=
  List.all_eq_true.mp a.ordered _ h

theorem Resolved.bindingOrder {s} {input : List (Row (Template.Time s) α k)} (c : Clock (Template.Time s))
    (comparison : c.before = Template.Time.before)
    (a : Resolved i c protect entry input) (b : Template.Binding s)
    {x y : Row (Template.Time s) α k} (h : (x,y) ∈ a.rows.zip a.rows.tail) :
    (x.tick c |>.eval b) ≤ (y.tick c |>.eval b) := by
  have le := a.adjacent h
  rw [comparison] at le
  exact Template.Time.before_sound le b

theorem Grouping.masterPins {xs ys : List (Row τ α .master)} (g : Grouping i c xs ys)
    (read : τ → Int) (h : Faithful c read) (bit : Fin 32) :
    (ys.flatMap (pinEdits c read bit)).Perm (xs.flatMap (pinEdits c read bit)) := by
  induction g with
  | start p => exact p.flatMap_right _
  | join _ _ _ merged ih =>
    simpa only [List.flatMap_append,List.flatMap_cons,merged.pinEdits read h bit,List.append_assoc] using ih

theorem Resolved.nondecreasing {input : List (Row τ α k)}
    (a : Resolved i c protect entry input) (read : τ → Int)
    (monotone : ∀ x y, c.before x y → read x ≤ read y) :
    a.rows.Pairwise (fun x y => read (x.tick c) ≤ read (y.tick c)) := by
  suffices ∀ xs : List (Row τ α k), Device.ordered c xs = true →
      xs.Pairwise (fun x y => read (x.tick c) ≤ read (y.tick c)) from this _ a.ordered
  intro xs
  induction xs with
  | nil => exact fun _ => .nil
  | cons x xs ih =>
    intro ok
    cases xs with
    | nil => simp
    | cons y ys =>
      have both : c.before (x.tick c) (y.tick c) = true ∧
          Device.ordered c (y :: ys) = true := by
        simpa [Device.ordered] using ok
      have xy := monotone _ _ both.1
      have tail := ih both.2
      refine .cons ?_ tail
      intro z mem
      rcases List.mem_cons.mp mem with eq | later
      · exact eq.symm ▸ xy
      · exact Int.le_trans xy ((List.pairwise_cons.mp tail).1 z later)

/-- A selected stream with strictly increasing calibrated issues has a
unique order. Other endpoints and preparation packets may interleave. -/
theorem restore {β : Type _} {xs ys : List β} (atTick : β → Int)
    (source : xs.Pairwise (fun a b => atTick a < atTick b))
    (sorted : ys.Pairwise (fun a b => atTick a ≤ atTick b)) (perm : ys.Perm xs) : ys = xs := by
  have ne := (perm.pairwise_iff (fun {_ _} => Ne.symm)).mpr (source.imp (fun h => Int.ne_of_lt h))
  have lt := (sorted.and ne).imp (fun h => Int.lt_of_not_ge (fun e => h.2 (Int.le_antisymm h.1 e)))
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ p q => False.elim (Int.lt_asymm p q)) lt source perm

/-- A merge contributes both attachment lists in order. No hypothesis
about unique deadlines or disjoint channels is needed for this trace. -/
private theorem arrange_trace {todo out : List (Row τ α k)} {xs g result}
    (ok : arrange.go i c xs todo out g = .ok result)
    (read : τ → Int) (faithful : Faithful c read) :
    result.val.flatMap (Row.effects c read) = (out.reverse ++ todo).flatMap (Row.effects c read) := by
  induction todo generalizing out with
  | nil =>
    simp only [arrange.go,pure,Except.pure] at ok
    cases ok
    simp
  | cons x tail ih =>
    rw [arrange.go.eq_def] at ok
    have move (h : ∃ g, arrange.go i c xs tail (x :: out) g = .ok result) :
        result.val.flatMap (Row.effects c read) =
          (out.reverse ++ x :: tail).flatMap (Row.effects c read) := by
      obtain ⟨_,step⟩ := h
      simpa using ih step
    cases out with
    | nil => exact move ⟨_,ok⟩
    | cons y ys =>
      simp only at ok
      split at ok
      · split at ok
        · split at ok
          · simp only [bind,Except.bind] at ok
            split at ok <;> try contradiction
            rename_i z _
            simpa only [List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
              List.append_nil,List.append_assoc,z.property.effects read faithful] using ih ok
          · exact move ⟨_,ok⟩
        · exact move ⟨_,ok⟩
      · exact move ⟨_,ok⟩

/-- Exact calibrated order, including ties, staging and origins. For a
family, instantiate read at any legal binding. -/
theorem Resolved.trace {input : List (Row τ α k)} (a : Resolved i c protect entry input)
    (read : τ → Int) (faithful : Faithful c read) :
    a.rows.flatMap (Row.effects c read) = (inputOrder c input).flatMap (Row.effects c read) := by
  obtain ⟨grouped,ok,steps⟩ := a.history
  rw [steps.effects]
  unfold arrange at ok
  simpa using arrange_trace ok read faithful

/-- Project a physical stream onto one observable, such as a single
generator in a multi-lane commit. The calibrated tick stays attached. -/
def Row.observe (c : Clock τ) (read : τ → Int) (select : α → List β) (x : Row τ α k) :=
  (x.attachments.flatMap select).map (read (x.tick c),·)

theorem ordered_items {xs : List α} (issue : α → Int) (items : α → List β)
    (order : xs.Pairwise (fun x y => issue x ≤ issue y)) :
    (xs.flatMap fun x => (items x).map (issue x,·)).Pairwise (fun x y => x.1 ≤ y.1) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    simp only [List.pairwise_map]
    exact List.pairwise_of_forall (by intros; exact Int.le_refl _)
  · apply order.imp
    intro x y le p hp q hq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
    exact le

theorem Resolved.selected {input : List (Row τ α k)} (a : Resolved i c protect entry input)
    (read : τ → Int) (monotone : ∀ x y, c.before x y → read x ≤ read y)
    (select : α → List β)
    (strict : (input.flatMap (Row.observe c read select)).Pairwise (fun x y => x.1 < y.1)) :
    a.rows.flatMap (Row.observe c read select) = input.flatMap (Row.observe c read select) := by
  have perm := a.preserves read (fun x y xy yx => Int.le_antisymm (monotone x y xy) (monotone y x yx))
  apply restore Prod.fst strict
  case perm =>
    unfold Row.observe
    simpa only [List.flatMap_assoc,List.flatMap_map,Row.effects,List.map_flatMap] using
      perm.flatMap_right (fun x => (select x.2).map (x.1,·))
  exact ordered_items (xs := a.rows) (fun x => read (x.tick c)) (fun x => x.attachments.flatMap select)
    (a.nondecreasing read monotone)

theorem Resolved.concrete_order {input : List (Row τ α k)}
    {shift : τ → Nat → τ} {read : τ → Int}
    (a : Resolved i (.concrete shift read) protect entry input) :
    let clk := Clock.concrete shift read
    a.rows.Pairwise (fun x y => read (x.tick clk) ≤ read (y.tick clk)) ∧
    (a.rows.flatMap (Row.effects clk read)).Perm (input.flatMap (Row.effects clk read)) :=
  ⟨a.nondecreasing read (fun _ _ h => of_decide_eq_true h),
    a.preserves read (fun _ _ h g => Int.le_antisymm (of_decide_eq_true h) (of_decide_eq_true g))⟩

/-- Keep the order evidence attached to the exact full-word stream,
rather than comparing only the last PDM shadow. -/
theorem Resolved.pdmStream {input : List (Row τ α (.rwg caps))}
    (a : Resolved i c protect entry input) :
    ∃ grouped, Grouping i c input grouped ∧ a.rows = stream entry.pdm grouped ∧
      a.exit.pdm = grouped.foldl pdmAfter entry.pdm ∧
      Device.ordered c (stream entry.pdm grouped) = true := by
  obtain ⟨xs,_,steps⟩ := a.history
  obtain ⟨rows,exit⟩ := steps.rwg
  exact ⟨xs.val,xs.property,rows,exit,rows ▸ a.ordered⟩

theorem Resolved.masterGroups {input : List (Row τ α .master)}
    (a : Resolved i c protect entry input) :
    Grouping i c input a.rows ∧ a.exit = entry := by
  obtain ⟨xs,_,steps⟩ := a.history
  exact ⟨steps.master.1.symm ▸ xs.property,steps.master.2⟩

def resolve (i : BoardId r) (c : Clock τ) (entry : State) (xs : List (Row τ α k))
    (protect : Fin 4 → Bool := fun _ => false) : Except String (Resolved i c protect entry xs) := do
  match h : arrange i c xs with
  | .error e => throw e
  | .ok sorted =>
    let run ← execute protect entry sorted.val
    let s := run.val.1
    let out := run.val.2
    if closed : s.buffers.any (fun _ w => w.pending) = false then
      if ok : ordered c out then
        return ⟨out,s,⟨sorted,h,run.property⟩,ok,closed⟩
      throw "crossing board deadlines"
    throw "unclosed physical RWG buffer"

end CatSeq.Device

namespace CatSeq.Device
open RTMQ.IR RTMQ.Spec
variable {r : Rig} {i : BoardId r} {shift : τ → Nat → τ} {read : τ → Int}
  {k : BoardKind} {xs ys : List (Row τ α k)}

def issueKey (shift : τ → Nat → τ) (read : τ → Int) (x : Row τ α k) :=
  read (x.tick (.concrete shift read))


private theorem strict_go {todo out : List (Row τ α k)} {g result}
    (ordered : todo.Pairwise (fun x y => issueKey shift read x ≤ issueKey shift read y))
    (later : ∀ x ∈ todo, ∀ y ∈ out, issueKey shift read y ≤ issueKey shift read x)
    (prior : out.Pairwise (fun x y => issueKey shift read y < issueKey shift read x))
    (plain : ∀ z ∈ out.reverse ++ todo, z.timed.kind = .commit)
    (ok : arrange.go i (.concrete shift read) xs todo out g = .ok result) :
    result.val.Pairwise (fun x y => issueKey shift read x < issueKey shift read y) := by
  induction todo generalizing out with
  | nil =>
    simp only [arrange.go,pure,Except.pure] at ok
    cases ok
    exact List.pairwise_reverse.mpr prior
  | cons x tail ih =>
    rw [arrange.go.eq_def] at ok
    simp only [List.forall_mem_append,List.mem_reverse,List.forall_mem_cons] at plain later
    obtain ⟨step,order⟩ := List.pairwise_cons.mp ordered
    cases out with
    | nil =>
      exact ih order (by simpa using fun z hz => step z hz) (by simp)
        (by simpa using plain.2) ok
    | cons y ys =>
      simp only at ok
      have le := later.1 y (by simp)
      have kc := plain.1 y (by simp)
      split at ok
      case isFalse h => exact False.elim (h (decide_eq_true le))
      split at ok
      · have both : (!prep x && !prep y) = true := by simp [prep,kc,plain.2.1]
        rw [ite_eq_left both] at ok
        simp only [bind,Except.bind] at ok
        split at ok <;> try contradiction
        rename_i z he
        have key : issueKey shift read z.val = issueKey shift read y ∧ z.val.timed.kind = .commit := by
          have j := z.property
          generalize z.val = w at j ⊢
          cases j with
          | commit ab ba _ _ _ _ _ _ =>
            have eq := Int.le_antisymm le (show issueKey shift read x ≤ issueKey shift read y from of_decide_eq_true ba)
            simp only [issueKey,combine,Row.tick,TimedOp.withPayload,TimedOp.releaseOwner]
            split
            · exact ⟨eq.symm,plain.2.1⟩
            · exact ⟨rfl,kc⟩
        apply ih order _ _ _ ok
        · intro p hp
          simpa only [List.forall_mem_cons,key.1] using later.2 p hp
        · simpa only [List.pairwise_cons,key.1] using prior
        · simp only [List.forall_mem_append,List.mem_reverse,List.forall_mem_cons,key.2]
          exact ⟨⟨trivial,fun w hw => plain.1 w (by simp [hw])⟩,plain.2.2⟩
      · rename_i neg
        have lt := Int.lt_of_not_ge (show ¬issueKey shift read x ≤ issueKey shift read y from
          fun e => neg (decide_eq_true e))
        apply ih order _ _ _ ok
        · intro w hw
          exact List.forall_mem_cons.mpr ⟨step w hw,later.2 w hw⟩
        · exact .cons (List.forall_mem_cons.mpr ⟨lt,fun w hw =>
            Int.lt_trans ((List.pairwise_cons.mp prior).1 w hw) lt⟩) prior
        · simp only [List.forall_mem_append,List.mem_reverse,List.forall_mem_cons]
          exact ⟨⟨plain.2.1,List.forall_mem_cons.mp plain.1⟩,plain.2.2⟩


/-- A concrete commit-only stream has exactly one surviving row per
issue tick. Preparation rows may intentionally share the commit deadline. -/
theorem Resolved.commit_order {xs : List (Row τ α .master)}
    (a : Resolved i (.concrete shift read) protect entry xs)
    (plain : ∀ z ∈ xs, z.timed.kind = .commit) :
    a.rows.Pairwise (fun x y => issueKey shift read x < issueKey shift read y) := by
  obtain ⟨sorted,ok,steps⟩ := a.history
  rw [steps.master.1]
  unfold arrange at ok
  let init := xs.filter prep ++ xs.filter (!prep ·)
  have order := Scheduling.Placement.byDeadline_order (issueKey shift read) init
  have perm := order.1.trans (List.filter_append_perm prep xs)
  apply strict_go order.2 _ _ _ ok
  · simp
  · simp
  · simp only [List.reverse_nil,List.nil_append]
    exact fun z hz => plain z (perm.mem_iff.mp hz)

end CatSeq.Device
