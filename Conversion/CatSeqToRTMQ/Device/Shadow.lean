import CatSeq.Analysis.StateTransfer
import RTMQ.Dialect.Board.Operation
import RTMQ.Dialect.Board.Plan
import CatSeq.Dialect.Device.EndpointMap
import CatSeq.Dialect.Device.Operation
import CatSeq.Dialect.Time

namespace CatSeq
open RTMQ.Spec RTMQ.IR

/-- Read and write admission uses the last write of the same physical wire.
The clock comparison must cover the full parameter domain. -/
def checkAccess (latest : EndpointMap r τ) (before : τ → τ → Bool)
    (now : τ) (key : WireEndpoint r) : Except String Unit :=
  if (latest.lookup key).all (before · now) then .ok ()
  else .error "out-of-order endpoint access"

theorem checkAccess_order {latest : EndpointMap r τ} {before : τ → τ → Bool}
    {now prior : τ} {key : WireEndpoint r}
    (seen : latest.lookup key = some prior) (ok : checkAccess latest before now key = .ok ()) :
    before prior now = true := by
  simp [checkAccess,seen] at ok
  exact ok

/-- A cut or invalidated value alone does not unlock wiring.
Protection floors remain cumulative across a parked rebind. -/
structure EndpointCalibration where
  factor : Nat
  lead : Duration
  generator : Option (Duration × Option (Fin 4) × StaticTone × Bool × RfSafetyMode) := none
  deriving DecidableEq

abbrev Wiring (r : Rig) := EndpointMap r EndpointCalibration

def EndpointCalibration.rf (c : RfChan r) (idle : StaticTone) (protectedPort : Bool) : EndpointCalibration :=
  -- The controller's audited port contract owns cumulative safety floors.
  ⟨c.passFactor,c.sbgDelay,some (c.pdmDelay,c.markPin,idle,c.ampRampCapable,
    if protectedPort then .muteOnStop else c.safety)⟩

def Wiring.install (w : Wiring r) (e : WireEndpoint r) (value : EndpointCalibration) :
    Except String (Wiring r) :=
  match w.lookup e with
  | none => .ok (w.insert e value)
  | some old =>
    if old = value then .ok w
    else .error "inconsistent physical calibration"

def Wiring.claim (w : Wiring r) (e : WireEndpoint r) (factor : Nat) (lead : Duration) :=
  w.install e ⟨factor,lead,none⟩

theorem Wiring.causal {w next : Wiring r} {e : WireEndpoint r} {x y : EndpointCalibration}
    (prior : w.lookup e = some x)
    (ok : w.install e y = .ok next) (t u : Int) (ordered : t ≤ u) (delay : Nat) :
    x = y ∧ t - x.lead.cycles - delay ≤ u - y.lead.cycles - delay := by
  simp [install,prior] at ok
  split at ok <;> simp_all

def Wiring.generator (w : Wiring r) (c : RfChan r) (lanes : List (Fin 128 × StaticTone))
    (protectedPort : Bool := false) : Except String (Wiring r) :=
  ((c.sbg,c.idleTone) :: lanes).foldlM (fun table (idx,idle) =>
    table.install (.generator c.board idx) (.rf c idle protectedPort)) w

def Wiring.port (w : Wiring r) (i : BoardId r) (p : Fin 4) (lead : Duration) :=
  w.claim (.rwgPdm i p) 1 lead

def Wiring.join (a b : Wiring r) : Except String (Wiring r) :=
  b.toList.foldlM (fun t (e,x) => t.install e x) a

/-- Requirements on selectors that had no established value at entry.
A caller-owned ramp gate must be open. A first masked write uses the
cold selector (1) for any sibling it inherits. -/
structure PdmNeeds where
  hot : Word := 0
  cold : Word := 0
  deriving DecidableEq

def PdmNeeds.union (x y : PdmNeeds) : PdmNeeds :=
  ⟨x.hot ||| y.hot,x.cold ||| y.cold⟩

def PdmNeeds.inheritCold (n : PdmNeeds) (written mask : Word) : PdmNeeds :=
  {n with cold := n.cold ||| (mask &&& ~~~written)}

def PdmNeeds.accepts (n : PdmNeeds) (written word unknown : Word) :=
  (written &&& n.hot &&& (word ||| unknown)) == 0 &&
  (written &&& n.cold &&& ((word ^^^ 0x1111) ||| unknown)) == 0

theorem PdmNeeds.open_bit {n : PdmNeeds} {written word unknown : Word}
    (ok : n.accepts written word unknown) {b : Nat}
    (live : written.getLsbD b) (needed : n.hot.getLsbD b) :
    word.getLsbD b = false ∧ unknown.getLsbD b = false := by
  have h := congrArg (fun w : Word => w.getLsbD b)
    (eq_of_beq (Bool.and_eq_true_iff.mp ok).1)
  simpa [live,needed] using h

theorem PdmNeeds.cold_bit {n : PdmNeeds} {written word unknown : Word}
    (ok : n.accepts written word unknown) {b : Nat}
    (live : written.getLsbD b) (needed : n.cold.getLsbD b) :
    word.getLsbD b = (0x1111 : Word).getLsbD b ∧ unknown.getLsbD b = false := by
  have h := congrArg (fun w : Word => w.getLsbD b)
    (eq_of_beq (Bool.and_eq_true_iff.mp ok).2)
  simpa [live,needed] using h

/-- Observations within an arm, including transient writes. A lane may
be claimed without a write (an idle bank member). A zero bound cannot
support any protected floor, including a phase reset or unknown value. -/
structure RfUses (r : Rig) where
  lanes : EndpointMap r (Option Nat) := {}
  muted : EndpointMap r Unit := {}
  gates : List (BoardId r × PdmNeeds) := []
  /-- An omitted grid lane had never been driven on entry. -/
  unused : EndpointMap r Unit := {}

namespace RfUses

def depend (u : RfUses r) (i : BoardId r) (need : PdmNeeds) : RfUses r :=
  if need == {} then u else {u with gates := (i,need) :: u.gates}

def level (start : Amp) (stop : Option Amp) (valid : Bool) : Nat :=
  if valid then min start.toAp0.toNat (stop.elim 0 (·.toAp0.toNat)) else 0

theorem level_allows {floor : Nat} (pos : 0 < floor) (a : Amp) (b : Option Amp) (valid : Bool) :
    floor ≤ level a b valid ↔ valid ∧ floor ≤ a.toAp0.toNat ∧ b.any (fun v => floor ≤ v.toAp0.toNat) := by
  cases valid <;> cases b <;> simp [level,Option.elim,Nat.not_le.mpr pos] <;> omega

/-- Three times each Bernstein ordinate, in AP0 code units. -/
def hull (x y z t : Int) : Nat :=
  if [x,y,z,t].all (· ≤ 3 * 0x7ffff) then (min (min x y) (min z t)).toNat / 3 else 0

theorem hull_allows {floor : Nat} (pos : 0 < floor) (x y z t : Int) :
    floor ≤ hull x y z t ↔
      [x,y,z,t].all (fun v => 3 * (floor : Int) ≤ v && v ≤ 3 * 0x7ffff) := by
  simp [hull]
  split <;> omega

def observe (u : RfUses r) (e : WireEndpoint r) (bound : Option Nat) : RfUses r :=
  let prior := (u.lanes.lookup e).join
  let low := match prior,bound with
    | some x, some y => some (min x y)
    | _,_ => prior.orElse (fun _ => bound)
  {u with lanes := u.lanes.insert e low}

def gate (u : RfUses r) (i : BoardId r) (p : Fin 4) (on : Bool) : RfUses r :=
  if on then u else {u with muted := u.muted.insert (.rwgPdm i p) ()}

/-- Keep the boundary of every call. A certificate for one occurrence
cannot cover an opaque clobber in a later call, even on the same lane. -/
def called (u : RfUses r) (i : BoardId r) (preserved : Vector Bool 4)
    (clobbers : List (WireEndpoint r)) (bounds : List (Fin 128 × Nat)) : RfUses r :=
  let ports := (List.finRange 4).foldl (fun a p => a.gate i p preserved[p]) u
  let known := bounds.foldl (fun a row => a.observe (.generator i row.1) (some row.2)) ports
  clobbers.foldl (fun a e => match e with
    | .generator b j =>
      if b == i && bounds.any (·.1 == j) then a else a.observe e (some 0)
    | _ => a) known

def union (a b : RfUses r) : RfUses r :=
  b.lanes.entries.fold (fun u (e,v) => u.observe e v)
    {a with muted := a.muted.overlay b.muted, gates := a.gates ++ b.gates,
            unused := a.unused.overlay b.unused}

/-- In a fork, an untouched copy of the entry calibration is not an
access. Only an explicit parked set can change an existing generator.
Other endpoints have no rebind rule. -/
def accessed (u : RfUses r) (w : Wiring r) : Wiring r :=
  w.entries.fold (fun out (e,v) =>
    if (e matches .generator ..) && !u.lanes.contains e then out else out.insert e v) {}

theorem observed {u : RfUses r} {e : WireEndpoint r} {n : Nat} :
    (u.observe e (some n)).lanes.lookup e =
      some (some (min ((u.lanes.lookup e).join.getD n) n)) := by
  simp only [observe,EndpointMap.lookup_insert]
  cases (u.lanes.lookup e).join <;> simp

/-- An opaque generator clobber loses every positive bound, even
if the history already contains a certified write to that generator. -/
theorem opaque_single (u : RfUses r) (i b : BoardId r) (j : Fin 128)
    (preserved : Vector Bool 4) :
    (u.called i preserved [.generator b j] []).lanes.lookup (.generator b j) =
      some (some 0) := by
  simp [called,observed]

end RfUses

/-- Static calibration and the cumulative obligations derived while
visiting the actual carriers. A port can have many generator handles.
An existing resident entry authorizes a stronger floor through an alias. -/
structure RfClaims (r : Rig) where
  wiring : Wiring r := {}
  resident : EndpointMap r Unit := {}
  required : List (BoardId r × Fin 4) := []
  floors : EndpointMap r Nat := {}
  uses : RfUses r := {}

def Source.GateEntry.lanes : Source.GateEntry → List (Fin 128 × StaticTone)
  | .bank xs => xs
  | _ => []

namespace RfClaims

def raiseFloor (floors : EndpointMap r Nat) (key : WireEndpoint r) (n : Nat) :=
  floors.insert key (max n ((floors.lookup key).getD 0))

theorem raised {floors : EndpointMap r Nat} {key : WireEndpoint r} {n : Nat} :
    (raiseFloor floors key n).lookup key = some (max n ((floors.lookup key).getD 0)) := by
  exact EndpointMap.lookup_insert ..

def strongest (left right : EndpointMap rig Nat) := right.entries.fold
  (fun acc (e,n) => raiseFloor acc e n) left

/-- A floor from one alternative cannot silently change the calibration
contract of an ordinary generator used by the other alternative. -/
def accepts (s other : RfClaims r) : Bool :=
  other.floors.toList.all fun (e,_) => match e with
    | .generator i idx =>
      !s.wiring.contains e || s.resident.contains (.rwgPdm i ⟨idx.val / 32,by omega⟩)
    | _ => false

def supported (s : RfClaims r) (u : RfUses r) : Bool :=
  u.muted.toList.all (fun (e,_) => !s.resident.contains e) &&
  u.lanes.toList.all fun (e,v) => v.all fun n => (s.floors.lookup e).all (· ≤ n)

/-- Alternatives must agree on the complete exit calibration. A fork
executes both arms, so the untouched copy of an inherited lane yields
to the arm that actually uses it. Both cases retain all observations. -/
def wiringAtJoin (a b : RfClaims r) (forkEntry : Option (Wiring r)) :
    Except String (Wiring r) :=
  match forkEntry with
    | none => a.wiring.join b.wiring
    | some base => do
      let used ← (a.uses.accessed a.wiring).join (b.uses.accessed b.wiring)
      pure (base.overlay used)

def join (a b : RfClaims r) (forkEntry : Option (Wiring r) := none) :
    Except String (RfClaims r) := do
  unless a.accepts b && b.accepts a do throw "inconsistent physical calibration"
  let wiring ← a.wiringAtJoin b forkEntry
  let next : RfClaims r :=
    {wiring, resident := a.resident.overlay b.resident
     required := (a.required ++ b.required).eraseDups
     floors := strongest a.floors b.floors
     uses := a.uses.union b.uses}
  unless next.supported a.uses && next.supported b.uses do
    throw "branch violates protected tone amplitude or port"
  return next

theorem join_compatible {a b next : RfClaims r} {entry}
    (ok : a.join b entry = .ok next) :
    (a.accepts b ∧ b.accepts a) ∧ next.supported a.uses ∧ next.supported b.uses := by
  unfold join at ok
  by_cases h : a.accepts b && b.accepts a
  · refine ⟨Bool.and_eq_true_iff.mp h,?_⟩
    simp only [h, ↓reduceIte, bind, Except.bind, pure, Except.pure] at ok
    cases hw : a.wiringAtJoin b entry <;> rw [hw] at ok
    · contradiction
    simp only at ok
    split at ok
    · cases ok
      exact Bool.and_eq_true_iff.mp (by assumption)
    · contradiction
  · simp [h] at ok; contradiction

theorem supported_port {s : RfClaims r} {u : RfUses r} {e}
    (ok : s.supported u) (mute : (e,()) ∈ u.muted.toList) : s.resident.contains e = false := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ mute
  simpa using h

theorem supported_level {s : RfClaims r} {u : RfUses r} {e n floor}
    (ok : s.supported u) (write : (e,some n) ∈ u.lanes.toList)
    (required : s.floors.lookup e = some floor) : floor ≤ n := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ write
  simpa [required] using h

/-- The bank list carries the idle tone for each additional generator.
An established unprotected handle cannot silently acquire a different
safety mode. A declared resident port owns the maximum required floor. -/
def carrier (s : RfClaims r) (c : RfChan r) (lanes : List (Fin 128 × StaticTone) := [])
    (declarePort := false) : Except String (RfClaims r) := do
  let port := WireEndpoint.rwgPdm c.board c.port
  let owned := declarePort || s.resident.contains port ||
    (c.safety != .muteOnStop && !(c.sbg :: lanes.map Prod.fst).any fun idx =>
      s.wiring.contains (.generator c.board idx))
  let wiring ← s.wiring.generator c lanes owned
  let uses := (c.sbg :: lanes.map Prod.fst).foldl
    (fun u idx => u.observe (.generator c.board idx) none) s.uses
  let .keepNominal floor _ := c.safety | return {s with wiring,uses}
  let n := max 1 floor.toAp0.toNat
  let floors := (c.sbg :: lanes.map Prod.fst).foldl
    (fun m idx => raiseFloor m (.generator c.board idx) n) s.floors
  let required := if s.resident.contains port then s.required else (c.board,c.port) :: s.required
  return {wiring, floors, required, uses, resident := s.resident.insert port ()}

/-- A closing gate owns the shared port only. Enabling a bank also
establishes all of its idle calibrations, even the unused lanes. -/
def device (s : RfClaims r) : Source.Op r V → Except String (RfClaims r)
  | .rf c (.gate on kind) => do
    let next ← if on then s.carrier c kind.lanes else pure s
    return {next with uses := next.uses.gate c.board c.port on, wiring := ← next.wiring.port c.board c.port c.pdmDelay}
  | .rf c _ => s.carrier c
  | _ => pure s

end RfClaims

namespace Wiring

def Retains (w next : Wiring r) : Prop :=
  ∀ e v, w.lookup e = some v → next.lookup e = some v

theorem installed {w next : Wiring r} {key : WireEndpoint r} {v : EndpointCalibration}
    (h : w.install key v = .ok next) : w.Retains next ∧ next.lookup key = some v := by
  unfold install at h
  split at h
  · rename_i old
    cases h
    refine ⟨?_,EndpointMap.lookup_insert ..⟩
    intro e x prior
    have ne : key.physicalKey ≠ e.physicalKey := by
      intro eq
      unfold EndpointMap.lookup at old prior
      rw [eq,prior] at old
      contradiction
    exact (EndpointMap.lookup_insert_ne _ _ _ _ ne).trans prior
  · split at h
    · cases h
      exact ⟨fun _ _ h => h,by simp_all⟩
    · contradiction

/-- All aliases and all lanes, including unused bank members, must
agree. A successful registration preserves every existing calibration. -/
theorem generator_covered {w next : Wiring r} {c : RfChan r} {xs owned}
    (ok : w.generator c xs owned = .ok next) :
    w.Retains next ∧ ∀ item ∈ (c.sbg,c.idleTone) :: xs,
      next.lookup (.generator c.board item.1) = some (.rf c item.2 owned) := by
  unfold generator at ok
  generalize (c.sbg,c.idleTone) :: xs = all at ok ⊢
  induction all generalizing w with
  | nil => cases ok; exact ⟨fun _ _ h => h,by simp⟩
  | cons item tail ih =>
    obtain ⟨idx,idle⟩ := item
    simp only [List.foldlM_cons] at ok
    cases hw : w.install (.generator c.board idx) (.rf c idle owned) with
    | error e => rw [hw] at ok; contradiction
    | ok mid =>
      rw [hw] at ok
      obtain ⟨kept,here⟩ := installed hw
      obtain ⟨later,rest⟩ := ih (w := mid) ok
      refine ⟨fun e v h => later e v (kept e v h),?_⟩
      intro item mem
      rcases List.mem_cons.mp mem with rfl | hm
      · exact later _ _ here
      · exact rest item hm

end Wiring

namespace RfClaims

private theorem bank_floor (floors : EndpointMap r Nat) (i : BoardId r)
    (n : Nat) (lanes : List (Fin 128)) (j : Fin 128) :
    let key := WireEndpoint.generator i j
    let final := lanes.foldl (fun m idx => raiseFloor m (.generator i idx) n) floors
    final.lookup key = if j ∈ lanes then some (max n ((floors.lookup key).getD 0))
      else floors.lookup key := by
  induction lanes generalizing floors with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases h : x = j
    · subst x
      simp [raised,← Nat.max_assoc]
    · have ne : (WireEndpoint.generator i x).physicalKey ≠ (WireEndpoint.generator i j).physicalKey := by
        intro eq
        have same := WireEndpoint.key_injective (x := .generator i x) (y := .generator i j) eq
        cases same
        contradiction
      simp [raiseFloor,EndpointMap.lookup_insert_ne _ _ _ _ ne,Ne.symm h]

theorem carrier_floor {s u : RfClaims r} {c : RfChan r} {xs declared a dt j}
    (resident : c.safety = .keepNominal a dt)
    (lane : j ∈ c.sbg :: xs.map Prod.fst)
    (h : s.carrier c xs declared = .ok u) :
    let key := WireEndpoint.generator c.board j
    u.floors.lookup key = some (max (max 1 a.toAp0.toNat) ((s.floors.lookup key).getD 0)) := by
  simp only [carrier,bind,Except.bind,pure,Except.pure,resident] at h
  split at h <;> try contradiction
  cases h
  exact (bank_floor _ _ _ (c.sbg :: xs.map Prod.fst) j).trans (ite_eq_left lane)

theorem carrier_retains {s u : RfClaims r} {c : RfChan r} {xs declared}
    (h : s.carrier c xs declared = .ok u) : s.wiring.Retains u.wiring := by
  simp only [carrier,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i _ hw
  split at h <;> cases h <;> exact (Wiring.generator_covered hw).1

theorem shared_delay {s u : RfClaims r} {c : RfChan r} {on kind old}
    (prior : s.wiring.lookup (.rwgPdm c.board c.port) = some old)
    (h : s.device (.rf (V := V) c (.gate on kind)) = .ok u) :
    old = ⟨1,c.pdmDelay,none⟩ ∧ u.wiring.lookup (.rwgPdm c.board c.port) = some old := by
  suffices ∃ mid, s.wiring.Retains mid ∧ mid.port c.board c.port c.pdmDelay = .ok u.wiring by
    obtain ⟨mid,keep,hw⟩ := this
    have seen := keep _ _ prior
    exact ⟨(Wiring.causal seen hw 0 0 (by decide) 0).1,(Wiring.installed hw).1 _ _ seen⟩
  cases on <;> simp only [device,Bool.false_eq_true,ite_false,ite_true,bind,Except.bind,pure,Except.pure] at h
  · split at h <;> try contradiction
    cases h
    exact ⟨_,fun _ _ h => h,by assumption⟩
  · split at h <;> try contradiction
    rename_i mid hm
    split at h <;> try contradiction
    cases h
    exact ⟨_,carrier_retains hm,by assumption⟩

end RfClaims

structure Anchor where
  b : Int := 0
  deriving DecidableEq, Repr, Inhabited

def Anchor.before (x y : Anchor) := decide (x.b ≤ y.b)

/-- The time representation determines the order test. No caller supplies a
custom comparison or instantiates a family at a representative point. -/
inductive AccessClock : Type → Type where
  | fixed : AccessClock Anchor
  | family {s : Template.Schema} : AccessClock (Template.Time s)

def AccessClock.before : AccessClock τ → τ → τ → Bool
  | .fixed => Anchor.before
  | .family => Template.Time.before

/-- Logical access precedes calibrated issue ordering. A span flush
does not start a new clock or remove an endpoint's calibration. -/
structure EndpointHistory (r : Rig) (τ : Type) where
  wiring : Wiring r := {}
  latest : EndpointMap r τ := {}

namespace EndpointHistory

structure Valid (prior next : EndpointHistory r τ) (clock : AccessClock τ)
    (key : WireEndpoint r) (lead : Duration) (now : τ) : Prop where
  nonnegative : 0 ≤ lead.cycles
  ordered : ∀ t, prior.latest.lookup key = some t → clock.before t now = true
  consistent : ∀ old, prior.wiring.lookup key = some old → old = ⟨1,lead,none⟩
  recorded : next.latest.lookup key = some now
  calibrated : next.wiring.lookup key = some ⟨1,lead,none⟩
  untouched : ∀ other : WireEndpoint r, key.physicalKey ≠ other.physicalKey →
    next.latest.lookup other = prior.latest.lookup other ∧
    next.wiring.lookup other = prior.wiring.lookup other

/-- Carry the success proof for the actual transition, including aliases
of an existing physical key. The caller supplies its logical clock. -/
def admitEdge (s : EndpointHistory r τ) (clock : AccessClock τ)
    (key : WireEndpoint r) (lead : Duration) (now : τ) :
    Except String {next // Valid s next clock key lead now} := do
  if neg : lead.cycles < 0 then throw "negative lead"
  else
    match claimed : s.wiring.claim key 1 lead with
    | .error msg => throw msg
    | .ok wiring =>
      match ordered : checkAccess s.latest clock.before now key with
      | .error msg => throw msg
      | .ok _ =>
        return ⟨⟨wiring,s.latest.insert key now⟩,by
          refine ⟨Int.le_of_not_gt neg, fun _ h => checkAccess_order h ordered,
            ?_, EndpointMap.lookup_insert .., ?_, ?_⟩
          · intro old h
            exact (Wiring.causal h claimed 0 0 (by decide) 0).1
          · simp only [Wiring.claim,Wiring.install] at claimed
            split at claimed
            · cases claimed
              exact EndpointMap.lookup_insert ..
            · split at claimed
              · cases claimed
                simp_all
              · contradiction
          · intro other ne
            refine ⟨EndpointMap.lookup_insert_ne _ _ _ _ ne,?_⟩
            simp only [Wiring.claim,Wiring.install] at claimed
            split at claimed
            · cases claimed
              exact EndpointMap.lookup_insert_ne _ _ _ _ ne
            · split at claimed
              · cases claimed
                rfl
              · contradiction⟩

theorem Valid.fixed {x y : EndpointHistory r Anchor}
    (v : x.Valid y .fixed key lead now) (h : x.latest.lookup key = some t) :
    t.b ≤ now.b := of_decide_eq_true (v.ordered _ h)

theorem Valid.family {x y : EndpointHistory r (Template.Time s)}
    (v : x.Valid y .family key lead now) (h : x.latest.lookup key = some t)
    (b : Template.Binding s) : (t.eval b).cycles ≤ (now.eval b).cycles :=
  Template.Time.before_sound (v.ordered _ h) b

/-- Apply exactly the logical write footprint to a history. The base
may include additional writes performed by physical staging. -/
def record (base : EndpointMap r τ) (now : τ) (a : Source.Access r) :=
  a.wires.foldl (fun acc key => acc.insert key now) base

/-- A single ordinary write claims its calibrated endpoint. A compound RF
access also observes its port, and only advances the wires it writes.
A later source gate can therefore issue before a static set. A rebind
must retain its parked marker through physical resolution. This history
alone cannot establish which gates are open at the calibrated issue. -/
def visit (s : EndpointHistory r τ) (clock : AccessClock τ) (now : τ)
    (a : Source.Access r) : Except String (EndpointHistory r τ) := do
  match a.rf, a.reads, a.wires with
  | none, [], [key] => return (← s.admitEdge clock key a.pathDelay now).val
  | _, _, _ =>
    if a.pathDelay < 0 then throw "negative lead"
    for key in a.reads ++ a.wires do checkAccess s.latest clock.before now key
    return {s with latest := record s.latest now a}

theorem visit_single {x y : EndpointHistory r τ} {clock : AccessClock τ}
    {key : WireEndpoint r} {lead : Duration} {now : τ} {channel : Nat}
    (ok : x.visit clock now {wires := [key], pathDelay := lead, channel} = .ok y) :
    x.Valid y clock key lead now := by
  simp only [visit,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  rename_i v _
  exact v.property


/-- RF accesses advance every declared output, including the paired
mark. An unrelated read does not acquire a write timestamp. -/
theorem visit_rf {s next : EndpointHistory r τ} {clock : AccessClock τ}
    {a : Source.Access r} {now : τ} (rf : a.rf = some c)
    (ok : s.visit clock now a = .ok next) (key : WireEndpoint r) :
    next.latest.lookup key =
      if a.wires.any (fun e => e.physicalKey == key.physicalKey) then some now
      else s.latest.lookup key := by
  simp only [visit,rf,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  cases ok
  simp only
  unfold record
  generalize a.wires = xs
  generalize s.latest = prior
  induction xs generalizing prior with
  | nil => simp
  | cons e xs ih =>
    simp only [List.foldl_cons,List.any_cons,ih]
    by_cases eq : e.physicalKey = key.physicalKey
    · simp [EndpointMap.lookup,EndpointMap.insert,eq,EndpointIndex.find_put]
    · simp [eq,EndpointMap.lookup_insert_ne _ _ _ _ eq]
end EndpointHistory

/-- Consume one source event before ordering by physical issue. The
calibration of an ordinary write and the RF claims share one map. -/
def RfClaims.visit (s : RfClaims r) (latest : EndpointMap r τ)
    (clock : AccessClock τ) (now : τ) (op : Source.Op r V) :
    Except String (RfClaims r × EndpointMap r τ) := do
  let next ← (EndpointHistory.mk s.wiring latest).visit clock now op.access
  let claims ← ({s with wiring := next.wiring} : RfClaims r).device op
  return (claims,next.latest)

structure Park where
  first : Bool
  closed : Bool
  zero : Bool

/-- Only an explicit full set at a fresh epoch with the port shut and
the old generator at steady zero can take the rebind branch. -/
def Wiring.establish (w : Wiring r) (c : RfChan r) (p : Park) : Wiring r × Bool :=
  let profile := EndpointCalibration.rf c c.idleTone false
  let key := WireEndpoint.generator c.board c.sbg
  if p.first && p.closed && p.zero && (w.lookup key).any (· != profile) then
    (w.insert key profile,true)
  else (w,false)

theorem Wiring.rebind_safe {w : Wiring r} {c : RfChan r} {p : Park}
    (ok : (w.establish c p).2) :
    p.first ∧ p.closed ∧ p.zero ∧
    (w.establish c p).1.lookup (.generator c.board c.sbg) =
      some (EndpointCalibration.rf c c.idleTone false) := by
  simp only [establish] at *
  split at ok <;> simp_all [EndpointMap.lookup_insert]

/-- Orders are conservative bounds, clipped to implemented rows at a stop. -/
def rampClearOrder (caps : RwgCaps) (prior : Nat) (steady : Bool) : Nat :=
  if steady then min caps.maxRampOrder.val prior else 0

/-- Admit the required polynomial orders. A flat segment still has two
edges, but neither axis needs a derivative unit. -/
def RfChan.checkOrders (c : RfChan r) (freq amp : Nat) : Except String Unit :=
  if !c.ampRampCapable && amp != 0 then .error "amplitude ramps unsupported on this channel"
  else if max freq amp > c.caps.maxRampOrder.val then .error "tone exceeds RWG ramp capability"
  else .ok ()

theorem RfChan.orders_iff (c : RfChan r) (f a : Nat) :
    c.checkOrders f a = .ok () ↔
      (c.ampRampCapable ∨ a = 0) ∧ f ≤ c.caps.maxRampOrder.val ∧ a ≤ c.caps.maxRampOrder.val := by
  cases h : c.ampRampCapable <;> by_cases z : a = 0 <;> simp [checkOrders,h,z] <;> omega

def RfChan.checkControls (c : RfChan r) (fte ape : Word) :=
  c.checkOrders (derivativeOrder fte) (derivativeOrder ape)

/-- Reuse known-zero reload bits only on a settled axis. An unchanged
axis need not reload its base. A live derivative can never take this shortcut. -/
def axisReload (ctrl previous : Word) (order : Nat) (unchanged : Bool) : Word :=
  if unchanged && order == 0 then 0
  else if derivativeOrder ctrl == 0 && order == 0 then ctrl ||| (previous &&& 0xe0000000)
  else ctrl

/-- Control of one axis, given equality of the encoded base (including
phase for the frequency axis). Raw staging still clears actual row data. -/
def captureControl (caps : RwgCaps) (ctrl previous : Word) (order : Nat)
    (same reset : Bool) : Word :=
  let steady := derivativeOrder ctrl == 0
  let sparse := axisReload ctrl previous order (same && !reset && steady)
  stopDerivatives sparse (rampClearOrder caps order steady) ||| (if reset then 16 else 0)

/-- Base plus phase on the frequency axis, AP0 alone on the amplitude
axis. Unknown base, live derivatives and reset all veto reuse. -/
structure SbgAxis where
  base : Option (Word × BitVec 20) := none
  control : Word := 0
  order : Nat := 3
  deriving DecidableEq, Inhabited

/-- A live axis can leave higher rows armed until an explicit stop.
An ordinary static request clears the outstanding rows. -/
def SbgAxis.nextOrder (ctrl : Word) (old : Nat) :=
  if derivativeOrder ctrl == 0 then 0 else max old (derivativeOrder ctrl)

/-- A row without RLD0 cannot establish a new base. The target may be
unknown when an operand is computed in a register. -/
def SbgAxis.loaded (prior : SbgAxis) (target : Option (Word × BitVec 20)) (ctrl : Word) :=
  if ctrl.getLsbD 28 then target else prior.base

/-- Transfer the actual control. A moving axis cannot provide a stable
base. Raw staging can add live preloaded rows beyond the selected order. -/
def SbgAxis.record (prior : SbgAxis) (target : Option (Word × BitVec 20))
    (ctrl : Word) (preload := 0) : SbgAxis :=
  { base := if derivativeOrder ctrl == 0 then prior.loaded target ctrl else none
    control := ctrl
    order := max (nextOrder ctrl prior.order) preload }

theorem SbgAxis.no_reload (prior : SbgAxis) (target : Option (Word × BitVec 20))
    {ctrl : Word} (off : ctrl.getLsbD 28 = false) (preload : Nat) :
    (prior.record target ctrl preload).base =
      if derivativeOrder ctrl == 0 then prior.base else none := by
  simp only [record,loaded,off,Bool.false_eq_true,ite_false]

/-- An unknown register operand is never equal evidence, even against
another unknown. The resulting fact is pending until a physical commit.
A live axis cannot establish a steady encoded base. -/
def SbgAxis.step (prior : SbgAxis) (caps : RwgCaps) (target : Option (Word × BitVec 20))
    (ctrl : Word) (reset : Bool) : SbgAxis :=
  -- A register payload must issue its control. Reusing earlier reload
  -- bits cannot save a static word here and could select extra rows.
  let previous := target.elim 0 (fun _ => prior.control)
  let same := target.any (fun t => prior.base == some t)
  prior.record target (captureControl caps ctrl previous prior.order same reset)

def SbgAxis.resolve (prior : SbgAxis) (caps : RwgCaps) (target : Word × BitVec 20)
    (ctrl : Word) (reset : Bool) : Word :=
  (prior.step caps (some target) ctrl reset).control

def SbgAxis.join (a b : SbgAxis) : SbgAxis :=
  ⟨if a.base == b.base then a.base else none,a.control &&& b.control,max a.order b.order⟩

theorem SbgAxis.join_sound (a b : SbgAxis) :
    (∀ t, (a.join b).base = some t → a.base = some t ∧ b.base = some t) ∧
    a.order ≤ (a.join b).order ∧ b.order ≤ (a.join b).order ∧
    (∀ i, (a.join b).control.getLsbD i → a.control.getLsbD i ∧ b.control.getLsbD i) := by
  simp [join]
  grind

theorem SbgAxis.omission (prior : SbgAxis) (caps : RwgCaps) (target : Word × BitVec 20)
    (ctrl : Word) (reset : Bool) (full : ctrl.getLsbD 28 = true)
    (omitted : (prior.resolve caps target ctrl reset).getLsbD 28 = false) :
    prior.base = some target ∧ prior.order = 0 ∧ reset = false ∧ derivativeOrder ctrl = 0 := by
  simp only [resolve,step,record,Option.any_some,Option.elim_some,captureControl] at omitted
  simp only [axisReload, stopDerivatives] at omitted
  split at omitted
  all_goals split at omitted
  all_goals first | (simp_all; done) | (split at omitted <;> simp_all)

theorem SbgAxis.step_omission (prior : SbgAxis) (caps : RwgCaps)
    (target : Option (Word × BitVec 20)) (ctrl : Word) (reset : Bool)
    (full : ctrl.getLsbD 28 = true)
    (skip : (prior.step caps target ctrl reset).control.getLsbD 28 = false) :
    (∃ t, prior.base = some t ∧ target = some t) ∧ prior.order = 0 ∧
      reset = false ∧ derivativeOrder ctrl = 0 := by
  cases target with
  | some t =>
    obtain ⟨base,rest⟩ := prior.omission caps t ctrl reset full skip
    exact ⟨⟨t,base,rfl⟩,rest⟩
  | none =>
    have bad := SbgAxis.omission {prior with base := none, control := 0} caps (0,0) ctrl reset full skip
    cases bad.1

theorem SbgAxis.unknown_steady (prior : SbgAxis) (caps : RwgCaps) (zero : prior.order = 0) :
    (prior.step caps none (RwgControl.control 0) false).control = RwgControl.control 0 := by
  simp [step,record,captureControl,axisReload,zero,rampClearOrder,stopDerivatives]

theorem SbgAxis.repeat_static (prior : SbgAxis) (caps : RwgCaps) (target : Word × BitVec 20) :
    let next := prior.step caps (some target) (RwgControl.control 0) false
    next.resolve caps target (RwgControl.control 0) false = 0 := by
  let next := prior.step caps (some target) (RwgControl.control 0) false
  have steady : derivativeOrder next.control = 0 := by
    simp only [next,step,record,captureControl,axisReload,stopDerivatives,
      show derivativeOrder (RwgControl.control 0) = 0 by rfl]
    repeat' split
    all_goals simp [derivativeOrder,RwgControl.control]
  have base : next.base = some target := by
    change (if derivativeOrder next.control == 0 then
      prior.loaded (some target) next.control else none) = _
    rw [steady]
    simp only [beq_self_eq_true,ite_true,loaded]
    split
    · rfl
    · rename_i no
      exact (prior.omission caps target (RwgControl.control 0) false rfl (Bool.eq_false_iff.mpr no)).1
  have z : next.order = 0 := by
    change max (nextOrder next.control prior.order) 0 = 0
    simp [nextOrder,steady]
  change next.resolve _ _ _ _ = _
  simp [resolve,step,record,captureControl,axisReload,base,z,rampClearOrder,
    show derivativeOrder (RwgControl.control 0) = 0 by rfl,stopDerivatives]

/-- The actual static resolver, including unknown entry and rebind, loads
the base and every implemented derivative. No pre-existing word is trusted. -/
theorem SbgAxis.firstLoad (caps : RwgCaps) (target : Word × BitVec 20) (reset : Bool) :
    (({} : SbgAxis).resolve caps target (RwgControl.control 0) reset).extractLsb' 28 4 =
      BitVec.ofNat 4 (2^(caps.maxRampOrder.val+1)-1) := by
  obtain ⟨n,⟨k,h⟩⟩ := caps
  have disj : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases disj with h|h|h|h <;> subst k <;> cases reset <;> simp [resolve,step,record,captureControl,rampClearOrder,axisReload,derivativeOrder] <;> decide

def pdmValue (port : Fin 4) (on : Bool) : Word := if on then 0 else 1 <<< (4*port.val)

/-- State that can be retriggered by any sibling on a port. -/
structure SbgLatch where
  evolving : Bool
  reset : Bool
  deriving DecidableEq, Inhabited

def SbgLatch.ofMode (m : OutputMode) : SbgLatch := ⟨!m.constantAxes,m.phaseReset⟩

/-- A final flat sample already has the requested held coefficients.
All other polynomial stages are followed by a closing command. -/
def OutputMode.polynomial (axes : SegmentAxes) (lastSample : Bool) : OutputMode :=
  match lastSample, axes.freq, axes.amp with
  | true, .const f, .const a => .held ⟨f,a,axes.phase,false⟩
  | _, _, _ => .segment axes

theorem SbgLatch.flat (f a p) (last : Bool) :
    SbgLatch.ofMode (.polynomial ⟨.const f,.const a,p⟩ last) = ⟨false,false⟩ := by
  cases last <;> rfl

theorem OutputMode.polynomial_open (axes : SegmentAxes) :
    (polynomial axes false).segment? = some axes := by rfl

theorem OutputMode.sample_closed {axes : SegmentAxes} {t : StaticTone}
    (closed : (polynomial axes true).held? = some t) :
    axes.freq = .const t.freq ∧ axes.amp = .const t.amp ∧
    axes.phase = t.phase ∧ t.phaseReset = false := by
  simp only [polynomial] at closed
  split at closed <;> try contradiction
  cases closed
  exact ⟨by assumption,by assumption,rfl,rfl⟩



def SbgLatch.merge : Option SbgLatch → Option SbgLatch → Option SbgLatch
  | some x, some y => some ⟨x.evolving || y.evolving,x.reset || y.reset⟩
  | a,b => a <|> b

def SbgLatch.blocks (x : Option SbgLatch) := x.any fun l => l.evolving || l.reset

/-- A compiled sibling strobe may be reused only if the new entry
does not add a hazard that was absent at compilation. -/
def SbgLatch.covers (entry next : Option SbgLatch) :=
  (!blocks next || blocks entry) && (!next.any (·.evolving) || entry.any (·.evolving))

theorem SbgLatch.covers_blocks {entry next : Option SbgLatch} (h : covers entry next)
    (armed : blocks next) : blocks entry := by
  simpa [armed] using (Bool.and_eq_true_iff.mp h).1

theorem SbgLatch.merge_blocks (a b : Option SbgLatch) :
    blocks (merge a b) = (blocks a || blocks b) := by
  cases a <;> cases b <;> simp [merge,blocks] <;> grind

def SbgLatch.afterCall (armed : Bool) : Option SbgLatch :=
  if armed then some ⟨false,true⟩ else none

theorem SbgLatch.afterCall_blocks (armed : Bool) : blocks (afterCall armed) = armed := by
  cases armed <;> rfl

def SbgLatch.ofControls (fte ape : Word) : SbgLatch :=
  ⟨derivativeOrder fte != 0 || derivativeOrder ape != 0,fte.getLsbD 4⟩

structure SbgBuffer where
  active : Option SbgLatch := none
  staged : Option SbgLatch := none

def SbgBuffer.stage (w : SbgBuffer) (x : SbgLatch) : Except String SbgBuffer :=
  if w.staged.isSome then .error "overwritten uncommitted RWG stage"
  else .ok {w with staged := some x}

def SbgBuffer.capture (w : SbgBuffer) (authorized : Bool) : Except String SbgBuffer := do
  if let some next := w.staged then
    unless authorized do throw "premature PAR_UPD would latch uncommitted staged sibling SBG"
    return {active := some next}
  if SbgLatch.blocks w.active then
    throw "PAR_UPD would capture a live sibling SBG"
  return w

def SbgBuffer.pending (w : SbgBuffer) := w.staged.isSome || w.active.any (·.evolving)

theorem SbgBuffer.sibling_safe {entry next : Option SbgLatch}
    (h : SbgLatch.covers entry next) {u : SbgBuffer} (authorized : Bool)
    (ok : capture {active := entry} authorized = .ok u) :
    capture {active := next} authorized = .ok {active := next} := by
  simp [capture] at ok ⊢
  simp [SbgLatch.covers] at h
  rcases h.1 with no | bad
  · rw [no]; rfl
  · rw [bad] at ok; contradiction

theorem SbgBuffer.promoted (x : SbgLatch) (a : Option SbgLatch) :
    capture ⟨a,some x⟩ true = .ok {active := some x} := rfl

/-- The logical value and both encoded axes belong to one capture.
A branch may preserve a common encoded base without a common source value. -/
structure SbgFrame (α : Type) where
  tone : Option α := none
  axes : SbgAxis × SbgAxis := ({},{})
  deriving DecidableEq, Inhabited

def SbgFrame.join [DecidableEq α] (a b : SbgFrame α) : SbgFrame α :=
  ⟨if a.tone = b.tone then a.tone else none,
    a.axes.1.join b.axes.1, a.axes.2.join b.axes.2⟩

theorem SbgFrame.join_tone [DecidableEq α] {a b : SbgFrame α} {t}
    (keep : (a.join b).tone = some t) : a.tone = some t ∧ b.tone = some t := by
  simp [join] at keep
  grind

structure SbgShadow (r : Rig) where
  active : SbgFrame (RfChan r × OutputMode) := {}
  staged : Option (SbgFrame (RfChan r × OutputMode)) := none
  /-- When arms disagree on the tone, the port can still retrigger it. -/
  residual : Option SbgLatch := none
  /-- CALL can invalidate the carrier even when it leaves no armed latch. -/
  clobbered : Bool := false
  deriving DecidableEq, Inhabited

/-- Logical inheritance requires the producer's carrier, even when two
handles may legally write the same protected physical port. -/
def SbgShadow.read (s : SbgShadow r) (ch : RfChan r) : Option OutputMode := do
  let (owner,m) ← s.active.tone
  if owner = Source.carrierId ch then some m else none

theorem SbgShadow.read_iff {s : SbgShadow r} {ch : RfChan r} {m : OutputMode} :
    s.read ch = some m ↔ s.active.tone = some (Source.carrierId ch,m) := by
  cases h : s.active.tone with
  | none => simp [read,h]
  | some pair =>
    obtain ⟨owner,t⟩ := pair
    by_cases eq : owner = Source.carrierId ch <;> simp [read,h,eq]

def SbgShadow.latch (s : SbgShadow r) := s.active.tone.map (SbgLatch.ofMode ·.2) <|> s.residual

def SbgShadow.promote (s : SbgShadow r) : SbgShadow r :=
  match s.staged with
  | some f => {active := f}
  | none => s

theorem SbgShadow.promoted (s : SbgShadow r) (f : SbgFrame (RfChan r × OutputMode)) :
    ({s with staged := some f} : SbgShadow r).promote = {active := f} := rfl

/-- Known values and derivative bounds on both arms or a retry.
Latch safety also needs the exit keys, checked by latchInvariant. -/
def SbgShadow.covers (entry actual : SbgShadow r) :=
  let x := entry.active
  let y := actual.active
  (x.axes.1.base.isNone || x.axes.1.base == y.axes.1.base) &&
  (x.axes.2.base.isNone || x.axes.2.base == y.axes.2.base) &&
  (x.tone.isNone || x.tone == y.tone) &&
  y.axes.1.order ≤ x.axes.1.order && y.axes.2.order ≤ x.axes.2.order

/-- Indexed arms flush before joining. Only committed values can survive. -/
def SbgShadow.join (a b : SbgShadow r) : SbgShadow r :=
  let active := a.active.join b.active
  {active, residual := if active.tone.isSome then none else SbgLatch.merge a.latch b.latch
   clobbered := a.clobbered || b.clobbered}

theorem SbgShadow.join_blocks (a b : SbgShadow r) :
    SbgLatch.blocks (a.join b).latch = (SbgLatch.blocks a.latch || SbgLatch.blocks b.latch) := by
  by_cases eq : a.active.tone = b.active.tone
  · cases h : b.active.tone with
    | none => simpa [join,SbgFrame.join,latch,eq,h] using SbgLatch.merge_blocks a.residual b.residual
    | some m => simp [join,SbgFrame.join,latch,eq,h]
  · simpa [join,SbgFrame.join,latch,eq] using SbgLatch.merge_blocks a.latch b.latch

theorem SbgShadow.join_evolving (a b : SbgShadow r) :
    (a.join b).latch.any (·.evolving) =
      (a.latch.any (·.evolving) || b.latch.any (·.evolving)) := by
  have m (x y : Option SbgLatch) : (SbgLatch.merge x y).any (·.evolving) =
      (x.any (·.evolving) || y.any (·.evolving)) := by
    cases x <;> cases y <;> simp [SbgLatch.merge]
  by_cases eq : a.active.tone = b.active.tone
  · cases h : b.active.tone with
    | none => simpa [join,SbgFrame.join,latch,eq,h] using m a.residual b.residual
    | some v => simp [join,SbgFrame.join,latch,eq,h]
  · simpa [join,SbgFrame.join,latch,eq] using m a.latch b.latch

theorem SbgShadow.join_safe (a b : SbgShadow r) (authorized : Bool) {u : SbgBuffer}
    (ok : SbgBuffer.capture {active := (a.join b).latch} authorized = .ok u) :
    SbgBuffer.capture {active := a.latch} authorized = .ok {active := a.latch} ∧
    SbgBuffer.capture {active := b.latch} authorized = .ok {active := b.latch} := by
  constructor <;> refine SbgBuffer.sibling_safe ?_ authorized ok <;>
    simp [SbgLatch.covers,join_blocks,join_evolving] <;> grind

theorem SbgShadow.join_sound (a b : SbgShadow r) :
    (a.join b).covers a ∧ (a.join b).covers b ∧
    (a.join b).staged = none ∧
    (∀ i, (a.join b).active.axes.1.control.getLsbD i → a.active.axes.1.control.getLsbD i ∧ b.active.axes.1.control.getLsbD i) ∧
    (∀ i, (a.join b).active.axes.2.control.getLsbD i → a.active.axes.2.control.getLsbD i ∧ b.active.axes.2.control.getLsbD i) := by
  simp [join,covers,SbgFrame.join,SbgAxis.join]
  grind

theorem SbgShadow.covers_trans {x y z : SbgShadow r} (xy : x.covers y) (yz : y.covers z) :
    x.covers z := by
  simp [covers] at *
  grind

theorem SbgShadow.retry {entry exit : SbgShadow r} (steps : Nat → SbgShadow r)
    (start : entry.covers (steps 0)) (back : entry.covers exit)
    (body : ∀ n, entry.covers (steps n) → exit.covers (steps (n+1))) (n : Nat) :
    entry.covers (steps n) := by
  induction n with
  | zero => exact start
  | succ n ih => exact covers_trans back (body n ih)

/-- The first steady stage clears each axis up to its own prior order. -/
def SbgShadow.stageSpec (prior : SbgShadow r) (caps : RwgCaps) (spec : ToneSpec)
    (mode : OutputMode) : ToneSpec :=
  let clearF := rampClearOrder caps prior.active.axes.1.order mode.freq.steady
  let clearA := rampClearOrder caps prior.active.axes.2.order mode.amp.steady
  {spec with
    fte := stopDerivatives spec.fte clearF, ape := stopDerivatives spec.ape clearA
    ft1 := if clearF ≥ 1 then 0 else spec.ft1, ap1 := if clearA ≥ 1 then 0 else spec.ap1
    ft2 := if clearF ≥ 2 then 0 else spec.ft2, ap2 := if clearA ≥ 2 then 0 else spec.ap2
    ft3 := if clearF ≥ 3 then 0 else spec.ft3, ap3 := if clearA ≥ 3 then 0 else spec.ap3}

def AxisMode.start : AxisMode α → α
  | .const x | .evolving x _ => x

/-- Raw callers supply both words and an output mode. Check the bases
that will actually be used, including omitted loads on either axis. -/
def SbgShadow.agrees (s : SbgShadow r) (pass : Nat) (t : ToneSpec) (m : OutputMode) : Bool :=
  (m.freq.start.toFtw? pass).any fun ftw =>
    s.active.axes.1.loaded (some (t.ft0,t.pof)) t.fte == some (ftw,m.phase.toPof) &&
    s.active.axes.2.loaded (some (0,t.ap0)) t.ape == some (0,m.amp.start.toAp0)

theorem SbgShadow.cold_bases {r : Rig} {pass : Nat} {t : ToneSpec} {m : OutputMode}
    (ok : ({} : SbgShadow r).agrees pass t m) :
    t.fte.getLsbD 28 ∧ t.ape.getLsbD 28 := by
  cases f : t.fte.getLsbD 28 <;> cases a : t.ape.getLsbD 28 <;>
    cases h : m.freq.start.toFtw? pass <;>
    simp only [agrees,SbgAxis.loaded,h,f,a,Option.any_none,Option.any_some,
      Bool.false_eq_true,ite_false,ite_true] at ok ⊢ <;> simp_all

/-- A raw payload may contain nonzero rows above the selected order.
Keep outstanding rows on an evolving input even for conservative modes. -/
def SbgShadow.rawAxes (s : SbgShadow r) (t : ToneSpec) (m : OutputMode) :=
  let preload (old : Nat) (steady first second third : Bool) :=
    max (if steady then 0 else old) (if third then 3 else if second then 2 else if first then 1 else 0)
  let (f,a) := s.active.axes
  (f.record (some (t.ft0,t.pof)) t.fte
    (preload f.order m.freq.steady (t.ft1 != 0) (t.ft2 != 0) (t.ft3 != 0)),
   a.record (some (0,t.ap0)) t.ape
    (preload a.order m.amp.steady (t.ap1 != 0) (t.ap2 != 0) (t.ap3 != 0)))

def SbgShadow.stage (s : SbgShadow r) (ch : RfChan r) (spec : ToneSpec) (m : OutputMode) : SbgShadow r :=
  {s with staged := some ⟨some (Source.carrierId ch,m),s.rawAxes spec m⟩}

theorem SbgShadow.stage_active (s : SbgShadow r) (ch : RfChan r) (spec : ToneSpec) (m : OutputMode) :
    (s.stage ch spec m).active = s.active ∧ (s.stage ch spec m).latch = s.latch := ⟨rfl,rfl⟩

theorem SbgShadow.commit_orders (s : SbgShadow r) (ch : RfChan r) (spec : ToneSpec) (m : OutputMode) :
    let out := (s.stage ch spec m).promote
    out.staged = none ∧ out.active.tone = some (Source.carrierId ch,m) ∧
      out.active.axes = s.rawAxes spec m := by
  exact ⟨rfl,rfl,rfl⟩

namespace Servo

/-- Configuration facts only. The stop marker preserves the conservative
logical join after a gate stop. It says nothing about the held sample. -/
structure Bank where
  lane : RspLane := {}
  stopped : Bool := false
  deriving DecidableEq, Inhabited

def active (l : RspLane) := l.gate != 0

def Bank.store (b : Bank) (w : ServoWrite) : Bank :=
  let next := w.store b.lane
  let stopped := !active next &&
    ((w.addr == dgtCfgAddr && active b.lane) ||
      (b.stopped && !(w.addr == rfgInpAddr && next.route >>> 28 == 0)))
  ⟨next,stopped⟩

/-- Both a single bank and the whole route input are usable only on
agreement. No branch can donate an arbitrary value at a join. -/
def common [DecidableEq α] (a b : Option α) : Option α :=
  if a = b then a else none

theorem common_known [DecidableEq α] {a b : Option α} {v : α} :
    common a b = some v ↔ a = some v ∧ b = some v := by
  unfold common
  split <;> grind

abbrev Inputs := Option (Vector RspLane 2)

def sampling (lane : Option RspLane) : Except String Bool := do
  let some l := lane | throw "unknown servo state at control-flow join"
  return active l

def writes (lane : Option RspLane) (ch : Fin 2) (action : ServoAnchor)
    (setup : List DspSetting) : Except String (List ServoWrite) := do
  action.checkedWrites (← sampling lane) ch setup

/-- Route checking needs both banks in physical order. A CALL already
has ordered writes. A non-Servo row needs no route facts. -/
def issue (input : Inputs) (xs : List ServoWrite) : Except String Inputs := do
  if xs.isEmpty then return input
  let some lanes := input | throw "unknown servo state at control-flow join"
  return some (← applyServoWrites lanes xs)

def resolve (input : Inputs) (op : RspOp) : Except String Inputs := do
  let .servo ch action setup := op | return input
  issue input (← writes (input.map (·[ch])) ch action setup)

/-- CALL publication replays the provider's Servo writes rather than
invalidating those banks. Every declared Servo clobber must be covered. -/
def covered (i : BoardId r) (clobbers : List (WireEndpoint r)) (xs : List ServoWrite) : Bool :=
  clobbers.all fun
    | .servo j ch => j == i && xs.any (·.bank == ch)
    | _ => true

theorem covered_bank {i j : BoardId r} {ch : Fin 2} {clobbers : List (WireEndpoint r)}
    {xs : List ServoWrite} (ok : covered i clobbers xs)
    (h : WireEndpoint.servo j ch ∈ clobbers) : j = i ∧ ∃ w ∈ xs, w.bank = ch := by
  simpa using List.all_eq_true.mp ok (.servo j ch) h

end Servo

structure WireState (r : Rig) where
  servo : Option Servo.Bank := some {}
  sbg : SbgShadow r := {}
  (rfGate ttlState : Option Bool := none)
  pdmSource : Option (BitVec 3) := none
  deriving DecidableEq, Inhabited

/-- The provider must identify each possibly armed generator in its
physical effects. A CALL cannot own a different board's generator. -/
def SbgLatch.covered (i : BoardId r) (clobbers : List (WireEndpoint r))
    (lanes : List (Fin 128)) : Bool :=
  (clobbers.all fun
    | .generator j _ => i == j
    | _ => true) && lanes.all (fun lane => clobbers.contains (.generator i lane))

theorem SbgLatch.covered_lane {i : BoardId r} {xs lanes} (ok : covered i xs lanes)
    (mem : lane ∈ lanes) : WireEndpoint.generator i lane ∈ xs := by
  simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 lane mem

def SbgLatch.keys (i : BoardId r) (lanes : List (Fin 128)) :=
  lanes.map (fun j => (WireEndpoint.generator i j).physicalKey)

def WireState.invalidated (keys : List Nat) (key : Nat) : WireState r :=
  {servo := none, sbg := {residual := SbgLatch.afterCall (keys.contains key), clobbered := true}}

theorem WireState.invalidated_lane (i : BoardId r) (lanes : List (Fin 128)) (j : Fin 128) :
    (invalidated (r := r) (SbgLatch.keys i lanes) (WireEndpoint.generator i j).physicalKey).sbg.latch =
      SbgLatch.afterCall (lanes.contains j) := by
  have eq (k : Fin 128) : (WireEndpoint.generator i k).physicalKey =
      (WireEndpoint.generator i j).physicalKey ↔ k = j :=
    ⟨fun h => (WireEndpoint.generator.inj (WireEndpoint.key_injective h)).2, by rintro rfl; rfl⟩
  suffices h : (SbgLatch.keys i lanes).contains (WireEndpoint.generator i j).physicalKey =
      lanes.contains j by exact congrArg SbgLatch.afterCall h
  simp [SbgLatch.keys,eq]

def WireState.pdmOpen (s : WireState r) : Option Bool := s.pdmSource.map (· == 0)

abbrev RigShadow (r : Rig) := EndpointMap r (WireState r)

def SbgShadow.unused (s : SbgShadow r) : Bool :=
  !s.clobbered && s.latch.isNone && s.staged.isNone

theorem SbgShadow.join_unused {a b : SbgShadow r} (left : a.staged = none)
    (right : b.staged = none) (cold : (a.join b).unused) : a.unused ∧ b.unused := by
  simp [unused, left, right] at cold ⊢
  obtain ⟨⟨ok, gone⟩,_⟩ := cold
  simp [join] at ok
  simp [join, SbgFrame.join, latch] at gone
  have both : SbgLatch.merge a.latch b.latch = none := by simpa [latch] using gone.2 gone.1
  cases ha : a.latch <;> cases hb : b.latch <;> simp_all [SbgLatch.merge]

/-- A retry must preserve every cold omission, including lanes first
written near the end of the body or by just one alternative. -/
def RigShadow.keepsUnused (s : RigShadow r) (uses : RfUses r) : Bool :=
  uses.unused.toList.all fun (e,_) => ((s.lookup e).getD {}).sbg.unused

theorem RigShadow.unused_exit {s : RigShadow r} {u : RfUses r}
    (ok : s.keepsUnused u) (mem : (e,()) ∈ u.unused.toList) :
    ((s.lookup e).getD {}).sbg.unused := List.all_eq_true.mp ok _ mem

def WireState.storeServo (w : WireState r) (x : ServoWrite) : WireState r :=
  {w with servo := w.servo.map (·.store x)}

/-- Iterate the exit keys too. A first write inside the retry can arm
a latch on a lane that had no record in the original entry. -/
def RigShadow.latchInvariant (s t : RigShadow r) : Bool :=
  t.toList.all fun (e,w) =>
    SbgLatch.covers ((s.lookup e).getD {}).sbg.latch w.sbg.latch

theorem RigShadow.retry_sibling {s t : RigShadow r} (h : s.latchInvariant t)
    (mem : (e,w) ∈ t.toList) (armed : SbgLatch.blocks w.sbg.latch) :
    SbgLatch.blocks ((s.lookup e).getD {}).sbg.latch := by
  have ok := List.all_eq_true.mp h (e,w) mem
  exact SbgLatch.covers_blocks ok armed

def RigShadow.servoLane (s : RigShadow r) (i : BoardId r) (ch : Fin 2) : Option RspLane :=
  ((s.lookup (.servo i ch)).getD {}).servo.map (·.lane)

def RigShadow.servoInputs (s : RigShadow r) (i : BoardId r) : Servo.Inputs := do
  return #v[← s.servoLane i 0, ← s.servoLane i 1]

/-- The same lowered body must be safe at every retry entry. Compare
each bank independently, including a default omitted from the map. -/
def RigShadow.servoInvariant (s t : RigShadow r) : Bool :=
  decide (∀ i : BoardId r, ∀ ch : Fin 2, s.servoLane i ch = t.servoLane i ch)

theorem RigShadow.retry_lane {s t : RigShadow r} (h : s.servoInvariant t)
    (i : BoardId r) (ch : Fin 2) : s.servoLane i ch = t.servoLane i ch :=
  of_decide_eq_true h i ch

/-- Successful servo writes replay the provider configuration in order. -/
inductive ServoSteps (i : BoardId r) : RigShadow r → List ServoWrite → RigShadow r → Prop where
  | nil (sh) : ServoSteps i sh [] sh
  | step {sh : RigShadow r} {x : ServoWrite} {xs finish} (w : WireState r)
      (read : w = (sh.lookup (.servo i x.bank)).getD {})
      (ready : w.servo.isSome)
      (rest : ServoSteps i (sh.insert (.servo i x.bank) (w.storeServo x)) xs finish) :
      ServoSteps i sh (x::xs) finish

/-- Compare a projected logical CALL exit with successful ordered
route validation on the same entry and writes. The conclusion is
about configuration, excluding samples and physical latch data. -/
theorem ServoSteps.agrees {i : BoardId r} {s t : RigShadow r} {xs : List ServoWrite}
    {a b : Vector RspLane 2} (steps : ServoSteps i s xs t) (ch : Fin 2)
    (entry : s.servoLane i ch = some a[ch])
    (valid : applyServoWrites a xs = .ok b) :
    t.servoLane i ch = some b[ch] := by
  rw [applyServoWrites_lane valid ch]
  clear valid
  generalize a[ch] = l at entry ⊢
  induction steps generalizing l with
  | nil => exact entry
  | @step sh x xs finish w read ready rest ih =>
    rw [List.foldl_cons]
    apply ih
    unfold RigShadow.servoLane at *
    by_cases same : x.bank = ch
    · subst ch
      rw [← read] at entry
      simp only [EndpointMap.lookup_insert,Option.getD_some, ↓reduceIte]
      simp [WireState.storeServo,Option.map_map,Function.comp_def,Servo.Bank.store]
      cases h : w.servo <;> simp_all
    · have ne : (WireEndpoint.servo i x.bank).physicalKey ≠ (WireEndpoint.servo i ch).physicalKey := by
        intro eq
        cases WireEndpoint.key_injective (x := .servo i x.bank) (y := .servo i ch) eq
        contradiction
      rw [EndpointMap.lookup_insert_ne _ _ _ _ ne,ite_eq_right same]
      exact entry

def RigShadow.written (shadow : RigShadow r) (boards : List (BoardId r)) (i : BoardId r) : Word :=
  if boards.contains i then 0x7777 else
  (List.finRange 4).foldl (fun mask p =>
    if shadow.contains (.rwgPdm i p) then mask ||| Source.portMask p else mask) 0

def RigShadow.pdmBits (shadow : RigShadow rig) (i : BoardId rig) : Word × Word := Id.run do
  let mut word : Word := 0x1111
  let mut unknown : Word := 0
  for p in List.finRange 4 do
    if let some w := shadow.lookup (.rwgPdm i p) then
      let mask := Source.portMask p
      if let some src := w.pdmSource then
        word := (word &&& ~~~mask) ||| (src.zeroExtend 32 <<< (4*p.val))
      else unknown := unknown ||| mask
  return (word, unknown)

/-- Compare the complete selector on a board already written at entry.
For caller-owned ports check the read-before-write requirements from
both logical accesses and resolved issue order. -/
def RigShadow.retryPdm (entry finish : RigShadow r) (before after : List (BoardId r))
    (uses : RfUses r) :=
  before.all (fun i => entry.pdmBits i == finish.pdmBits i) &&
  uses.gates.all fun (i,n) =>
    let bits := finish.pdmBits i
    n.accepts (finish.written after i) bits.1 bits.2

theorem RigShadow.retry_established {entry finish : RigShadow r} {before after uses}
    (h : entry.retryPdm finish before after uses) (mem : i ∈ before) :
    entry.pdmBits i = finish.pdmBits i :=
  eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 i mem)

theorem RigShadow.retry_input {entry finish : RigShadow r} {before after uses}
    (h : entry.retryPdm finish before after uses) (mem : (i,n) ∈ uses.gates) :
    n.accepts (finish.written after i) (finish.pdmBits i).1 (finish.pdmBits i).2 :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 (i,n) mem

end CatSeq
