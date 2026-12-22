import Conversion.CatSeqToRTMQ.Device.CaptureRole
import CatSeq.Analysis.Transport
import Conversion.CatSeqToRTMQ.Device.Resolution
import Conversion.CatSeqToRTMQ.Device.WidthCall
import CatSeq.Analysis.StateTransfer
import Conversion.CatSeqToRTMQ.Schedule.RF
import Conversion.CatSeqToRTMQ.Device.Ordinary
import RTMQ.Analysis.Projection
import Scheduling.Timeline

/-! Board projection of a rigid source block. Calibrate issues and merge
coincident writes across the domain. No instruction budget has been selected. -/
namespace CatSeq.Source
open RTMQ.IR RTMQ.Spec Template

variable {s : Schema} {r : Rig}

/-- Both direct board projection and whole-island preparation must reject
effects that have no template delivery contract. -/
private def unsupported (op : UserOp r Γ) : String :=
  match op with
  | .word .. => "template has no local register frame"
  | .invoke q site =>
    match Transport.selectFixed .template q site with
    | .ok impossible => nomatch impossible
    | .error e => e
  | .compound .. => "template requires a device entry contract"

private def ticks (n : Nat) : Time s := .fixed ⟨n⟩

/-- The source path has already been subtracted from the desired time. -/
def localIssue (desired : Time s) (board : BoardDescriptor) (channel : Nat) : Time s :=
  (TimedOp.project board channel desired .commit ()).symbolic

theorem localIssue_sound (t origin : Time s) (lead : Duration) (board : BoardDescriptor)
    (channel : Nat) (b : Binding s) :
    ((origin + localIssue (t - Time.fixed lead) board channel).eval b).cycles +
      board.trigSkew + board.outputDelay channel =
      (origin.eval b).cycles + (t.eval b).cycles - lead.cycles := by
  simp only [localIssue, TimedOp.symbolic, TimedOp.project, Time.eval_add, Time.eval_sub, Time.eval_fixed]
  change _ + ((t.eval b).cycles - lead.cycles - (board.issueDelay channel : Int)) + _ + _ = _
  simp [BoardDescriptor.issueDelay]
  omega

inductive CallEdge (r : Rig) (s : Schema) where
  | enter (site : Nat) (contract : Syscall.WidthCall r s)
  | leave (site : Nat)

structure ProjectedWrite (r : Rig) (s : Schema) (k : BoardKind) where
  private mk ::
  timed : TimedOp (Time s) (BoardOp k)
  captures : List (Capture s) := []
  parked : BitVec 4 := 0
  pdmMask : Word := 0
  call : Option (CallEdge r s) := none

def ProjectedWrite.desired (w : ProjectedWrite r s k) := w.timed.desired
def ProjectedWrite.issue (w : ProjectedWrite r s k) := w.timed.symbolic

/-- Per-board facts at a coherent cut. No elapsed time is inherited.
Keep encoded controls as well as physical values for sparse reloads. -/
structure BoardCarry (r : Rig) (s : Schema) where
  wiring : Wiring r := {}
  facts : Facts r {schema := s} := {}
  lanes : Std.TreeMap (Fin 128) (Capture s) := {}
  physical : Device.State := {}

/-- Symbolic calibration requires a frequency. Never invert a raw tuning word. -/
def Tone.physical : Carrier Γ → Except String (Tone Γ)
  | ⟨.physical f,a,p,r⟩ => .ok ⟨f,a,p,r⟩
  | ⟨.encoded _,_,_,_⟩ => .error "encoded tuning words require a CALL"

/-- A template consumes the resolved source facts. A held value needs
one carrier. A linear segment needs both endpoints and its duration. -/
def Facts.captureInput (c : RfChan r) (before after : Facts r {schema := s})
    (action : ToneOp (Expr {schema := s})) : Except String (ToneState (Carrier {schema := s})
      (Carrier {schema := s} × Carrier {schema := s} × Expr {schema := s} .duration)) := do
  let key := WireEndpoint.generator c.board c.sbg
  match action with
  | .ramp _ dt =>
    if before.lookup (.rwgPdm c.board c.port) matches some (.gate false) then
      throw "ramp requires an open RF port"
    let some (_,x) := Fact.held? (before.lookup key) | throw "ramp needs a known steady entry"
    let some (_,y) := Fact.segment? (after.lookup key) | throw "inconsistent ramp handle"
    return .segment (x,y,dt)
  | .set .. | .update _ | .finish | .stop .. =>
    let some (_,target) := Fact.held? (after.lookup key) | match action with
      | .finish | .stop .. => throw "stop without an open segment"
      | _ => throw "RF patch needs a known steady entry"
    return .held target
  | _ => throw "unsupported symbolic device operation"

def owner : UserEvent r {schema := s} → Option (BoardId r)
  | .widthCall p .. => some p.board
  | .device op => some op.board
  | _ => none

/-- The source state transition of an observable write, independently of
the board representation and its scheduling. -/
def Advances (before : Facts r {schema := s}) (op : Op r (Expr {schema := s}))
    (after : Facts r {schema := s}) := op.transfer before = (after,true)

namespace BoardSelection

abbrev DeviceOp (r : Rig) (s : Schema) := Op r (Expr {schema := s})
abbrev Input (r : Rig) (s : Schema) := (UserEvent r {schema := s} × Time s) × Nat
abbrev Write (i : BoardId r) (s : Schema) := ProjectedWrite r s r.boards[i].kind

structure State (r : Rig) (s : Schema) where
  carry : BoardCarry r s
  touched : EndpointMap r (Time s) := {}

def parking (entry : BoardCarry r s) (x : State r s) (c : RfChan r) : Park :=
  let key := WireEndpoint.generator c.board c.sbg
  let port := WireEndpoint.rwgPdm c.board c.port
  let closed := entry.facts.lookup port matches some (.gate false)
  let zero := (Fact.held? (entry.facts.lookup key)).any fun (_,t) => t.parkable
  ⟨!x.touched.contains key && !x.touched.contains port,closed,zero⟩

/-- An established alias change invalidates both the source fact and
the encoded lane. No other edit can cause this pre-transfer reset. -/
def establish (entry : BoardCarry r s) (x : State r s) (op : DeviceOp r s) :
    BoardCarry r s × BitVec 4 :=
  match op with
  | .rf c (.set ..) =>
    let (wiring,rebound) := x.carry.wiring.establish c (parking entry x c)
    if rebound then
      ({x.carry with
        wiring, facts := x.carry.facts.invalidate [.generator c.board c.sbg]
        lanes := x.carry.lanes.erase c.sbg},1 <<< c.port.val)
    else (x.carry,0)
  | _ => (x.carry,0)

def claim (w : Wiring r) (latest : EndpointMap r (Time s)) (t : Time s)
    (op : DeviceOp r s) : Except String (EndpointHistory r (Time s)) := do
  let (claims,touched) ← RfClaims.visit {wiring := w} latest .family t op
  if op.access.rf.any (·.safety != .muteOnStop) then
    throw "protected RF operation requires a resident port entry contract"
  return ⟨claims.wiring,touched⟩

theorem claim_unprotected {w latest t next} {op : DeviceOp r s}
    (ok : claim w latest t op = .ok next) :
    op.access.rf.any (·.safety != .muteOnStop) = false := by
  by_cases h : op.access.rf.any (·.safety != .muteOnStop)
  · simp [claim,h,bind,Except.bind] at ok
    split at ok <;> contradiction
  · exact Bool.eq_false_iff.mpr h

def drive (i : BoardId r) (t : Time s) (access : Access r)
    (op : BoardOp r.boards[i].kind) : Write i s :=
  {timed := TimedOp.project r.boards[i] access.channel (t - Time.fixed access.pathDelay) .commit op}

theorem drive_calibrated (i : BoardId r) (t : Time s) (access : Access r)
    (op : BoardOp r.boards[i].kind) (b : Binding s) :
    ((drive i t access op).issue.eval b).cycles + r.boards[i].trigSkew +
      r.boards[i].outputDelay access.channel + access.pathDelay.cycles = (t.eval b).cycles := by
  simp only [drive,ProjectedWrite.issue,TimedOp.symbolic,TimedOp.project,Time.eval_sub,Time.eval_fixed]
  change (t.eval b).cycles - access.pathDelay.cycles -
    (r.boards[i].issueDelay access.channel : Int) + _ + _ + _ = _
  simp [BoardDescriptor.issueDelay]
  omega

def gate (i : BoardId r) (t : Time s) (c : RfChan r) (h : c.board = i)
    (on : Bool) (kind : GateEntry) : Write i s :=
  let k : r.boards[i].kind = .rwg c.caps := h ▸ c.kindEq
  let payload := cast (congrArg BoardOp k.symm) (RwgOp.pdmWrite (pdmValue c.port on))
  {drive i t (Op.rf (V := Expr {schema := s}) c (.gate on kind)).access payload with
    pdmMask := portMask c.port}

def capture (c : RfChan r) (before after : Facts r {schema := s})
    (action : ToneOp (Expr {schema := s})) : Except String (Capture s) := do
  match ← Facts.captureInput c before after action with
  | .segment (x,y,dt) => compileLinear c (← x.physical) (← y.physical) dt
  | .held t => compileTone c (← t.physical)

def sparse (before : BoardCarry r s) (c : RfChan r) (cap : Capture s) :=
  (before.lanes[c.sbg]?).elim cap (cap.after ·)

theorem sparse_none {before : BoardCarry r s} {c : RfChan r} (cap : Capture s)
    (empty : before.lanes[c.sbg]? = none) : sparse before c cap = cap := by
  simp [sparse,empty]

theorem sparse_some {before : BoardCarry r s} {c : RfChan r} {prev : Capture s} (cap : Capture s)
    (known : before.lanes[c.sbg]? = some prev) : sparse before c cap = cap.after prev := by
  simp [sparse,known]

theorem sparse_first {before : BoardCarry r s} {c : RfChan r} {cap : Capture s}
    {target : Tone {schema := s}} (empty : before.lanes[c.sbg]? = none)
    (ok : compileTone c target = .ok cap) :
    let first := sparse before c cap
    let mask := BitVec.ofNat 4 (2^(c.caps.maxRampOrder.val+1)-1)
    first.reloadF = none ∧ first.reloadA = none ∧
      first.fte.extractLsb' 28 4 = mask ∧ first.ape.extractLsb' 28 4 = mask := by
  rw [sparse_none _ empty]
  unfold compileTone at ok
  obtain ⟨_,_,h⟩ := Block.bind_ok ok
  obtain ⟨_,_,h⟩ := Block.bind_ok h
  obtain ⟨_,_,h⟩ := Block.bind_ok h
  simp only at h
  split at h <;> try contradiction
  cases h
  have first := SbgAxis.firstLoad c.caps (0,0) false
  refine ⟨rfl,rfl,?_,first⟩
  cases target.reset <;> simp [BitVec.extractLsb'_or] <;> exact first

/-- Connect the previously selected controls to both stop decisions
at the same binding. Each implication is local to its own axis. -/
theorem sparse_stop {before : BoardCarry r s} {c : RfChan r} {prev : Capture s}
    (cap : Capture s) (known : before.lanes[c.sbg]? = some prev)
    (freq : cap.frequency = none) (amp : cap.amplitude = none)
    (supported : 0 < cap.caps.maxRampOrder.val) (b : Binding s) :
    let now := sparse before c cap
    (0 < (prev.freqState.eval b).order →
      ∃ ctl, now.reloadF = some ctl ∧ (ctl.eval b).getLsbD 29 = true) ∧
    (0 < (prev.ampState.eval b).order →
      ∃ ctl, now.reloadA = some ctl ∧ (ctl.eval b).getLsbD 29 = true) := by
  rw [sparse_some _ known]
  simp only [Capture.after,Capture.reloadF,Capture.reloadA,Option.map_some,freq,amp]
  constructor <;> intro live <;> refine ⟨_,rfl,?_⟩ <;>
    exact Capture.stop_live _ _ _ _ _ live supported

theorem establish_rebind {entry : BoardCarry r s} {x : State r s} {op : DeviceOp r s}
    {before : BoardCarry r s} {parked : BitVec 4}
    (pre : establish entry x op = (before,parked)) (rebound : parked ≠ 0) :
    ∃ c f a p reset, op = .rf c (.set f a p reset) ∧
      (parking entry x c).first ∧ (parking entry x c).closed ∧ (parking entry x c).zero ∧
      before.wiring.lookup (.generator c.board c.sbg) =
        some (EndpointCalibration.rf c c.idleTone false) ∧
      before.facts = x.carry.facts.invalidate [.generator c.board c.sbg] ∧
      before.lanes = x.carry.lanes.erase c.sbg ∧
      parked = 1 <<< c.port.val ∧ ∀ cap, sparse before c cap = cap := by
  cases op <;> try (cases pre; contradiction)
  rename_i c action
  cases action <;> try (cases pre; contradiction)
  simp only [establish] at pre
  split at pre
  · rename_i h
    obtain ⟨first,closed,zero,key⟩ := Wiring.rebind_safe h
    cases pre
    refine ⟨_,_,_,_,_,rfl,first,closed,zero,key,rfl,rfl,rfl,?_⟩
    intro cap
    apply sparse_none
    simp
  · cases pre; contradiction

def commit (i : BoardId r) (t : Time s) (c : RfChan r) (h : c.board = i)
    (action : ToneOp (Expr {schema := s})) (cap : Capture s) (parked : BitVec 4) : Write i s :=
  let k : r.boards[i].kind = .rwg c.caps := h ▸ c.kindEq
  let op : BoardOp r.boards[i].kind := k.symm ▸ RwgOp.rwgCommit (1 <<< c.port.val) 0 0 0
  {drive i t (Op.rf c action).access op with captures := [cap],parked}

/-- Exactly one output for a kept device command. Omission carries its
own transfer evidence. No other command or board may justify it. -/
inductive Emission (i : BoardId r) (t : Time s) (before : BoardCarry r s) (parked : BitVec 4) :
    DeviceOp r s → List (Write i s) → Std.TreeMap (Fin 128) (Capture s) → Prop where
  | omitted (dropped : (op.transfer before.facts).2 = false) : Emission i t before parked op [] before.lanes
  | port (h : c.board = i) (on : Bool) (kind : GateEntry) :
      Emission i t before parked (.rf c (.gate on kind)) [gate i t c h on kind] before.lanes
  | tone (h : c.board = i) (action : ToneOp (Expr {schema := s}))
      (keep : ((Op.rf c action).transfer before.facts).2 = true)
      (compiled : capture c before.facts ((Op.rf c action).transfer before.facts).1 action = .ok cap) :
      Emission i t before parked (.rf c action) [commit i t c h action (sparse before c cap) parked]
        (before.lanes.insert c.sbg (sparse before c cap))
  | ordinary (op : DeviceOp r s) (h : op.board = i) {e : Ordinary r op.board}
      (compiled : op.projectOrdinary (fun v => match v with | .lit x => some x | _ => none) = .ok e) :
      Emission i t before parked op [drive i t e.access (h ▸ e.payload)] before.lanes

theorem Emission.silent {i : BoardId r} {t : Time s} {before : BoardCarry r s}
    {op : DeviceOp r s} (h : Emission i t before parked op [] lanes) :
    (op.transfer before.facts).2 = false ∧ lanes = before.lanes := by
  cases h with
  | omitted dropped => exact ⟨dropped,rfl⟩

theorem Emission.ttl {i : BoardId r} {t : Time s} {before : BoardCarry r s}
    {writes : List (Write i s)} {ch : TtlOut r} {level : Bool}
    (h : Emission i t before parked (.ttl ch (.lit level)) writes lanes) :
    ∃ eq : ch.pin.board = i, writes =
      [drive i t (Op.ttl (V := Expr {schema := s}) ch (.lit level)).access (eq ▸ ch.pin.write level)] := by
  cases h with
  | omitted dropped => contradiction
  | ordinary _ owner compiled =>
    change Except.ok (ε := String) (α := Ordinary r ch.pin.board)
      ⟨(Op.ttl (V := Expr {schema := s}) ch (.lit level)).access,ch.pin.write level,
        .level ch.endpoint level⟩ = _ at compiled
    cases compiled
    exact ⟨owner,rfl⟩

theorem Emission.pdm {i : BoardId r} {t : Time s} {before : BoardCarry r s}
    {writes : List (Write i s)} {ch : RfChan r} (h : Emission i t before parked (.rf ch (.gate on kind)) writes lanes) :
    ∃ eq : ch.board = i, writes = [gate i t ch eq on kind] ∧ lanes = before.lanes := by
  cases h with
  | omitted dropped => contradiction
  | port owner => exact ⟨owner,rfl,rfl⟩
  | tone _ _ compiled => contradiction
  | ordinary _ _ compiled => contradiction

def emit (i : BoardId r) (t : Time s) (before : BoardCarry r s) (parked : BitVec 4)
    (op : DeviceOp r s) (owner : op.board = i)
    (result : Facts r {schema := s} × Bool) (eq : result = op.transfer before.facts) :
    Except String {p : List (Write i s) × Std.TreeMap (Fin 128) (Capture s) //
      Emission i t before parked op p.1 p.2} :=
  match op,owner with
  | .rf c (.gate on kind), h => do
    unless c.safety == .muteOnStop do throw "protected RF gate requires a resident port entry contract"
    if kind == .closed && before.facts.lookup (.rwgPdm c.board c.port) matches some (.gate true) then
      throw "PDM pulse requires a closed port"
    return ⟨([gate i t c h on kind],before.lanes),.port h on kind⟩
  | .rf c action,h => do
    if keep : result.2 then
      match ok : capture c before.facts result.1 action with
      | .error e => throw e
      | .ok cap =>
        let now := sparse before c cap
        return ⟨([commit i t c h action now parked],before.lanes.insert c.sbg now),.tone h action (eq ▸ keep) (eq ▸ ok)⟩
    else return ⟨([],before.lanes),.omitted (op := .rf c action) (by simpa [eq] using keep)⟩
  | ordinary,h => do
    match ok : ordinary.projectOrdinary (fun v => match v with | .lit x => some x | _ => none) with
    | .error e => throw e
    | .ok e => return ⟨([drive i t e.access (h ▸ e.payload)],before.lanes),.ordinary ordinary h ok⟩

def edges (i : BoardId r) (p : MasterPulse r) (h : p.board = i)
    (site : Nat) (start : Time s) (c : Syscall.WidthCall r s) : List (Write i s) :=
  let kind : r.boards[i].kind = .master := h ▸ p.master
  let edge (tick : Time s) (value : Word) (tag : CallEdge r s) : Write i s :=
    let op := cast (congrArg BoardOp kind.symm) (MasterOp.ttlWrite p.mask value)
    {timed := TimedOp.project r.boards[i] p.pin.val tick (.call site) op, call := some tag}
  [edge start p.mask (.enter site c),edge c.finish 0 (.leave site)]

def advance (state : State r s) (facts : Facts r {schema := s})
    (next : EndpointHistory r (Time s)) (lanes : Std.TreeMap (Fin 128) (Capture s)) : State r s :=
  ⟨{state.carry with wiring := next.wiring, facts, lanes},next.latest⟩

inductive Step (i : BoardId r) (entry : BoardCarry r s) (state : State r s)
    (rest : List (Input r s)) :
    Input r s → State r s → List (Write i s) → Prop where
  | away (other : owner e ≠ some i) (plain : ∀ op d u, e ≠ .external op d u) :
      Step i entry state rest ((e,t),site) state []
  | call (h : p.board = i)
      (claimed : (EndpointHistory.mk state.carry.wiring state.touched).visit .family t
          {wires := [.output p.board p.pin.val]} = .ok w)
      (bound : Syscall.WidthCall.ofTime p domain width t reentry = .ok c) :
      Step i entry state rest ((.widthCall p domain width reentry,t),site)
        ⟨{state.carry with wiring := w.wiring},w.latest.insert (.output p.board p.pin.val) c.finish⟩ (edges i p h site t c)
  | device (op : DeviceOp r s) (h : op.board = i)
      (pre : establish entry state op = (before,parked))
      (ok : claim before.wiring state.touched t op = .ok w)
      (result : Emission i t before parked op writes lanes ∨
        (op.transfer before.facts).2 = true ∧ CaptureRole.Forwarded .family op (op.transfer before.facts).1 t (rest.map Prod.fst) ∧
        parked = 0 ∧ writes = [] ∧ lanes = before.lanes) :
      Step i entry state rest ((.device op,t),site) (advance state (op.transfer before.facts).1 w lanes) writes

/-- An empty contribution is either a forwarded ramp base witnessed
in the actual suffix or an unchanged, steady patch
on the incoming physical generator. In particular a rebind cannot elide. -/
theorem Step.silent {i : BoardId r} {entry : BoardCarry r s} {state next : State r s}
    {op : DeviceOp r s} {t : Time s} {site : Nat}
    (mine : op.board = i) (step : Step i entry state rest ((.device op,t),site) next []) :
    CaptureRole.Forwarded .family op next.carry.facts t (rest.map Prod.fst) ∨
    (op.transfer state.carry.facts).2 = false ∧ next.carry.facts = state.carry.facts ∧
      next.carry.lanes = state.carry.lanes := by
  cases step with
  | away other _ => exact False.elim (other (congrArg some mine))
  | device op _ pre _ result =>
    rcases result with result|⟨_,role,_⟩
    case inr => exact .inl role
    obtain ⟨dropped,lanes⟩ := result.silent
    obtain ⟨c,p,x,rfl,_,same,_⟩ := Op.omitted dropped
    change (state.carry,0) = _ at pre
    cases pre
    exact .inr ⟨dropped,same,lanes⟩

theorem Step.pdm {i : BoardId r} {entry : BoardCarry r s} {state next : State r s}
    {site : Nat} {t : Time s} {ch : RfChan r} {on : Bool} {kind : GateEntry}
    {writes : List (Write i s)} (mine : ch.board = i)
    (step : Step i entry state rest ((.device (.rf ch (.gate on kind)),t),site) next writes) :
    (∃ w, writes = [w] ∧ w.pdmMask = portMask ch.port ∧
      cast (congrArg BoardOp (show r.boards[i].kind = .rwg ch.caps from mine ▸ ch.kindEq))
        w.timed.payload = RwgOp.pdmWrite (pdmValue ch.port on) ∧
      ∀ b : Binding s, (w.issue.eval b).cycles + r.boards[i].trigSkew +
        r.boards[i].outputDelay ch.port.val + ch.pdmDelay.cycles = (t.eval b).cycles) ∧
    next.carry.facts.lookup (.rwgPdm ch.board ch.port) = some (.gate on) ∧
    next.carry.lanes = state.carry.lanes := by
  subst i
  cases step with
  | away other _ => exact False.elim (other rfl)
  | device _ _ pre _ result =>
    change (state.carry,0) = _ at pre
    cases pre
    have result := result.resolve_right fun h => by obtain ⟨_,⟨_,eq,_⟩,_⟩ := h; contradiction
    obtain ⟨_,rfl,lanes⟩ := result.pdm
    refine ⟨⟨_,rfl,rfl,?_,?_⟩,?_,?_⟩
    · change cast (congrArg BoardOp ch.kindEq) (cast (congrArg BoardOp ch.kindEq.symm)
        (RwgOp.pdmWrite (pdmValue ch.port on))) = _
      have back {α β : Type} (e : α = β) (v : β) : cast e (cast e.symm v) = v := by cases e; rfl
      exact back (congrArg BoardOp ch.kindEq) _
    · intro b
      exact drive_calibrated ch.board t
        (Op.rf (V := Expr {schema := s}) ch (.gate on kind)).access
        (cast (congrArg BoardOp ch.kindEq.symm) (RwgOp.pdmWrite (pdmValue ch.port on))) b
    · let key := WireEndpoint.rwgPdm ch.board ch.port
      exact EndpointMap.lookup_insert (state.carry.facts.invalidate [key]) key (.gate on)
    · exact lanes

private def selectOne (i : BoardId r) (entry : BoardCarry r s) (state : State r s)
    (e : UserEvent r {schema := s}) (t : Time s) (site : Nat) (rest : List (Input r s)) :
    Except String {p : State r s × List (Write i s) // Step i entry state rest ((e,t),site) p.1 p.2} :=
  match e with
  | .widthCall p domain width reentry => do
    if h : p.board = i then
      match claimed : (EndpointHistory.mk state.carry.wiring state.touched).visit .family t
          {wires := [.output p.board p.pin.val]} with
      | .error e => throw e
      | .ok w =>
        match bound : Syscall.WidthCall.ofTime p domain width t reentry with
        | .error e => throw e
        | .ok c =>
          return ⟨(⟨{state.carry with wiring := w.wiring},w.latest.insert (.output p.board p.pin.val) c.finish⟩,edges i p h site t c),
            .call h claimed bound⟩
    else return ⟨(state,[]),.away (by simp [owner,h]) (by simp)⟩
  | .device op => do
    if h : op.board = i then
      let prep := establish entry state op
      let before := prep.1
      let parked := prep.2
      match ok : claim before.wiring state.touched t op with
      | .error e => throw e
      | .ok w =>
        let transferred := op.transfer before.facts
        if keep : transferred.2 && op.access.tone.isSome then
          let role ← CaptureRole.forward .family op transferred.1 t (rest.map Prod.fst)
          if hr : role.val = true then
            if hp : parked = 0 then
              return ⟨(advance state transferred.1 w before.lanes,[]),
                .device op h rfl ok (.inr ⟨(Bool.and_eq_true_iff.mp keep).1,role.property hr,hp,rfl,rfl⟩)⟩
            else throw "a parked rebind requires a physical capture"
        let result ← emit i t before parked op h transferred rfl
        return ⟨(advance state transferred.1 w result.val.2,result.val.1),
          .device op h (by rfl) ok (.inl result.property)⟩
    else return ⟨(state,[]),.away (by simp [owner,h]) (by simp)⟩
  | .external op .. => throw (unsupported op)
  | .memory .. | .receive .. | .publish .. | .arm .. | .sync ..
  | .loadDA8 .. | .commitDA8 .. | .stamp .. | .branch .. | .selectStart ..
  | .dynamicBranch .. | .loopStart .. | .loopEnd | .halt | .alternate | .join =>
    .ok ⟨(state,[]),.away (by simp [owner]) (by simp)⟩

inductive Run (i : BoardId r) (entry : BoardCarry r s) :
    State r s → List (Input r s) → State r s → List (Write i s) → Prop where
  | done : Run i entry state [] state []
  | next (one : Step i entry state es e mid here) (rest : Run i entry mid es exit later) :
      Run i entry state (e::es) exit (here ++ later)

def selectAll (entry : BoardCarry r s) (i : BoardId r) (events : List (Input r s)) :
    Except String {p : List (Write i s) × State r s //
      Run i entry ⟨entry,{}⟩ events p.2 p.1} :=
  go ⟨entry,{}⟩ events [] (fun _ _ h => h)
where
  go (state : State r s) (todo : List (Input r s)) (out : List (Write i s))
      (pre : ∀ last later, Run i entry state todo last later →
        Run i entry ⟨entry,{}⟩ events last (out.reverse ++ later)) :
      Except String {p : List (Write i s) × State r s //
        Run i entry ⟨entry,{}⟩ events p.2 p.1} :=
    match todo with
    | [] => .ok ⟨(out.reverse,state),by simpa using pre state [] .done⟩
    | ((e,t),n) :: tail => do
      let step ← selectOne i entry state e t n tail
      go step.val.1 tail (step.val.2.reverse ++ out) (by
        intro last later h
        simpa using pre last _ (.next step.property h))

end BoardSelection

private def boardWrites (entry : BoardCarry r s) (i : BoardId r) (t : UserTrace r {schema := s} (Time s)) :
    Except String (List (BoardSelection.Write i s) × BoardCarry r s) := do
  let selection ← BoardSelection.selectAll entry i t.events.zipIdx
  unless selection.val.2.carry.facts.closed do throw "unstopped RWG ramp"
  return (selection.val.1,selection.val.2.carry)

theorem selected {entry : BoardCarry r s} {i : BoardId r} {t : UserTrace r {schema := s} (Time s)}
    {raw : List (BoardSelection.Write i s)} {logical : BoardCarry r s}
    (ok : boardWrites entry i t = .ok (raw,logical)) :
    ∃ touched, BoardSelection.Run i entry ⟨entry,{}⟩ t.events.zipIdx ⟨logical,touched⟩ raw := by
  unfold boardWrites at ok
  obtain ⟨⟨⟨xs,last⟩,run⟩,_,eq⟩ := Block.bind_ok ok
  split at eq <;> try contradiction
  cases eq
  exact ⟨last.touched,run⟩

def toRow (w : ProjectedWrite r s k) : Device.Row (Time s) (ProjectedWrite r s k) k :=
  { timed := w.timed.withPayload (.peripheral w.timed.payload)
    attachments := [w], present := by simp, pdmMask := w.pdmMask, parked := w.parked
    stages := w.captures.map fun x => (x.lane,⟨x.frequency.isSome || x.amplitude.isSome,x.reset⟩)
    authorized := fun idx => w.captures.any (·.lane == idx) }

/-- The actual Master payload selected for one pin has exactly
the single-pin latch semantics, on arbitrary incoming words. -/
theorem master_write (i : BoardId r) (kind : r.boards[i].kind = .master)
    (pin bit : Fin 32) (level : Bool) (old : Word) :
    let op : MasterOp := cast (congrArg BoardOp kind) ((TtlPin.master i kind pin).write level)
    ∃ m v, op = .ttlWrite m v ∧ m[bit] = decide (bit = pin) ∧ (bit = pin → v[bit] = level) ∧
      (masked old m v)[bit] = (if bit = pin then level else old[bit]) := by
  have restore (k : BoardKind) (h : k = .master) (x : MasterOp) :
      cast (congrArg BoardOp h) (h.symm ▸ x : BoardOp k) = x := by cases h; rfl
  let m : Word := 1 <<< pin.val
  have eq : cast (congrArg BoardOp kind) ((TtlPin.master i kind pin).write level) =
      MasterOp.ttlWrite (m ||| 0) (if level then m ||| 0 else 0) :=
    restore _ kind _
  have test : (m ||| 0)[bit.val] = decide (bit = pin) := by
    simp
    change (BitVec.ofNat 32 (1 <<< pin.val)).getLsbD bit.val = _
    rw [BitVec.getLsbD_ofNat]
    apply Bool.eq_iff_iff.mpr
    simp [bit.isLt,Fin.ext_iff,Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  refine ⟨_,_,eq,test,?_,?_⟩
  · intro same
    cases level <;> simp_all
  rw [Device.latch_bit]
  simp at test
  cases level <;> simp [test] <;> split <;> simp_all

def physicalClock (s : Schema) : Device.Clock (Time s) :=
  ⟨fun tick d => tick - ticks d, (·.lower.cycles), Time.before⟩

private def collect (rows : List (Device.Row (Time s) (ProjectedWrite r s k) k)) :
    Except String (List (ProjectedWrite r s k)) :=
  rows.mapM fun row => do
    let .peripheral op := row.timed.payload | throw "unexpected isolated call"
    let w := row.attachments.head row.present
    return {w with
      timed := row.timed.withPayload op, captures := row.attachments.flatMap (·.captures)
      pdmMask := row.pdmMask, parked := row.parked}

/-- Collection preserves the resolved payload, order, and calibrated
issue of each group, including all staged lanes and edited port bits. -/
def Collected (rows : List (Device.Row (Time s) (ProjectedWrite r s k) k))
    (groups : List (ProjectedWrite r s k)) : Prop :=
  groups.map (fun w => ((toRow w).timed,w.captures,w.pdmMask,w.parked,w.call)) =
    rows.map (fun x => (x.timed,x.attachments.flatMap (·.captures),x.pdmMask,x.parked,
      (x.attachments.head x.present).call))

private theorem collect_sound {rows : List (Device.Row (Time s) (ProjectedWrite r s k) k)}
    {groups} (ok : collect rows = .ok groups) : Collected rows groups := by
  unfold collect at ok
  unfold Collected
  induction rows generalizing groups with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨g,hg,rest⟩ := Block.bind_ok ok
    obtain ⟨gs,hgs,eq⟩ := Block.bind_ok rest
    cases eq
    simp only [List.map_cons,ih hgs,List.cons.injEq,and_true]
    split at hg <;> try contradiction
    rename_i op eq
    cases hg
    simp [toRow,TimedOp.withPayload,← eq]

def projectBoard (i : BoardId r) (t : UserTrace r {schema := s} (Time s))
    (entry : BoardCarry r s) :
    Except String (List (ProjectedWrite r s r.boards[i].kind) × BoardCarry r s) := do
  let (writes,exit) ← boardWrites entry i t
  let result ← Device.resolve i (physicalClock s) entry.physical (writes.map toRow)
  let groups ← collect result.rows
  return (groups,{exit with physical := result.exit})

/-- Every raw attachment reaches its calibrated issue, including when
several writes share a strobe. The permutation preserves multiplicity.
The ordered state history and closed exit refer to the same groups. -/
def BoardProjection (i : BoardId r) (t : UserTrace r {schema := s} (Time s))
    (entry : BoardCarry r s) (groups : List (ProjectedWrite r s r.boards[i].kind))
    (exit : BoardCarry r s) : Prop :=
  ∃ (raw : List (ProjectedWrite r s r.boards[i].kind)) (logical : BoardCarry r s)
    (a : Device.Resolved i (physicalClock s) (fun _ => false)
      entry.physical (raw.map toRow)),
    (∃ touched, BoardSelection.Run i entry ⟨entry,{}⟩ t.events.zipIdx ⟨logical,touched⟩ raw) ∧
    boardWrites entry i t = .ok (raw,logical) ∧
    Device.resolve i (physicalClock s) entry.physical (raw.map toRow) = .ok a ∧
    Collected a.rows groups ∧ collect a.rows = .ok groups ∧ exit = {logical with physical := a.exit} ∧
    ∀ b : Binding s,
      a.rows.Pairwise (fun x y =>
        ((x.tick (physicalClock s)).eval b).cycles ≤ ((y.tick (physicalClock s)).eval b).cycles) ∧
      (a.rows.flatMap (Device.Row.effects (physicalClock s) fun tick => (tick.eval b).cycles)).Perm
        (raw.map fun w => ((w.timed.bind b).issue,w))

theorem projectBoard_sound {i : BoardId r} {t : UserTrace r {schema := s} (Time s)}
    {entry exit : BoardCarry r s} {groups}
    (ok : projectBoard i t entry = .ok (groups,exit)) : BoardProjection i t entry groups exit := by
  unfold projectBoard at ok
  obtain ⟨⟨raw,logical⟩,hw,h⟩ := Block.bind_ok ok
  obtain ⟨a,ha,h⟩ := Block.bind_ok h
  obtain ⟨g,hg,h⟩ := Block.bind_ok h
  change Except.ok (ε := String) (g,{logical with physical := a.exit}) = _ at h
  cases h
  refine ⟨raw,logical,a,selected hw,hw,ha,collect_sound hg,hg,rfl,?_⟩
  intro b
  refine ⟨a.nondecreasing (fun tick => (tick.eval b).cycles)
    (fun _ _ le => Time.before_sound le b),?_⟩
  refine (a.preserves (fun tick => (tick.eval b).cycles) ?_).trans ?_
  · intro x y xy yx
    exact Int.le_antisymm (Time.before_sound xy b) (Time.before_sound yx b)
  · suffices ∀ xs : List (ProjectedWrite r s r.boards[i].kind),
        ((xs.map toRow).flatMap (Device.Row.effects (physicalClock s) fun tick => (tick.eval b).cycles))
          = xs.map (fun w => ((w.timed.bind b).issue,w)) by rw [this]
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.flatMap_cons,ih,TimedOp.bind_issue]
      rfl

/-- A logical capture includes the symbolic axes, their reload choices
and the lane. Preserve the whole record at its calibrated issue. -/
def ProjectedWrite.laneTrace (b : Binding s) (j : Fin 128) (w : ProjectedWrite r s k) :=
  (w.captures.filter (·.lane == j)).map ((w.issue.eval b).cycles,·)

theorem Collected.laneTrace {rows : List (Device.Row (Time s) (ProjectedWrite r s k) k)}
    {groups} (ok : Collected rows groups) (b : Binding s) (j : Fin 128) :
    groups.flatMap (ProjectedWrite.laneTrace b j) =
      rows.flatMap (Device.Row.observe (physicalClock s) (fun t => (t.eval b).cycles)
        (fun w => w.captures.filter (·.lane == j))) := by
  unfold Collected at ok
  have eq := congrArg (fun xs => xs.flatMap fun x =>
    (x.2.1.filter (·.lane == j)).map ((x.1.symbolic.eval b).cycles,·)) ok
  simp only [List.flatMap_map,List.filter_flatMap] at eq
  exact eq

/-- A board projection preserves each strictly dated lane in source
order, even when arbitrary other lanes join its commits. The premise
is per lane and per binding. No global strict order is required. -/
theorem BoardProjection.laneTrace {i : BoardId r} {t : UserTrace r {schema := s} (Time s)}
    {entry exit : BoardCarry r s} {groups} (ok : BoardProjection i t entry groups exit) :
    ∃ raw logical, boardWrites entry i t = .ok (raw,logical) ∧
      ∀ (b : Binding s) (j : Fin 128),
        (raw.flatMap (ProjectedWrite.laneTrace b j)).Pairwise (fun x y => x.1 < y.1) →
        groups.flatMap (ProjectedWrite.laneTrace b j) = raw.flatMap (ProjectedWrite.laneTrace b j) := by
  obtain ⟨raw,logical,a,_,hw,_,collected,_⟩ := ok
  refine ⟨raw,logical,hw,?_⟩
  intro b j strict
  have source : (raw.map toRow).flatMap (Device.Row.observe (physicalClock s) (fun t => (t.eval b).cycles)
      (fun w => w.captures.filter (·.lane == j))) = raw.flatMap (ProjectedWrite.laneTrace b j) := by
    simp only [List.flatMap_map,Device.Row.observe,toRow,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  rw [collected.laneTrace b j,← source]
  apply a.selected _ (fun _ _ h => Time.before_sound h b)
  rw [source]
  exact strict

/-- Observe the full payload of an output group at one Master pin.
No attachment or logical shadow is consulted. -/
def pinEdit (b : Binding s) (bit : Fin 32) {k : BoardKind} (h : k = .master)
    (w : TimedOp (Time s) (IslandOp k)) : List (Int × Bool) :=
  match (cast (congrArg IslandOp h) w.payload : IslandOp .master) with
  | .peripheral (.ttlWrite m v) =>
    if m[bit] then [((w.symbolic.eval b).cycles,v[bit])] else []
  | _ => []

def pinHistory (b : Binding s) (bit : Fin 32) {k : BoardKind} (h : k = .master)
    (x : ProjectedWrite r s k) := pinEdit b bit h (toRow x).timed

theorem BoardSelection.Step.master {i : BoardId r} (kind : r.boards[i].kind = .master)
    {entry : BoardCarry r s} {state next : State r s} {site : Nat}
    {t : Time s} {level idle : Bool} {lead : Duration} {pin : Fin 32} {writes : List (Write i s)}
    (step : Step i entry state rest
      ((.edge ⟨.master i kind pin,idle,lead⟩ level,t),site) next writes)
    (b : Binding s) (bit : Fin 32) :
    writes.flatMap (pinHistory b bit kind) =
      if bit = pin then [((t.eval b).cycles - lead.cycles - r.boards[i].issueDelay pin.val,level)]
      else [] := by
  cases step with
  | away other _ => exact False.elim (other rfl)
  | device _ _ _ _ emitted =>
    have emitted := emitted.resolve_right fun h => by obtain ⟨_,⟨_,eq,_⟩,_⟩ := h; contradiction
    obtain ⟨_,rfl⟩ := emitted.ttl
    obtain ⟨m,v,eq,mask,value,_⟩ := master_write i kind pin bit level 0
    have lift (k : BoardKind) (h : k = .master) (op : BoardOp k) :
        cast (congrArg IslandOp h) (IslandOp.peripheral op) =
          IslandOp.peripheral (k := .master) (cast (congrArg BoardOp h) op) := by cases h; rfl
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,pinHistory,pinEdit,
      toRow,drive,TimedOp.withPayload,TimedOp.project]
    erw [lift _ kind ((TtlPin.master i kind pin).write level),eq]
    by_cases same : bit = pin
    · subst bit
      simp only [mask,value rfl,↓reduceIte,decide_true,TimedOp.symbolic,
        Time.eval_sub,Time.eval_fixed]
      rfl
    · simp [mask,same]

theorem Collected.master {k : BoardKind} (h : k = .master)
    {rows : List (Device.Row (Time s) (ProjectedWrite r s k) k)}
    {groups} (ok : Collected rows groups) (b : Binding s) (bit : Fin 32) :
    groups.flatMap (pinHistory b bit h) =
      (rows.map (fun x => x.timed)).flatMap (pinEdit b bit h) := by
  have eq := congrArg (List.map Prod.fst) ok
  simp only [List.map_map,Function.comp_def] at eq
  rw [← eq,List.flatMap_map]
  rfl

private def Distinct (x : Device.Row (Time s) (ProjectedWrite r s k) k) : Prop :=
  let lanes := (x.attachments.flatMap (·.captures)).map (·.lane)
  lanes = x.stages.map Prod.fst ∧ lanes.Nodup

private theorem rawDistinct {i : BoardId r} {entry : BoardCarry r s} {xs x y ws}
    (run : BoardSelection.Run i entry x xs y ws) :
    ∀ a ∈ ws, Distinct (toRow a) := by
  induction run with
  | done => simp
  | next one _ ih =>
    intro a ha
    rcases List.mem_append.mp ha with here|later
    · cases one with
      | away => contradiction
      | call => simp [BoardSelection.edges] at here; rcases here with rfl|rfl <;> constructor <;> simp [toRow]
      | device _ _ _ _ em =>
        have em := em.resolve_right fun h => by rw [h.2.2.2.1] at here; contradiction
        cases em <;> simp only [List.mem_singleton,List.not_mem_nil] at here
        all_goals first | contradiction | (subst a; constructor <;> simp [toRow,BoardSelection.gate,BoardSelection.drive,BoardSelection.commit])
    · exact ih _ later

private theorem together {i : BoardId r} {a b z : Device.Row (Time s) (ProjectedWrite r s k) k}
    (join : Device.Joined i (physicalClock s) a b z)
    (one : Distinct a) (two : Distinct b) : Distinct z := by
  unfold Distinct at *
  cases join with
  | commit _ _ _ _ _ _ distinct =>
    simp only [Device.combine,List.flatMap_append,List.map_append,one.1,two.1]
    refine ⟨trivial,List.pairwise_append.mpr ⟨one.1 ▸ one.2,two.1 ▸ two.2,?_⟩⟩
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    intro same
    have bad : a.stages.any (fun v => b.stages.any (·.1 == v.1)) = true :=
      List.any_eq_true.mpr ⟨p,hp,List.any_eq_true.mpr ⟨q,hq,beq_iff_eq.mpr same.symm⟩⟩
    rw [distinct] at bad
    contradiction

private theorem groupingDistinct {i : BoardId r}
    {xs ys : List (Device.Row (Time s) (ProjectedWrite r s k) k)}
    (g : Device.Grouping i (physicalClock s) xs ys) (clean : ∀ a ∈ xs, Distinct a) :
    ∀ a ∈ ys, Distinct a := by
  induction g with
  | start p => exact fun a h => clean _ (p.mem_iff.mp h)
  | join l r _ joined ih =>
    simp only [List.mem_append,List.mem_cons,or_imp,forall_and,forall_eq] at *
    exact ⟨ih.1,together joined ih.2.1 ih.2.2.1,ih.2.2.2⟩

private theorem historyDistinct {entry exit : Device.State} {protect}
    {xs ys : List (Device.Row (Time s) (ProjectedWrite r s k) k)}
    (h : Device.History protect entry xs exit ys) (clean : ∀ a ∈ xs, Distinct a) :
    ∀ a ∈ ys, Distinct a := by
  induction h with
  | done => simp
  | next _ _ ih =>
    simp only [List.mem_cons,or_imp,forall_and,forall_eq] at clean ⊢
    exact ⟨clean.1,ih clean.2⟩

/-- The Host capture table uses (deadline, lane) as its key. Even when
several RF writes share one strobe, no attachment shadows another. -/
theorem BoardProjection.distinct {i : BoardId r} {t : UserTrace r {schema := s} (Time s)}
    {entry exit : BoardCarry r s} {groups} (p : BoardProjection i t entry groups exit)
    (w) (hw : w ∈ groups) : (w.captures.map (·.lane)).Nodup := by
  obtain ⟨raw,logical,a,⟨touched,run⟩,_,_,collected,_⟩ := p
  obtain ⟨grouped,_,h⟩ := a.history
  have clean := historyDistinct h (groupingDistinct grouped.property (by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact rawDistinct run _ hv))
  unfold Collected at collected
  obtain ⟨row,hit,eq⟩ := List.mem_map.mp (collected ▸ List.mem_map_of_mem
    (f := fun w => ((toRow w).timed,w.captures,w.pdmMask,w.parked,w.call)) hw)
  simp only [Prod.mk.injEq] at eq
  rw [← eq.2.1]
  exact (clean row hit).2

theorem BoardSelection.Run.unused {i : BoardId r} {entry : BoardCarry r s} {xs x y ws}
    (run : Run i entry x xs y ws)
    (skip : ∀ e ∈ xs, owner e.1.1 ≠ some i) : ws = [] ∧ y = x := by
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | next one _ ih =>
    have first := skip _ (.head _)
    obtain ⟨rfl,rfl⟩ := ih (fun e mem => skip e (.tail _ mem))
    cases one with
    | away => exact ⟨rfl,rfl⟩
    | device _ h _ _ _ | call h _ _ => exact (first (congrArg some h)).elim

theorem BoardProjection.unused {i : BoardId r} {t : UserTrace r {schema := s} (Time s)}
    {entry exit : BoardCarry r s} {groups} (p : BoardProjection i t entry groups exit)
    (skip : ∀ e ∈ t.events, owner e.1 ≠ some i) : groups = [] := by
  obtain ⟨raw,_,a,⟨_,run⟩,_,_,collected,_,_,history⟩ := p
  obtain ⟨rfl,_⟩ := run.unused (fun e mem => skip _ (List.fst_mem_of_mem_zipIdx mem))
  have h := (history s.lowerBinding).2
  replace h := List.perm_nil.mp h
  have nil : a.rows = [] := by
    cases eq : a.rows with
    | nil => rfl
    | cons row rest =>
      rw [eq,List.flatMap_cons,List.append_eq_nil_iff] at h
      exact (row.present (List.map_eq_nil_iff.mp h.1)).elim
  unfold Collected at collected
  rw [nil,List.map_nil] at collected
  exact List.map_eq_nil_iff.mp collected

theorem BoardProjection.master {i : BoardId r} {t : UserTrace r {schema := s} (Time s)}
    {entry exit : BoardCarry r s} {groups} (p : BoardProjection i t entry groups exit)
    (h : r.boards[i].kind = .master) (b : Binding s) (bit : Fin 32) :
    ∃ raw last, BoardSelection.Run i entry ⟨entry,{}⟩ t.events.zipIdx last raw ∧
      (groups.flatMap (pinHistory b bit h)).Perm (raw.flatMap (pinHistory b bit h)) := by
  obtain ⟨raw,logical,a,⟨touched,run⟩,_,_,collected,_⟩ := p
  refine ⟨raw,⟨logical,touched⟩,run,?_⟩
  rw [collected.master h b bit]
  suffices ∀ (k : BoardKind) (eq : k = .master) (xs : List (ProjectedWrite r s k))
      (res : Device.Resolved i (physicalClock s) (fun _ => false) entry.physical (xs.map toRow)),
      ((res.rows.map (fun x => x.timed)).flatMap (pinEdit b bit eq)).Perm (xs.flatMap (pinHistory b bit eq)) from this _ h raw a
  intro k eq xs res
  subst k
  have faithful : Device.Faithful (physicalClock s) (fun t => (t.eval b).cycles) :=
    fun _ _ le ge => Int.le_antisymm (Time.before_sound le b) (Time.before_sound ge b)
  have per := res.masterGroups.1.masterPins _ faithful bit
  rw [List.flatMap_map] at per ⊢
  exact per

/-- The groups exposed by projectBoard carry the entire ordered RWG
stream, including inherited bits. The same grouping determines the exit. -/
inductive RwgDelivery (i : BoardId r) (entry : Device.State) (exit : Word) :
    (k : BoardKind) → List (ProjectedWrite r s k) → List (ProjectedWrite r s k) → Prop where
  | delivered {raw groups : List (ProjectedWrite r s (.rwg caps))}
      (grouping : Device.Grouping i (physicalClock s) (raw.map toRow) grouped)
      (payload : Collected (Device.stream entry.pdm grouped) groups)
      (final : exit = grouped.foldl Device.pdmAfter entry.pdm)
      (ordered : ∀ b : Binding s, groups.Pairwise fun x y =>
        (x.issue.eval b).cycles ≤ (y.issue.eval b).cycles) :
      RwgDelivery i entry exit (.rwg caps) raw groups

theorem BoardProjection.pdm {i : BoardId r} {t : UserTrace r {schema := s} (Time s)}
    {entry exit : BoardCarry r s} {groups} (p : BoardProjection i t entry groups exit)
    (kind : r.boards[i].kind = .rwg caps) :
    ∃ raw last, BoardSelection.Run i entry ⟨entry,{}⟩ t.events.zipIdx last raw ∧
      RwgDelivery i entry.physical exit.physical.pdm r.boards[i].kind raw groups := by
  obtain ⟨raw,logical,a,⟨touched,run⟩,_,_,collected,_,rfl,_⟩ := p
  refine ⟨raw,⟨logical,touched⟩,run,?_⟩
  suffices ∀ (k : BoardKind), k = .rwg caps →
      ∀ xs ys : List (ProjectedWrite r s k),
      ∀ res : Device.Resolved i (physicalClock s) (fun _ => false) entry.physical (xs.map toRow),
      Collected res.rows ys → RwgDelivery i entry.physical res.exit.pdm k xs ys from
    this _ kind raw groups a collected
  intro k eq xs ys res delivered
  subst k
  obtain ⟨grouped,joined,stream,final,_⟩ := res.pdmStream
  refine .delivered joined (stream ▸ delivered) final ?_
  intro b
  have ordered := res.nondecreasing (fun t => (t.eval b).cycles) (fun _ _ h => Time.before_sound h b)
  have eq := congrArg (List.map Prod.fst) delivered
  simp only [List.map_map,Function.comp_def] at eq
  let le (x y : TimedOp (Time s) (IslandOp (.rwg caps))) :=
    (x.symbolic.eval b).cycles ≤ (y.symbolic.eval b).cycles
  have h : (res.rows.map (·.timed)).Pairwise le := List.pairwise_map.mpr ordered
  rw [← eq] at h
  have result := List.pairwise_map.mp h
  exact result

/-- Pre-roll only budgets path delays. Board selection admits the logical
accesses even for consumers that request projection without placement. -/
def rollStep (shifts : List (Time s)) (site : UserEvent r {schema := s} × Time s) :
    Except String (List (Time s)) := do
  let (e,cursor) := site
  if e matches .stamp .. then return shifts
  if e matches .widthCall .. then return shifts
  if let .external op .. := e then throw (unsupported op)
  let .device op := e | throw "conditional template needs a CALL contract"
  let due := cursor - Time.fixed op.access.pathDelay
  return (ticks 0 - due) :: shifts

def preRoll (t : UserTrace r {schema := s} (Time s)) : Except String (Time s) := do
  let shifts ← t.events.foldlM rollStep []
  Time.maximum "pre-roll" (ticks 0) shifts

end CatSeq.Source
