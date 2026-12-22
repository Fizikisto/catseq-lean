import CatSeq.Dialect.Func.Callable
import CatSeq.Analysis.Timing
import CatSeq.Analysis.Transport.Width

namespace CatSeq.Source
open RTMQ.IR Template

/-- Logical time on returning paths, separate from machine occupancy.
A bound describes cursor movement, never a bound on dispatch latency. -/
inductive SpanTime
  | fixed (ticks : Nat)
  | bounded (ticks : Nat)
  | dynamic
  deriving DecidableEq

structure ControlSummary where
  time : SpanTime := .fixed 0
  canReturn : Bool := true
  mayBlock : Bool := false
  deriving DecidableEq

/-- Register arguments never add shot-time fields. In particular, zero
lower bound implies exact zero even in a parameterized returning body. -/
theorem Time.arguments_exact {ps : Parameters} (x : Time (arguments ps).schema) :
    x.lower = x.upper := by
  unfold Template.Time.lower Template.Time.upper
  congr 2
  funext i
  exact Fin.elim0 i

theorem Time.eval_of_bounds_eq (t : Time s) (h : t.lower = t.upper) (b : Binding s) :
    (t.eval b).cycles = t.lower.cycles := by
  obtain ⟨lo,hi⟩ := t.eval_bounds b
  rw [← h] at hi
  exact Int.le_antisymm hi lo

/-- Analyze one structured source scope against an effect contract.
Both the entry summary and a proposed periodic realization use this clock. -/
def Block.structuredClock (block : Block r Γ E) (effect : E → Except String Unit)
    (returning : Bool) (origin now : Time Γ.schema) :=
  block.analyze (.structured effect returning) origin now

/-- Entry contracts consume the source clock. An exact returned duration
never includes the cost of reaching the machine continuation. -/
def Block.controlSummary (effect : E → Except String Unit)
    (block : Block r Γ E) (returning := false) : Except String ControlSummary := do
  let c ← block.structuredClock effect returning (.fixed 0) (.fixed 0)
  let time := match c.flow.precision with
    | .exact =>
      if c.cursor.lower = c.cursor.upper then SpanTime.fixed c.cursor.lower.cycles.toNat
      else .bounded c.cursor.upper.cycles.toNat
    | .bounded => .bounded c.cursor.upper.cycles.toNat
    | .dynamic => .dynamic
  return ⟨time,c.flow.canReturn,c.flow.mayBlock⟩

/-- A fixed summary agrees with the structured cursor at every binding.
The nonnegative premise accounts for conversion to a natural tick count. -/
theorem Block.controlSummary_fixed {p : Block r Γ E} {clock : Block.Clock r Γ E}
    (analyzed : p.analyze (.structured effect returning) (.fixed 0) (.fixed 0) = .ok clock)
    (summary : p.controlSummary effect returning = .ok ⟨.fixed n,canReturn,mayBlock⟩)
    (nonnegative : 0 ≤ clock.cursor.lower.cycles) (b : Binding Γ.schema) :
    (clock.cursor.eval b).cycles = n := by
  unfold controlSummary structuredClock at summary
  rw [analyzed] at summary
  cases h : clock.flow.precision <;>
    simp [Bind.bind, Except.bind, Pure.pure, Except.pure, h] at summary
  split at summary
  · rename_i eq
    simp at summary
    rw [Time.eval_of_bounds_eq _ eq, ← summary.1, Int.toNat_of_nonneg nonnegative]
  · simp at summary

theorem Block.controlSummary_forks {p : Block r Γ E}
    (ok : p.controlSummary effect returning = .ok summary) : p.ForksCompatible := by
  unfold controlSummary structuredClock at ok
  cases h : p.analyze (.structured effect returning) (.fixed 0) (.fixed 0) with
  | error => simp [h, Bind.bind, Except.bind] at ok
  | ok => exact analyze_forks h

/-- Source duration of a local CALL. The machine budget and peripheral
    releases are checked separately after conversion. -/
def ControlSummary.fixedReturn : ControlSummary → Except String Nat
  | ⟨.fixed n, true, false⟩ => .ok n
  | _ => throw "local CALL requires fixed nonblocking return"

theorem ControlSummary.fixedReturn_iff (s : ControlSummary) (n : Nat) :
    s.fixedReturn = .ok n ↔ s = ⟨.fixed n, true, false⟩ := by
  rcases s with ⟨t,x,y⟩
  cases t <;> cases x <;> cases y <;> simp [fixedReturn, throw]

/-- An incoming transfer must meet the successor's clock, or can finish
before an undated exit. A cut itself starts a new epoch in conversion. -/
inductive ExitDemand where
  | deadline | drain
  deriving DecidableEq

/-- Backwards propagation. Transparent prefixes inherit the entire suffix
obligation, including through empty stages and zero-trip loops. -/
def Block.requires : Block r Γ E → ExitDemand → ExitDemand
  | .seq a b, k => a.requires (b.requires k)
  | .stage _ a, k | .located _ a, k => a.requires k
  | .loop (.counted 0) .., k | .emit (.stamp _), k => k
  | .wait t, k => if t.lower == 0 && t.upper == 0 then k else .deadline
  | .select .., _ | .emit (.sync _), _ | .emit (.arm _), _ | .emit .halt, _ => .drain
  | .par a b, k => if a.requires k == .deadline then .deadline else b.requires k
  | _, _ => .deadline

theorem Block.requires_assoc (a b c : Block r Γ E) (k) :
    ((a.seq b).seq c).requires k = (a.seq (b.seq c)).requires k := rfl

theorem Block.parallel_requires (a b : Block r Γ E) (k) :
    (a.par b).requires k = .drain ↔ a.requires k = .drain ∧ b.requires k = .drain := by
  simp [requires]
  cases a.requires k <;> simp

theorem Block.before_cut (cut : EventSource r) (rest : Block r Γ E) (k) :
    (seq (.emit (.sync cut)) rest).requires k = .drain := rfl

theorem Block.strict_before_cut {Γ : Scope} {E : Type} (dt : Time Γ.schema) (cut : EventSource r)
    (positive : dt.lower ≠ 0) (k) :
    (seq (E := E) (.wait dt) (.emit (.sync cut))).requires k = .deadline := by
  simp [requires, positive]

theorem Block.select_cut (src : Selection r) (a b c : Block r Γ E) (k) :
    (select src a b c).requires k = .drain := rfl

structure LoopObligations where
  entry : ExitDemand
  bodyExit : ExitDemand

def Block.loopObligations (prepare body : Block r Γ E) (kind : Iteration r Γ)
    (periodic : Bool) (after : ExitDemand) : LoopObligations :=
  let back := prepare.requires (body.requires .deadline)
  let skip := kind matches .whileTrue _
  let entry := if periodic || (skip && after == .deadline) then .deadline else back
  let bodyExit := match kind.count? with
    | some n => if periodic || (n > 1 && back == .deadline) then .deadline else after
    | none => if skip && after == .deadline then .deadline else back
  ⟨entry,bodyExit⟩

/-- A fixed join closes both arms against one deadline. Path joins only
inherit a deadline if the continuation requires it. -/
def ExitDemand.arm (fixed : Bool) (after : ExitDemand) :=
  if fixed then deadline else after

theorem ExitDemand.arm_drain (fixed : Bool) (k : ExitDemand) :
    arm fixed k = drain ↔ fixed = false ∧ k = drain := by cases fixed <;> simp [arm]

end CatSeq.Source

namespace CatSeq.Source.ControlIR
open RTMQ.IR Template
variable {r : Rig} {Γ : Scope} {E : Type}

/-- Requirements compose across scopes without rebuilding or specializing
the source. A mixed block needs both capabilities. -/
structure Needs where
  localState : Bool := false
  projection : Bool := false
  template : Bool := false
  deriving DecidableEq, Repr

def Needs.union (a b : Needs) : Needs :=
  ⟨a.localState || b.localState, a.projection || b.projection, a.template || b.template⟩

def Needs.checkFrame (a : Needs) (msg : String) : Except String Unit :=
  if a.template then .error Transport.widthError
  else if a.projection then .error msg else .ok ()

-- Keep the specifications in Prop. Matching a layout in a consumer
-- references these predicates without importing the decision procedures
-- into its generated matchers.
def SuffixExit (y : Block r Γ E) (k exit : ExitDemand) : Prop :=
  exit = y.requires k

def ArmExit (policy : JoinPolicy) (k exit : ExitDemand) : Prop :=
  exit = ExitDemand.arm (policy == .fixed) k

def LoopExits (prep body : Block r Γ E) (kind : Iteration r Γ) (period : Option Duration)
    (k : ExitDemand) (req : LoopObligations) : Prop :=
  req = prep.loopObligations body kind period.isSome k

/-- A control decision keeps the original subtree as an index. Sequence
suffixes, fixed joins and loop backedges fix the child demands before any
emitter is selected. Only a matching arm and wait form a monitor. -/
inductive Layout : Block r Γ E → ExitDemand → Type where
  | wait : Layout (.wait t) k
  | pulse : Layout (.pulse c d) k
  | event : Layout (.emit e) k
  | seq (exit : ExitDemand) (suffix : SuffixExit y k exit)
      (left : Layout x exit) (right : Layout y k) : Layout (.seq x y) k
  | monitor (box : Inbox r) (body : Layout b .drain) :
      Layout (.seq (.emit (.arm box)) (.seq b (.emit (.sync (.message box))))) k
  | stage (body : Layout b k) : Layout (.stage n b) k
  | located (body : Layout b k) : Layout (.located span b) k
  | offset (body : Layout b k) : Layout (.offset early d b) k
  | atTime (body : Layout b k) : Layout (.atTime t b) k
  | par (left : Layout x k) (right : Layout y k) : Layout (.par x y) k
  | choice (exit : ExitDemand) (arms : ArmExit policy k exit)
      (yes : Layout x exit) (no : Layout y exit) : Layout (.choice policy test x y) k
  | select (edge : Layout a k) (message : Layout b k) (conflict : Layout c k) :
      Layout (.select src a b c) k
  | loop (req : LoopObligations)
      (backedge : LoopExits prep body kind period k req)
      (header : Layout prep .deadline) (iteration : Layout body req.bodyExit) :
      Layout (.loop kind period prep body) k

/-- Raw markers belong to flat traces. A source program uses structured
nodes, including the scoped preparation of a mailbox wait. -/
def layout (source : Block r Γ E) (k : ExitDemand) : Except String (Layout source k) :=
  match source with
  | .wait _ => pure .wait
  | .pulse .. => pure .pulse
  | .emit e => do
    match e with
    | .arm _ => throw "unpaired armed preparation"
    | .branch .. | .dynamicBranch .. | .loopStart .. | .loopEnd | .alternate | .join
    | .selectStart .. => throw "trace marker in structured source"
    | _ => pure .event
  | .seq (.emit (.arm box)) (.seq b (.emit (.sync (.message selected)))) => do
    if h : box = selected then
      return h ▸ Layout.monitor box (← layout b .drain)
    else throw "mismatched armed wait"
  | .seq x y => do
    let exit := y.requires k
    return .seq exit rfl (← layout x exit) (← layout y k)
  | .stage _ b => do return .stage (← layout b k)
  | .located _ b => do return .located (← layout b k)
  | .offset _ _ b => do return .offset (← layout b k)
  | .atTime _ b => do return .atTime (← layout b k)
  | .par x y => do return .par (← layout x k) (← layout y k)
  | .choice policy _ x y => do
    let exit := ExitDemand.arm (policy == .fixed) k
    return .choice exit rfl (← layout x exit) (← layout y exit)
  | .select _ a b c => do return .select (← layout a k) (← layout b k) (← layout c k)
  | .loop kind period prep body => do
    let req := prep.loopObligations body kind period.isSome k
    return .loop req rfl (← layout prep .deadline) (← layout body req.bodyExit)

private def eventNeeds (extra : E → Needs) : Event r Γ E → Needs
  | .external e .. => extra e
  | .device (.sample ..) | .sync (.edge ..) => {localState := true}
  | .device (.ttl ..) | .sync _ | .stamp _ => {}
  | .widthCall p range t gap =>
    match Transport.selectWidth (.frame true) p range t gap with
    | .ok impossible => nomatch impossible
    | .error _ => {template := true}
  | .device _ => {projection := true}
  | _ => {localState := true}

def Layout.needs (extra : E → Needs) {source : Block r Γ E} {k : ExitDemand}
    (tree : Layout source k) : Needs :=
  match tree with
  | .located b | .stage b | .offset b => b.needs extra
  | .seq _ _ a b | .par a b => (a.needs extra).union (b.needs extra)
  | .atTime b => {b.needs extra with projection := true}
  | .loop _ _ a b | .choice _ _ a b =>
    {(a.needs extra).union (b.needs extra) with localState := true}
  | .select a b c =>
    {((a.needs extra).union (b.needs extra)).union (c.needs extra) with localState := true}
  | .monitor _ b => {b.needs extra with localState := true}
  | .event (e := e) => eventNeeds extra e
  | .pulse | .wait => {}

/-- A checked control region is indexed by its original structured block.
The index retains scopes, branches, counters, cuts and exact call identity.
No second, rewritten copy of the program is constructed. -/
structure Region (extra : E → Needs) (source : Block r Γ E) where
  private mk ::
  validIndices : source.checkIndices [] = .ok ()
  structurePlan : Layout source .drain
  planned : layout source .drain = .ok structurePlan
  requirements : Needs
  classified : requirements = structurePlan.needs extra

def prepare (extra : E → Needs) (source : Block r Γ E) :
    Except String (Region extra source) :=
  match h : source.checkIndices [] with
  | .ok () =>
    match hp : layout source .drain with
    | .error e => .error e
    | .ok tree => .ok ⟨h,tree,hp,tree.needs extra,rfl⟩
  | .error e => .error e

theorem parallel (extra : E → Needs) {a b : Block r Γ E}
    (l : Layout a k) (h : Layout b k) :
    (l.par h).needs extra = (h.par l).needs extra := by
  simp [Layout.needs, Needs.union, Bool.or_comm]

theorem wait_transparent (extra : E → Needs) {a : Block r Γ E}
    (tree : Layout a k) (t : Time Γ.schema) :
    (Layout.seq (a.requires k) rfl (.wait (t := t)) tree).needs extra = tree.needs extra := by
  simp [Layout.needs, Needs.union]

/-- A metadata row neither chooses an execution ABI nor changes the
obligation on the preceding transfer. -/
theorem stamp_transparent (extra : E → Needs) (n : String) (k : ExitDemand) :
    (Layout.event (r := r) (Γ := Γ) (e := .stamp n) (k := k)).needs extra = {} ∧
    (Block.emit (r := r) (Γ := Γ) (E := E) (.stamp n)).requires k = k := ⟨rfl,rfl⟩

/-- Each timed subregion starts at its own logical origin. A consuming
pass gets the trace of this exact block, with its external effects intact. -/
structure Timed (source : Block r Γ E) where
  private mk ::
  clock : Block.Clock r Γ E
  analyzed : source.analyze .rigid (.fixed 0) (.fixed 0) = .ok clock
  unbroken : clock.events.any (fun row => row.1 matches .sync _ | .arm _) = false

def Timed.trace {source : Block r Γ E} (t : Timed source) := t.clock.trace

theorem Timed.scheduled {source : Block r Γ E} (t : Timed source) :
    source.schedule (.fixed 0) (.fixed 0) = .ok t.trace := by
  unfold Block.schedule
  rw [t.analyzed]
  rfl

def timed (source : Block r Γ E) (cutError := "synchronization in a rigid scope") :
    Except String (Timed source) :=
  match h : source.analyze .rigid (.fixed 0) (.fixed 0) with
  | .ok clock =>
    if clear : clock.events.any (fun row => row.1 matches .sync _ | .arm _) = false then
      .ok ⟨clock,h,clear⟩
    else .error cutError
  | .error e => .error e

theorem Timed.observations {source : Block r Γ E} (t : Timed source)
    (b : Binding Γ.schema) : t.trace.eval b = source.reference b 0 0 :=
  by simpa only [Time.eval_fixed] using source.schedule_sound b t.scheduled

end CatSeq.Source.ControlIR
