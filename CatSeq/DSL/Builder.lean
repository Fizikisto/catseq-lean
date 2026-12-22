import CatSeq.Analysis.Plan
import CatSeq.Dialect.Time.FromExpr
import CatSeq.DSL.MonadProgram.Device

namespace CatSeq.Source
open RTMQ.IR Template
variable {r : Rig} {Γ : Scope} {E : Type}

/-- Identify the closed user vocabulary without delegating any timing decision.
Controller and Experiment shells have their own command alphabets. -/
class inductive Vocabulary (r : Rig) (Γ : Scope) (E : Type) where
  | user (eq : E = UserOp r Γ)
  | shell

instance : Vocabulary r Γ (UserOp r Γ) := .user rfl

-- Schema-indexed observers see the same empty scope as Point. The
-- definition of arguments is opaque to instance matching.
instance pointVocabulary : Vocabulary r {schema := Schema.empty} (UserOp r (arguments [])) :=
  .user rfl

/-- Split the identity supply by syntax, independently of scheduling.
A cancelled arm consumes no mutable state. -/
structure BuildContext (r : Rig) (Γ : Scope) (E : Type) where
  rebuild : Block r Γ E → Block r Γ E
  vocabulary : Vocabulary r Γ E
  path : Nat := 1

def BuildContext.left (c : BuildContext r Γ E) := {c with path := 2*c.path}
def BuildContext.right (c : BuildContext r Γ E) := {c with path := 2*c.path+1}

theorem BuildContext.distinct (c : BuildContext r Γ E) :
    c.left.path ≠ c.right.path := by simp [left, right]

/-- The context reconstructs the enclosing block for a position query.
Ordinary emission does not analyze prefixes or run compiler actions. -/
structure Build (r : Rig) (Γ : Scope) (E : Type) (α : Type) where
  fromContext : BuildContext r Γ E → Except String (α × Block r Γ E)

abbrev Program (r : Rig) (Γ : Scope) := Epochs r (UserBlock r Γ)
abbrev Builder (r : Rig) (Γ : Scope) := Build r Γ (UserOp r Γ)

namespace Build

def run (a : Build r Γ E α) [vocabulary : Vocabulary r Γ E] :=
  a.fromContext {rebuild := id, vocabulary}

/-- Compiler entrance for a user program. The reference observer keeps
the unchanged source obtained by run. -/
def planned (a : Builder r Γ α) : Except String (α × UserBlock r Γ) := do
  let (x,raw) ← a.run
  return (x,(← ControlIR.realize raw).val)

theorem planned_source {a : Builder r Γ α} {p : UserBlock r Γ}
    (ok : a.planned = .ok (x,p)) : ∃ raw, a.run = .ok (x,raw) ∧
      ∃ rel : ControlIR.Realizes raw p, ControlIR.realize raw = .ok ⟨p,rel⟩ := by
  unfold planned at ok
  obtain ⟨⟨_,raw⟩,h,ok⟩ := Block.bind_ok ok
  obtain ⟨⟨_,rel⟩,produced,ok⟩ := Block.bind_ok ok
  cases ok
  exact ⟨raw,h,rel,produced⟩

theorem planned_stable {a : Builder r Γ α} {p y : UserBlock r Γ}
    (ok : a.planned = .ok (x,p)) (src : a.run = .ok (v,y)) (free : y.LoopFree) :
    (x,p) = (v,y) := by
  obtain ⟨raw,h,rel,_⟩ := planned_source ok
  rw [src] at h
  cases h
  rw [rel.stable free]

def add (b : Block r Γ E) : Build r Γ E Unit := ⟨fun _ => .ok ((), b)⟩

def fail (msg : String) : Build r Γ E α := ⟨fun _ => .error msg⟩

/-- A Reader lookup or a pure bind contributes no IR node. Only erase a
literal zero form, independently of the declared parameter ranges. -/
private def emptyPrefix : Block r Γ E → Bool
  | .wait t => t.ticks.bias == 0 && t.ticks.coeff == .replicate _ 0
  | _ => false

instance : Monad (Build r Γ E) where
  pure x := ⟨fun _ => .ok (x, .wait (.fixed 0))⟩
  bind a f := ⟨fun ctx => do
    let (x,l) ← a.fromContext ctx.left
    if emptyPrefix l then return ← (f x).fromContext ctx.right
    let (y,h) ← (f x).fromContext {ctx.right with rebuild := ctx.rebuild ∘ Block.seq l}
    return (y, .seq l h)⟩

theorem bind_empty {ctx : BuildContext r Γ E} {x : Build r Γ E α} (f : α → Build r Γ E β)
    (hx : x.fromContext ctx.left = .ok (a, .wait (.fixed 0))) :
    (x >>= f).fromContext ctx = (f a).fromContext ctx.right := by
  simp [Bind.bind, Except.bind, hx, emptyPrefix, Time.fixed, Affine.constant, show Duration.cycles 0 = 0 from rfl]

def scope (f : Block r Γ E → Block r Γ E) (body : Build r Γ E α) : Build r Γ E α :=
  ⟨fun ctx => (body.fromContext {ctx with rebuild := ctx.rebuild ∘ f}).map fun (x,b) => (x,f b)⟩

structure Position (s : Schema) where
  epoch : Nat
  time : Time s

def Position.bind (p : Position s) (b : Binding s) : LogicalPosition := ⟨p.epoch,p.time.eval b⟩

private def locate (epoch : Nat) : Epochs r (Block r Γ E) → Except String (Position Γ.schema)
  | .sync _ _ rest => locate (epoch+1) rest
  | .last b => do
    let t ← b.analyze (.structured (fun _ => pure ()) false) (.fixed 0) (.fixed 0)
    unless t.flow.fixed do throw "no fixed position on a dynamic path"
    let some (.stamp _,time) := t.events.getLast? | throw "missing position"
    return ⟨epoch,time⟩

/-- A position stamp immediately after a cut ignores all preceding time. -/
theorem position_after_cut (epoch : Nat) (b : Block r Γ E) (cut : EventSource r) :
    locate epoch (.sync b cut (.last (.emit (.stamp "")))) =
      .ok ⟨epoch + 1, .fixed 0⟩ := rfl

def position : Build r Γ E (Position Γ.schema) := ⟨fun ctx => do
  let prefixTree := ctx.rebuild (.emit (.stamp ""))
  let p ← ctx.vocabulary.casesOn (motive := fun _ => Except String (Position Γ.schema))
    (fun eq => do
      let raw : UserBlock r Γ := cast (congrArg (fun E => Block r Γ E) eq) prefixTree
      locate 0 (← ControlIR.realize raw).val.epochs)
    (locate 0 prefixTree.epochs)
  return (p,.wait (.fixed 0))⟩

instance : MonadTiming (Build r Γ E) where
  position := do
    let p ← position
    if p.time.lower != p.time.upper then fail "currentCursor varies over the parameter domain"
    return ⟨p.epoch,p.time.lower⟩
  check ok msg := if ok then pure () else fail msg
  advance dt := add (.wait (.fixed dt))
  stage name := scope (.stage name)
  atTime dt := scope (.atTime (.fixed dt))
  withOffset δ body := ⟨fun ctx => do
    let d ← δ
    let off := if d < 0 then Block.lead (.fixed (-d)) else Block.lag (.fixed d)
    (scope off body).fromContext ctx⟩
  par2 l h cancelL cancelR := ⟨fun ctx => do
    let (a,x) ← l.fromContext ctx.left
    if let some b := cancelL a then return ((a,b), .wait (.fixed 0))
    let (b,y) ← h.fromContext ctx.right
    if let some a := cancelR b then return ((a,b), .wait (.fixed 0))
    return ((a,b), .par x y)⟩

section
variable {x : Build r Γ E α} {y : Build r Γ E β} {a : α} {b : β}
  {ctx : BuildContext r Γ E} {l : α → Option β} {h : β → Option α}

/-- A left cancellation requires no premise about the other action. -/
theorem cancel_left (hx : x.fromContext ctx.left = .ok (a,p)) (hl : l a = some b) :
    (MonadTiming.par2 x y l h).fromContext ctx = .ok ((a,b), .wait (.fixed 0)) := by
  simp [MonadTiming.par2, hx, hl, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem cancel_right (hx : x.fromContext ctx.left = .ok (a,p)) (hl : l a = none)
    (hy : y.fromContext ctx.right = .ok (b,q)) (hh : h b = some replacement) :
    (MonadTiming.par2 x y l h).fromContext ctx = .ok ((replacement,b), .wait (.fixed 0)) := by
  simp [MonadTiming.par2, hx, hl, hy, hh, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem join (hx : x.fromContext ctx.left = .ok (a,p)) (hl : l a = none)
    (hy : y.fromContext ctx.right = .ok (b,q)) (hh : h b = none) :
    (MonadTiming.par2 x y l h).fromContext ctx = .ok ((a,b), .par p q) := by
  simp [MonadTiming.par2, hx, hl, hy, hh, Bind.bind, Except.bind, Pure.pure, Except.pure]
end

def branch (test : Condition r Γ) (yes no : Build r Γ E Unit)
    (policy : JoinPolicy := .fixed) : Build r Γ E Unit :=
  ⟨fun ctx => do return ((), .choice policy test (← yes.fromContext ctx.left).2 (← no.fromContext ctx.right).2)⟩

def loop (kind : Iteration r Γ) (body : Build r Γ E Unit)
    (period : Option Duration := none) : Build r Γ E Unit :=
  scope (.loop kind period (.wait (.fixed 0))) body

/-- Recompute the predicate before the first iteration and on every backedge. -/
def whileDo (test : Condition r Γ) (prepare body : Build r Γ E Unit) : Build r Γ E Unit :=
  ⟨fun ctx => do return ((), .loop (.whileTrue test) none (← prepare.fromContext ctx.left).2
    (← body.fromContext ctx.right).2)⟩

/-- The operation and its typed use always share the same identity. -/
def capture (board : BoardId r) (emit : ResultId t → Event r Γ E) :
    Build r Γ E (Expr Γ t) := ⟨fun ctx =>
  let id : ResultId t := ⟨board.val,ctx.path⟩
  .ok (.result id, .emit (emit id))⟩

end Build

end CatSeq.Source

namespace CatSeq
open RTMQ.IR Source

def UserOp.emit (op : UserOp r Γ) : Builder r Γ Unit :=
  ⟨fun _ => do
    let effect ← op.summary
    if effect.duration.cycles < 0 then throw "negative operation duration"
    return ((), .emit (.external op effect.duration effect.use))⟩

end CatSeq

namespace CatSeq.Source
open RTMQ.IR Template
variable {r : Rig} {Γ : Scope} {E : Type}

namespace Builder

private def device (op : Op r (Expr Γ)) : Build r Γ E Unit := Build.add (.emit (.device op))

/-- Expand the static bank and pulse helpers into ordinary channel effects.
Keep compounds requiring entry state explicit for device selection. -/
def normalize (value : ∀ {t}, V t → Expr Γ t) : Compound r V → Builder r Γ Unit
  | .pulse c dt => do
    MonadTiming.check (dt.cycles > 0) "pulse requires positive duration"
    device (.rf c (.gate true .closed))
    wait dt
    device (.rf c (.gate false))
  | .ramp bank targets dt => do
    MonadTiming.check (!targets.isEmpty) "empty tone batch"
    MonadTiming.check (targets.map Prod.fst).Nodup "incompatible tone batch"
    let lanes := bankLanes bank targets
    for (c,a) in lanes do device (.rf c (.ramp (.amplitude (.lit a)) (.lit dt)))
    wait dt
    for (c,_) in lanes do device (.rf c .finish)
  | .patch bank changes => do
    MonadTiming.check (changes.map Prod.fst).Nodup "incompatible tone batch"
    (bankLanes bank changes).forM fun (c,p) =>
      device (.rf c (.update ⟨p.freq?.map .lit, p.amp?.map .lit, p.phase?.map .lit, p.phaseReset?⟩))
  | .gate bank on => do
    let some lane := (List.finRange _).head? | Build.fail "empty RF bank"
    let lanes := (List.finRange _).map fun i => ((bank.lane i).sbg,(bank.lane i).idleTone)
    device (.rf (bank.lane lane) (.gate on (.bank lanes)))
  | .sampled c target d step =>
    let x := match target with
      | .frequency f => RampTarget.frequency (V := Expr Γ) (value f)
      | .amplitude a curve => .amplitude (value a) curve
    UserOp.emit (.compound (.sampled c x d step))
  | .piecewise c xs => UserOp.emit (.compound (.piecewise c xs))
  | .reset c => UserOp.emit (.compound (.reset c))
  | .forceOff c => UserOp.emit (.compound (.forceOff c))
  | .grid b xs clear => UserOp.emit (.compound (.grid b xs clear))
  | .knots b xs => UserOp.emit (.compound (.knots b xs))

instance : MonadDevice r (Expr Γ) (Builder r Γ) where
  literal := Expr.lit
  emit := device
  pulse c d := Build.add (.pulse c (.fixed d))
  compound := normalize (fun x => x)

/-- Only expressions with a checked affine projection can advance a
parameterized source cursor. -/
def waitFor (x : Expr Γ .duration) : Builder r Γ Unit :=
  ⟨fun _ => do return ((), .wait (← x.toTime).val)⟩

def stamp (name : String) : Builder r Γ Unit := Build.add (.emit (.stamp name))

def choose (test : Condition r Γ) (yes no : Builder r Γ Unit) : Builder r Γ Unit :=
  Build.branch test yes no

/-- Capture once and return a reference to the projected sample. The
lowerer checks both the owning board and the dominating sample. -/
def readGpioInput (board : BoardId r) : Build r Γ E (Expr Γ .word) := do
  if h : r.boards[board].kind = .master then
    Build.capture board fun id => .device (.sample board h id.serial)
  else Build.fail "GPIO input requires Master"

end Builder

instance : Coe Freq (Expr Γ .frequency) := ⟨fun x => .lit x⟩
instance : Coe Amp (Expr Γ .amplitude) := ⟨fun x => .lit x⟩
instance : Coe Phase (Expr Γ .phase) := ⟨fun x => .lit x⟩
instance : Coe Bool (Expr Γ .bit) := ⟨fun x => .lit x⟩
instance : Coe (BitVec 20) (Expr Γ .dac) := ⟨fun x => .lit x⟩
instance : HAdd (Expr Γ .ftw) (Expr Γ .ftw) (Expr Γ .ftw) := ⟨.binary .addFtw⟩
instance : HMul (Expr Γ .index) (Expr Γ .ftw) (Expr Γ .ftw) := ⟨.binary .scaleFtw⟩
instance : HSub (Expr Γ .ftw) (Expr Γ .index) (Expr Γ .ftw) := ⟨.binary .trimFtw⟩

instance : HAdd (Expr Γ .index) (Expr Γ .index) (Expr Γ .index) := ⟨.binary .addIndex⟩
instance : HSub (Expr Γ .ftw) (Expr Γ .ftw) (Expr Γ .ftw) := ⟨.binary .subFtw⟩

end CatSeq.Source

namespace CatSeq
open Source RTMQ.IR

/-- A service invocation occupies one source event. The scheduler derives
its start from the enclosing cursor, even inside a stage or after a prefix. -/
def Source.MasterPulse.callFor (p : MasterPulse r) (domain : Template.Field)
    (width : Expr Γ .duration) (reentry := 0) : Builder r Γ Unit :=
  ⟨fun _ => do return ((), .emit (.widthCall p domain (← width.toTime).val reentry))⟩

def TtlOut.pulseFor (ch : TtlOut r) (width : Expr Γ .duration) : Builder r Γ Unit :=
  ⟨fun _ => do return ((), .pulse ch (← width.toTime).val)⟩

def RfChan.setFtw (c : RfChan r) (word : Expr Γ .ftw) (a : Expr Γ .amplitude)
    (p : Expr Γ .phase := .lit .zero) (reset := false) : Builder r Γ Unit :=
  MonadDevice.emit (.rf c (.setFtw word a p reset))

def RfChan.rampFor (c : RfChan r) (f : Expr Γ .frequency) (a : Expr Γ .amplitude)
    (dt : Expr Γ .duration) : Builder r Γ Unit :=
  c.linearSegment (.both f a) dt (Builder.waitFor dt)

def RfChan.rampFreqFor (c : RfChan r) (f : Expr Γ .frequency) (dt : Expr Γ .duration) :
    Builder r Γ Unit := c.linearSegment (.frequency f) dt (Builder.waitFor dt)

def RfChan.rampAmpFor (c : RfChan r) (a : Expr Γ .amplitude) (dt : Expr Γ .duration) :
    Builder r Γ Unit := c.linearSegment (.amplitude a) dt (Builder.waitFor dt)

def RfChan.rampFtw (c : RfChan r) (word : Expr Γ .ftw) (dt : Duration) : Builder r Γ Unit := do
  MonadDevice.emit (.rf c (.rampFtw word (.lit dt)))
  wait dt
  MonadDevice.emit (.rf c .finish)

def RfBank.setFtw (b : RfBank r n) (tones : List (Fin n × Expr Γ .ftw × Expr Γ .amplitude)) :
    Builder r Γ Unit :=
  (bankLanes b tones).forM fun (ch,f,a) => ch.setFtw f a

end CatSeq
