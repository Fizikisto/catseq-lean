import RTMQ.Profile.Rsp
import CatSeq.Dialect.Param.Expr
import CatSeq.Dialect.Device.Channel

namespace CatSeq.Source
open RTMQ.Spec RTMQ.IR Template

/-! The operand family changes as expressions are evaluated or lowered.
Channel handles, routing proofs and the operation structure stay fixed. -/

structure Patch (V : Ty → Type) where
  freq? : Option (V .frequency) := none
  amp? : Option (V .amplitude) := none
  phase? : Option (V .phase) := none
  phaseReset? : Option Bool := none

/-- Obligations survive normalization of a shared port or a pulse. -/
inductive GateEntry where
  | ordinary
  | closed
  | bank (lanes : List (Fin 128 × StaticTone))
  deriving DecidableEq

/-- A physical linear segment must request at least one axis. Specifying
the current value still requests both boundary captures. -/
inductive LinearTarget (F A : Type) where
  | frequency (f : F)
  | amplitude (a : A)
  | both (f : F) (a : A)
  deriving DecidableEq

namespace LinearTarget

def mapM [Monad m] (ff : F → m G) (fa : A → m B) :
    LinearTarget F A → m (LinearTarget G B)
  | .frequency f => do return .frequency (← ff f)
  | .amplitude a => do return .amplitude (← fa a)
  | .both f a => do return .both (← ff f) (← fa a)

/-- Unspecified axes inherit the steady input in the operand's own units. -/
def resolve (target : LinearTarget F A) (prevF : F) (prevA : A) : F × A :=
  match target with
  | .frequency f => (f,prevA)
  | .amplitude a => (prevF,a)
  | .both f a => (f,a)

theorem resolve_map (target : LinearTarget F A) (ff : F → G) (fa : A → B) (f a) :
    (target.mapM (m := Id) ff fa).run.resolve (ff f) (fa a) =
      Prod.map ff fa (target.resolve f a) := by
  cases target <;> rfl

/-- Successful conversions preserve each selected value. Only an axis
absent from the request takes its mapped value from the entry. -/
theorem resolve_except {target : LinearTarget F A} {out : LinearTarget G B}
    {ff : F → Except ε G} {fa : A → Except ε B} {f a g b}
    (hf : ff f = .ok g) (ha : fa a = .ok b) (mapped : target.mapM ff fa = .ok out) :
    ff (target.resolve f a).1 = .ok (out.resolve g b).1 ∧
    fa (target.resolve f a).2 = .ok (out.resolve g b).2 := by
  cases target <;> simp only [mapM,bind,Except.bind,pure,Except.pure] at mapped
  all_goals repeat' split at mapped <;> try contradiction
  all_goals cases mapped <;> constructor <;> simp only [resolve] <;> assumption

end LinearTarget

inductive ToneOp (V : Ty → Type) where
  | set (f : V .frequency) (a : V .amplitude) (p : V .phase) (reset : Bool)
  | setFtw (f : V .ftw) (a : V .amplitude) (p : V .phase) (reset : Bool)
  | rampFtw (f : V .ftw) (duration : V .duration)
  | stage (f : V .frequency) (a : V .amplitude) (p : V .phase) (reset : Bool)
  | update (patch : Patch V)
  | ramp (target : LinearTarget (V .frequency) (V .amplitude)) (duration : V .duration)
  | smooth (f : V .frequency) (a : V .amplitude) (duration : V .duration)
  | stop (target : Option (V .frequency × V .amplitude × V .phase))
  | finish
  | gate (on : Bool) (entry : GateEntry := .ordinary)

inductive Op (r : Rig) (V : Ty → Type) where
  | rf (chan : RfChan r) (op : ToneOp V)
  | ttl (chan : TtlOut r) (v : V .bit)
  | dac (chan : DacOut r) (v : V .dac)
  | servo (chan : ServoOut r) (anchor : ServoAnchor) (setup : List DspSetting)
  | feedback (chan : ServoOut r) (edge : FeedbackEdge)
  | flags (board : BoardId r) (kind : r.boards[board].kind = .rsp) (adc : Bool) (word : V .word)
  | sample (board : BoardId r) (kind : r.boards[board].kind = .master) (result : Nat)

variable {r : Rig} {V W : Ty → Type}

section
variable [∀ t, DecidableEq (V t)]

-- The CALL cache compares these values inside kernel proofs. Transporting
-- an instance along a simplified proposition blocks reduction on equality.
-- Decide the fields first and lift the result through injectivity.
instance : DecidableEq (Patch V) := by
  intro x y
  cases x; cases y
  exact decidable_of_iff' _ (Iff.of_eq (Patch.mk.injEq ..))

instance : DecidableEq (ToneOp V) := by
  intro x y
  cases x <;> cases y <;> first
    | exact isTrue rfl
    | solve | apply isFalse; intro h; cases h
    | exact decidable_of_iff' _ (Iff.of_eq (ToneOp.set.injEq ..))
    | exact decidable_of_iff' _ (Iff.of_eq (ToneOp.setFtw.injEq ..))
    | exact decidable_of_iff' _ (Iff.of_eq (ToneOp.rampFtw.injEq ..))
    | exact decidable_of_iff' _ (Iff.of_eq (ToneOp.stage.injEq ..))
    | exact decidable_of_iff' _ (Iff.of_eq (ToneOp.update.injEq ..))
    | exact decidable_of_iff' _ (Iff.of_eq (ToneOp.ramp.injEq ..))
    | exact decidable_of_iff' _ (Iff.of_eq (ToneOp.smooth.injEq ..))
    | exact decidable_of_iff' _ (Iff.of_eq (ToneOp.stop.injEq ..))
    | exact decidable_of_iff' _ (Iff.of_eq (ToneOp.gate.injEq ..))

instance : DecidableEq (Op r V) := by
  intro x y
  cases x <;> cases y <;> first
    | solve | apply isFalse; intro h; cases h
    | exact decidable_of_iff' _ (Iff.of_eq (Op.ttl.injEq ..))
    | exact decidable_of_iff' _ (Iff.of_eq (Op.rf.injEq ..))
    | exact decidable_of_iff' _ (Iff.of_eq (Op.dac.injEq ..))
    | exact decidable_of_iff' _ (Iff.of_eq (Op.servo.injEq ..))
    | exact decidable_of_iff' _ (Iff.of_eq (Op.feedback.injEq ..))
    | exact decidable_of_iff' _ (Iff.of_eq (Op.flags.injEq ..))
    | exact decidable_of_iff' _ (Iff.of_eq (Op.sample.injEq ..))

end

def ToneOp.mapM [Monad m] (f : ∀ {t}, V t → m (W t)) : ToneOp V → m (ToneOp W)
  | .set x a p reset => do return .set (← f x) (← f a) (← f p) reset
  | .setFtw x a p reset => do return .setFtw (← f x) (← f a) (← f p) reset
  | .rampFtw x d => do return .rampFtw (← f x) (← f d)
  | .stage x a p reset => do return .stage (← f x) (← f a) (← f p) reset
  | .update p => do
    return .update ⟨← p.freq?.mapM f, ← p.amp?.mapM f, ← p.phase?.mapM f, p.phaseReset?⟩
  | .ramp x d => do return .ramp (← x.mapM f f) (← f d)
  | .smooth x a d => do return .smooth (← f x) (← f a) (← f d)
  | .stop t => do return .stop (← t.mapM fun (x,a,p) => do return (← f x, ← f a, ← f p))
  | .finish => pure .finish
  | .gate on entry => pure (.gate on entry)

def Op.mapM [Monad m] (f : ∀ {t}, V t → m (W t)) : Op r V → m (Op r W)
  | .rf c op => .rf c <$> op.mapM f
  | .ttl c v => .ttl c <$> f v
  | .dac c v => .dac c <$> f v
  | .servo c a setup => pure (.servo c a setup)
  | .feedback c edge => pure (.feedback c edge)
  | .flags i h adc w => .flags i h adc <$> f w
  | .sample i h id => pure (.sample i h id)

def Op.eval (op : Op r (Expr Γ)) (b : Binding Γ.schema) (env : Expr.Locals Γ) :
    Except String (Op r Ty.Value) :=
  op.mapM fun x => x.eval b env

/-- Banks expand to the same lane operations. The caller keeps these in
one simultaneous group for a single shared port commit. -/
def bankLanes (b : RfBank r n) (xs : List (Fin n × α)) : List (RfChan r × α) :=
  xs.map fun (i, op) => (b.lane i, op)

/-- Use the same lanes for the source footprint and the grid update.
An absent target means that this lane participates in clearing. -/
def gridLanes (b : RfBank r n) (tones : List StaticTone) (clear : Bool) :=
  bankLanes b ((List.finRange n).filterMap fun i =>
    if clear || i.val < tones.length then some (i,tones[i.val]?) else none)

def Op.board : Op r V → BoardId r
  | .rf c _ => c.board
  | .ttl c _ => c.pin.board
  | .dac c _ => c.board
  | .servo c .. | .feedback c .. => c.board
  | .flags i .. | .sample i .. => i

structure Access (r : Rig) where
  wires : List (WireEndpoint r)
  reads : List (WireEndpoint r) := []
  pathDelay : Duration := 0
  tone : Option (Fin 128) := none
  rf : Option (RfChan r) := none
  channel : Nat := 0
  gpioRead : Bool := false
  deriving DecidableEq

def Access.pdmMask (a : Access r) : Word :=
  if a.tone.isSome then 0 else a.rf.elim 0 fun c => portMask c.port

def Op.access : Op r V → Access r
  | .rf c (.gate ..) =>
    {wires := [.rwgPdm c.board c.port], channel := c.port.val, rf := some c, pathDelay := c.pdmDelay}
  | .rf c _ =>
    {wires := c.endpoints, reads := [.rwgPdm c.board c.port], rf := some c,
     channel := c.port.val, tone := some c.sbg, pathDelay := c.sbgDelay}
  | .ttl c _ => {wires := [c.endpoint], pathDelay := c.lead, channel := c.pin.index}
  | .dac c _ => {wires := [c.endpoint], channel := c.channel.val}
  | .servo c .. | .feedback c .. => {wires := [c.endpoint], channel := c.channel}
  | .flags i _ adc _ =>
    let key := RspControl.pin adc
    {wires := [.output i key], channel := key}
  | .sample .. => {wires := [], gpioRead := true}

def Patch.ofConcrete (p : TonePatch) : Patch Ty.Value :=
  ⟨p.freq?, p.amp?, p.phase?, p.phaseReset?⟩

def Patch.concrete (p : Patch Ty.Value) : TonePatch :=
  ⟨p.freq?, p.amp?, p.phase?, p.phaseReset?⟩

/-- A calibrated frequency and a tuning word remain distinct until the
target encodes the operand. In particular there is no inverse FTW lookup. -/
inductive Tuning (Γ : Scope) where
  | physical (f : Expr Γ .frequency)
  | encoded (w : Expr Γ .ftw)
  deriving DecidableEq

def Tuning.eval (v : Tuning Γ) (b : Binding Γ.schema) (env : Expr.Locals Γ) : Except String (Freq ⊕ Word) :=
  match v with
  | .physical f => Sum.inl <$> f.eval b env
  | .encoded w => Sum.inr <$> w.eval b env

structure Tone (Γ : Scope) (F : Type := Expr Γ .frequency) where
  freq : F
  amp : Expr Γ .amplitude
  phase : Expr Γ .phase
  reset : Bool
  deriving DecidableEq

/-- Resolve optional edits in physical units, before encoding or
allocation. All three operand families preserve omitted fields. -/
def Patch.resolve (edit : Patch V) (physical : V .frequency → F) (mk : F → V .amplitude → V .phase → Bool → α)
    (f : F) (a : V .amplitude) (p : V .phase) (reset : Bool) : α :=
  mk ((edit.freq?.map physical).getD f) (edit.amp?.getD a) (edit.phase?.getD p) (edit.phaseReset?.getD reset)

abbrev Carrier (Γ : Scope) := Tone Γ (Tuning Γ)

def Tone.carrier (t : Tone Γ) : Carrier Γ :=
  ⟨.physical t.freq,t.amp,t.phase,t.reset⟩

def Tone.patch (x : Carrier Γ) (p : Patch (Expr Γ)) : Carrier Γ :=
  p.resolve Tuning.physical Tone.mk x.freq x.amp x.phase x.reset

end CatSeq.Source

namespace CatSeq
open RTMQ.Spec RTMQ.IR

/-- The rising half of a square-root Blackman window, mirrored for falling ramps. -/
inductive AmpCurve where
  | linear
  | sqrtBlackman
  deriving DecidableEq

inductive RampTarget (V : Source.Ty → Type) where
  | frequency (f : V .frequency)
  | amplitude (a : V .amplitude) (curve : AmpCurve)

/-- Operations whose expansion depends on calibrated device state.
They are closed data. No user-provided compiler action crosses the interface. -/
inductive Compound (r : Rig) (V : Source.Ty → Type := Source.Ty.Value) where
  | sampled (c : RfChan r) (target : RampTarget V) (dt maxStep : Duration)
  | forceOff (c : RfChan r)
  | pulse (c : RfChan r) (width : Duration)
  | piecewise (c : RfChan r) (segments : List PolySegment)
  | reset (c : RfChan r)
  | gate (b : RfBank r n) (on : Bool)
  | grid (b : RfBank r n) (tones : List StaticTone) (clear : Bool)
  | patch (b : RfBank r n) (edits : List (Fin n × TonePatch))
  | ramp (b : RfBank r n) (targets : List (Fin n × Amp)) (dt : Duration)
  | knots (b : RfBank r n) (xs : List (MultiPolyKnot n))

/-- Logical span of a compound. Segment and knot widths are sequential,
whereas every target in a bank ramp shares one interval. -/
def Compound.duration : Compound r V → Except String Duration
  | .pulse _ dt | .ramp _ _ dt | .sampled _ _ dt _ => pure dt
  | .piecewise _ xs => pure (xs.foldl (fun acc x => acc + x.duration) 0)
  | .knots _ xs => pure (xs.foldl (fun acc x => acc + x.duration) 0)
  | .reset c =>
    if c.safety matches .keepNominal _ (some _) then
      throw "state-dependent reset requires an explicit ramp"
    else pure 0
  | .forceOff _ | .gate .. | .grid .. | .patch .. => pure 0

end CatSeq
