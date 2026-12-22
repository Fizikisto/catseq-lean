import Pipeline.RTMQ.Interface
import Conversion.CatSeqToRTMQ.Schedule.RF

namespace CatSeq.Syscall
open Source Template RTMQ.IR RTMQ.Spec

variable {r : Rig} {s : Schema} {Γ : Scope}

/-- The Experiment supplies expressions. The provider owns the inclusive
range and units. Only affine dependencies that have a proof of evaluation
are admitted to a real-time input slot. -/
structure Argument (s : Schema) (field : Field) where
  private mk ::
  scalar : Affine s.fields.length
  fits : ∀ b : Binding s, field.lower.scalar ≤ scalar.eval (fun i => b.values[i].scalar) ∧
    scalar.eval (fun i => b.values[i].scalar) ≤ field.upper.scalar

private def check (s : Schema) (f : Field) (kind : Kind) (a : Affine s.fields.length) :
    Except String {x : Argument s f // x.scalar = a} := do
  unless f.lower.kind == kind && f.upper.kind == kind do throw "wrong syscall argument units"
  if h : f.lower.scalar ≤ a.eval (a.minimizer s.box) ∧ a.eval (a.maximizer s.box) ≤ f.upper.scalar then
    return ⟨⟨a,fun b =>
      let limits := a.eval_bounds s.box b.valid
      ⟨Int.le_trans h.1 limits.1,Int.le_trans limits.2 h.2⟩⟩,rfl⟩
  throw s!"argument exceeds provider range for {f.name}"

def duration (f : Field) (x : Expr Γ .duration) :
    Except String {u : Time Γ.schema // ∀ b env,
      x.eval b env = .ok (u.eval b) ∧
      f.lower.scalar ≤ (u.eval b).cycles ∧ (u.eval b).cycles ≤ f.upper.scalar} := do
  let t ← x.toTime
  let a ← check Γ.schema f .duration t.val.ticks
  return ⟨t.val,fun b env => ⟨t.property b env,by
    have h := a.val.fits b
    rw [a.property] at h
    exact h⟩⟩

def frequency (f : Field) (x : Expr Γ .frequency) :
    Except String {a : Argument Γ.schema f // ∀ b env,
      x.eval b env = .ok (Freq.ofUHz (a.scalar.eval fun i => b.values[i].scalar))} := do
  let t ← x.frequencyAffine
  let a ← check Γ.schema f .frequency t.val
  return ⟨a.val,by rw [a.property]; exact t.property⟩

private theorem amplitudeScalar (v : Template.Value) (h : fieldType v.kind = .amplitude) :
    (cast (congrArg Ty.Value h) (fieldValue v) : Amp).toAp0.toNat = v.scalar := by
  cases v <;> first | rfl | cases h

def amplitude (f : Field) (x : Expr Γ .amplitude) :
    Except String {a : Argument Γ.schema f // ∀ b env, ∃ v : Amp,
      x.eval b env = .ok v ∧ (v.toAp0.toNat : Int) = a.scalar.eval (fun i => b.values[i].scalar)} := do
  match hx : x with
  | .lit v =>
    let a ← check Γ.schema f .amplitude (.constant v.toAp0.toNat)
    return ⟨a.val,fun _ _ => ⟨v,by rw [hx]; rfl,by rw [a.property, Affine.eval_constant]⟩⟩
  | .input i =>
    let a ← check Γ.schema f .amplitude (.input i.index)
    return ⟨a.val,fun b _ => ⟨i.read b,by rw [hx]; rfl,by
      rw [a.property,Affine.eval_input]
      exact amplitudeScalar _ ((congrArg fieldType (b.typed i.index)).trans i.typed)⟩⟩
  | _ => throw "non-symbolic amplitude"

namespace WidthCall

/-- A variable interval between the same two writes. The constant prefix
and suffix belong to the provider. A fixed pulse uses a singleton range. -/
def prepare (p : MasterPulse r) (domain : Field) (x : Expr {schema := s} .duration)
    (start : Time s) (reentry : Nat := 0) : Except String (WidthCall r s) := do
  let t ← duration domain x
  ofTime p domain t.val start reentry

end WidthCall

/-- A projected interface contains no Callable, function index or instruction
array. Edge coordinates retain their board delay and branch region. -/
structure Projection (r : Rig) where
  board : BoardId r
  arguments : List (Fin 8)
  timing : Scheduling.CallTiming
  regions : Array RTDefinition.Region
  clobbers : List (WireEndpoint r)
  readMask : Word
  pdm : Word
  floors : List (Fin 128 × Nat)
  boundary : CallBoundary

structure Family (r : Rig) (ps : Parameters) (ts : List Ty) where
  private mk ::
  symbol : Lean.Name
  owner : Option (BoardId r)
  passes : Passes
  members : List (Projection r)
  condition : Option RtExpr
  effects : List (List (Nat × RtCommand r))

/-- Export only the externally observable commands and their physical ABI.
Registration and function-body inspection finish on the provider side. -/
def project (owner : Lean.Name) (f : Callable r ps ts) :
    CompileM r (Family r ps ts) := do
  if owner.isAnonymous || f.name.isEmpty then throw "unqualified family"
  let c ← f.install
  let members ← c.boards.mapM fun b => do
    let some iso := b.signature.iso | throw "nonrigid implementation"
    let m := b.member
    unless r.boards[m.handle.board].kind matches .master | .rwg _ do throw "unsupported family board"
    unless (m.entryPdm.2 &&& m.readMask) == 0 do throw "unknown gate input"
    pure (⟨m.handle.board,m.args,b.timing,m.regions,m.handle.clobbers,m.readMask,
      m.entryPdm.1,m.ampBounds,iso.boundary⟩ : Projection r)
  let effects := (RTDefinition.allRegions c.plan).map fun row =>
    row.selected.map fun (t,a) => (t,a.command)
  return ⟨owner ++ Lean.Name.mkSimple f.name,c.owner,c.passes,members,c.family.condition,effects⟩

structure Entry where
  epoch : Nat
  pdm : Word
  unknown : Word
  markOwned : Word
  floors : Fin 128 → Nat := fun _ => 0
  protectedPorts : List (Fin 4) := []

structure ProjectedCall (r : Rig) where
  member : Projection r
  words : List Word
  exitPdm : Word × Word

def Projection.admit (m : Projection r) (epoch : Nat) (entry : BoardId r → Option Entry) :
    Except String (Word × Word) := do
  let some e := entry m.board | throw "inactive member"
  unless e.epoch == epoch do throw "member epoch drift"
  unless RTDefinition.acceptsPdm m.readMask m.pdm e.pdm e.unknown do throw "gate input mismatch"
  if let .rwg _ := r.boards[m.board].kind then
    for wire in m.clobbers do
      if let .output _ pin := wire then
        if e.markOwned.getLsbD pin then throw "TTL owned by marker"
  for (lane,bound) in m.floors do
    unless e.floors lane ≤ bound do throw "amplitude floor"
  for port in e.protectedPorts do
    unless m.boundary.preservesOpen[port] do throw "protected port"
  return m.boundary.finalPdm.elim (e.pdm,e.unknown) (fun value => (value,0))

/-- Each active member receives just its argument lanes. Entry clocks here
are normalized to the common epoch, after transport compensation. -/
def Family.prepare (f : Family r ps ts) (args : Tuple Ty.Value (inputTypes ps))
    (epoch : Nat) (entry : BoardId r → Option Entry) : Except String (List (ProjectedCall r)) := do
  let values ← encodeArguments ps args f.passes
  f.members.mapM fun m => do
    let exit ← m.admit epoch entry
    let words ← m.arguments.mapM fun i => do
      let some v := values[i.val]? | throw "unbound lane"
      pure v
    return ⟨m,words,exit⟩

/-- This register profile exports one tunable carrier with captured wiring.
Dynamic duration has its own timing projection above. The Clock/Data link
has no register payload lanes and cannot use this profile. -/
structure Carrier (r : Rig) (freqName ampName : String) where
  private mk ::
  family : Family r [(freqName,.frequency),(ampName,.amplitude)] []
  channel : RfChan r
  frequencyRange : Field
  amplitudeRange : Field

def Carrier.publish (f : Family r [(freqName,.frequency),(ampName,.amplitude)] []) (fields : Schema) :
    Except String (Carrier r freqName ampName) := do
  let [freq,amp] := fields.fields | throw "expected two physical domains"
  let (.frequency lo,.frequency hi,.amplitude _,.amplitude _) :=
      (freq.lower,freq.upper,amp.lower,amp.upper) | throw "wrong parameter kinds"
  let [[(_, .rf ch (.set (.expr (.arg 0)) (.expr (.arg 1)) _ _))]] := f.effects
    | throw "expected direct FTW and AP0 projection"
  unless freq.name == freqName && amp.name == ampName && (f.passes.lookup 0).getD 1 == ch.passFactor &&
      (lo.toFtw? ch.passFactor).isSome && (hi.toFtw? ch.passFactor).isSome do
    throw "incompatible provider domain"
  -- Publishing a live carrier adds an explicit open-port precondition.
  -- A private static preset has no such precondition.
  let mask := Source.portMask ch.port
  let [m] := f.members | throw "expected one RF member"
  let live := {m with readMask := m.readMask ||| mask, pdm := m.pdm &&& ~~~mask}
  return ⟨{f with members := [live]},ch,freq,amp⟩

/-- Prepared physical operands. Per-epoch binding checks the actual
hardware state and evaluates the already selected expressions. -/
structure CarrierCall (r : Rig) (s : Schema) where
  private mk ::
  member : Projection r
  frequency : Operand s Word
  range : Field
  amplitude : Argument s range

def Carrier.prepare (c : Carrier r freqName ampName) (f : Expr {schema := s} .frequency)
    (a : Expr {schema := s} .amplitude) : Except String (CarrierCall r s) := do
  discard (frequency c.frequencyRange f)
  let amp ← amplitude c.amplitudeRange a
  let ftw ← compileFtw c.channel f
  let [m] := c.family.members | throw "expected one RF member"
  unless m.arguments == [0,1] do throw "unexpected register order"
  return ⟨m,ftw.val,c.amplitudeRange,amp.val⟩

theorem Carrier.prepared {c : Carrier r freqName ampName} {f a} {obj : CarrierCall r s}
    (ok : c.prepare f a = .ok obj) :
    c.family.members = [obj.member] ∧ obj.member.arguments = [0,1] ∧
    ∀ b env, (Expr.encode (.ftw c.channel.passFactor) f).eval b env = .ok (obj.frequency.eval b) ∧
      ∃ v : Amp, a.eval b env = .ok v ∧
        (v.toAp0.toNat : Int) = obj.amplitude.scalar.eval (fun i => b.values[i].scalar) := by
  unfold prepare at ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨amp,_,ok⟩ := Block.bind_ok ok
  obtain ⟨ftw,_,ok⟩ := Block.bind_ok ok
  split at ok <;> try contradiction
  rename_i m only
  split at ok <;> try contradiction
  rename_i args
  cases ok
  exact ⟨only,eq_of_beq args,fun b env => ⟨ftw.property b env,amp.property b env⟩⟩

def CarrierCall.bind (call : CarrierCall r s) (epoch : Nat) (entry : BoardId r → Option Entry) :
    Except String (Binding s → ProjectedCall r) := do
  let exit ← call.member.admit epoch entry
  return fun b => ⟨call.member,
    [call.frequency.eval b, BitVec.ofInt 32 (call.amplitude.scalar.eval fun i => b.values[i].scalar)],exit⟩

/-- The public binder delivers the selected provider, its admitted exit
state and both projected words for every legal binding. -/
theorem Carrier.bound {c : Carrier r freqName ampName} {f a} {obj : CarrierCall r s}
    (preparedCall : c.prepare f a = .ok obj)
    (boundCall : obj.bind epoch entry = .ok deliver) (b : Binding s) (env) :
    c.family.members = [(deliver b).member] ∧ (deliver b).member.arguments = [0,1] ∧
    (deliver b).member.admit epoch entry = .ok (deliver b).exitPdm ∧
    ∃ (ft : Word) (v : Amp), (Expr.encode (.ftw c.channel.passFactor) f).eval b env = .ok ft ∧
      a.eval b env = .ok v ∧
      (deliver b).words = [ft,BitVec.ofInt 32 v.toAp0.toNat] := by
  obtain ⟨member,args,values⟩ := prepared preparedCall
  obtain ⟨ftw,v,amp,code⟩ := values b env
  unfold CarrierCall.bind at boundCall
  obtain ⟨exit,admitted,h⟩ := Block.bind_ok boundCall
  cases h
  refine ⟨member,args,admitted,_,v,ftw,amp,?_⟩
  rw [code]

end CatSeq.Syscall
