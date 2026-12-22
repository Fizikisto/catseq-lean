import CatSeq.Dialect.Device.Operation
import CatSeq.Dialect.Device.EndpointMap

namespace CatSeq.Source
open RTMQ.Spec RTMQ.IR Template
variable {r : Rig}

/-- Generator facts retain the handle. An alias with a different pass
    factor or safety mode cannot establish equality. -/
inductive Fact (r : Rig) (Γ : Scope) where
  | unknown
  | tone (c : RfChan r) (state : ToneState (Carrier Γ) (Carrier Γ))
  | ttl (level : Expr Γ .bit)
  | gate (on : Bool)
  | dac (code : Expr Γ .dac)
  | feedback (edge : FeedbackEdge)
  | servo (anchor : ServoAnchor)
  | flags (word : Expr Γ .word)
  deriving DecidableEq

def Fact.held? : Option (Fact r Γ) → Option (RfChan r × Carrier Γ)
  | some (.tone c (.held x)) => some (c,x)
  | _ => none

def Fact.segment? : Option (Fact r Γ) → Option (RfChan r × Carrier Γ)
  | some (.tone c (.segment x)) => some (c,x)
  | _ => none

theorem Fact.held_iff {s : Option (Fact r Γ)} :
    held? s = some (c,x) ↔ s = some (.tone c (.held x)) := by
  unfold held?
  split <;> simp_all

theorem Fact.segment_iff {s : Option (Fact r Γ)} :
    segment? s = some (c,x) ↔ s = some (.tone c (.segment x)) := by
  unfold segment?
  split <;> simp_all

abbrev Facts (r : Rig) (Γ : Scope) := EndpointMap r (Fact r Γ)

/-- A flat segment still requires an explicit endpoint. At a decision a
live segment may continue only when both arms preserve its identity. -/
def Facts.segmentsCovered (xs ys : Facts r Γ) : Bool :=
  xs.toList.all fun (key,v) => (Fact.segment? (some v)).isNone || ys.lookup key == some v

def Facts.closed (xs : Facts r Γ) : Bool :=
  xs.segmentsCovered {}

theorem Facts.covered_segment {xs ys : Facts r Γ} {key c x}
    (covered : xs.segmentsCovered ys)
    (mem : (key,.tone c (.segment x)) ∈ xs.toList) :
    ys.lookup key = some (.tone c (.segment x)) := by
  simpa [Fact.segment?] using List.all_eq_true.mp covered _ mem

theorem Facts.closed_no_segment {xs : Facts r Γ} {key c x} (h : xs.closed) :
    (key,.tone c (.segment x)) ∉ xs.toList := by
  intro mem
  have bad := covered_segment (ys := {}) h mem
  contradiction

/-- Keep only physical keys carrying the same source fact on both
alternatives. In particular a steady tone cannot survive a moving arm. -/
def Facts.common (a b : Facts r Γ) : Facts r Γ :=
  a.toList.foldr (fun (key,x) out =>
    if a.lookup key == some x && b.lookup key == some x then out.insert key x else out) {}

theorem Facts.common_known {a b : Facts r Γ} {key x}
    (h : (a.common b).lookup key = some x) :
    a.lookup key = some x ∧ b.lookup key = some x := by
  unfold common at h
  generalize a.toList = xs at h
  induction xs with
  | nil => contradiction
  | cons entry rest ih =>
    obtain ⟨e,v⟩ := entry
    simp only [List.foldr_cons] at h
    split at h
    · rename_i same
      by_cases eq : e.physicalKey = key.physicalKey
      · have atKey : ∀ m : Facts r Γ, m.lookup key = m.lookup e := by
          intro m
          simp [EndpointMap.lookup,eq]
        rw [atKey,EndpointMap.lookup_insert] at h
        cases h
        rw [atKey,atKey b]
        simpa using same
      · rw [EndpointMap.lookup_insert_ne _ _ _ _ eq] at h
        exact ih h
    · exact ih h

def Facts.invalidate (s : Facts r Γ) (wires : List (WireEndpoint r)) : Facts r Γ :=
  wires.foldl (fun acc e => acc.insert e .unknown) s

/-- A concrete patch uses the empty source scope. Preserve physical
quantities here, even when two values encode to the same word. -/
def Tone.literal (t : StaticTone) : Carrier {schema := Schema.empty} :=
  ⟨.physical (.lit t.freq),.lit t.amp,.lit t.phase,t.phaseReset⟩

def owesStop (freqOrder ampOrder : Nat) :=
  freqOrder != 0 || ampOrder != 0

def needsCapture (freqOrder ampOrder : Nat) (x y : Carrier Γ) :=
  y.reset || owesStop freqOrder ampOrder || !decide (x = y)

theorem needsCapture_omit {x y : Carrier Γ} {f a : Nat}
    (silent : needsCapture f a x y = false) :
    y.reset = false ∧ f = 0 ∧ a = 0 ∧ x = y := by
  simpa [needsCapture,owesStop,and_assoc] using silent

def Tuning.fold : Tuning Γ → Tuning Γ
  | .physical f => .physical f.fold
  | .encoded w => .encoded w.fold

theorem Tuning.fold_eval (x : Tuning Γ) (b : Binding Γ.schema) (env : Expr.Locals Γ) :
    x.fold.eval b env = x.eval b env := by
  cases x <;> simp only [fold,eval,Expr.fold_eval]

/-- Use certified constants only for comparison. Keep the actual operands
in the logical state so a silent patch cannot change dependencies. -/
def Tone.fold (x : Carrier Γ) : Carrier Γ :=
  ⟨x.freq.fold,x.amp.fold,x.phase.fold,x.reset⟩

/-- Generator side of a parked rebind. The port and epoch still have
to authorize the rebind and only a held carrier may supply this fact. -/
def Tone.parkable (x : Carrier Γ) : Bool :=
  !x.reset && x.amp.fold == .lit .zero

theorem Tone.parkable_sound {x : Carrier Γ} (ok : x.parkable)
    (b : Binding Γ.schema) (env : Expr.Locals Γ) :
    x.reset = false ∧ x.amp.eval b env = .ok .zero := by
  simp only [parkable,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
  rw [← Expr.fold_eval,ok.2]
  exact ⟨ok.1,rfl⟩

def Tone.dirty (x y : Carrier Γ) : Bool :=
  needsCapture 0 0 x.fold y.fold

theorem Tone.omit_sound {x y : Carrier Γ} (h : x.dirty y = false) (b : Binding Γ.schema)
    (env : Expr.Locals Γ) :
    y.reset = false ∧ x.freq.eval b env = y.freq.eval b env ∧
    x.amp.eval b env = y.amp.eval b env ∧ x.phase.eval b env = y.phase.eval b env := by
  obtain ⟨reset,_,_,same⟩ := needsCapture_omit (x := x.fold) (y := y.fold) (f := 0) (a := 0) h
  refine ⟨reset,?_⟩
  let eval (z : Carrier Γ) :=
    (z.freq.eval b env,z.amp.eval b env,z.phase.eval b env)
  have e := congrArg eval same
  simpa only [eval,fold,Tuning.fold_eval,Expr.fold_eval,Prod.mk.injEq] using e

/-- The floor magnitude is a cumulative admission obligation. Keep
the safety class, return policy, calibration and all other wiring.
Both transfer and its witnesses use this same identity. -/
def carrierId (c : RfChan r) : RfChan r :=
  match c.safety with
  | .keepNominal _ dt => {c with safety := .keepNominal .zero dt}
  | .muteOnStop => c

theorem carrierId_floor (c : RfChan r) (lo hi : Amp) (dt : Option Duration) :
    carrierId {c with safety := .keepNominal lo dt} =
      carrierId {c with safety := .keepNominal hi dt} := rfl

def Tone.linear (x : Carrier Γ) (dst : LinearTarget (Tuning Γ) (Expr Γ .amplitude)) : Carrier Γ :=
  let (freq,amp) := dst.resolve x.freq x.amp
  ⟨freq,amp,x.phase,false⟩

/-- Transfer on a source path after validation. Only an idempotent patch
can be omitted. A full set, synchronization edge or ramp finish is observable.
An inherited unknown cannot justify an omission. -/
def Op.transfer (op : Op r (Expr Γ)) (s : Facts r Γ) : Facts r Γ × Bool := Id.run do
  let next := s.invalidate op.access.wires
  match op with
  | .ttl c v => return (next.insert c.endpoint (.ttl v), true)
  | .dac c v => return (next.insert c.endpoint (.dac v), true)
  | .rf c (.gate on _) => return (next.insert (.rwgPdm c.board c.port) (.gate on), true)
  | .rf c action =>
    let key := WireEndpoint.generator c.board c.sbg
    let prior := (s.lookup key).getD .unknown
    match action, prior with
    | .set f a p reset, _ => return (next.insert key (.tone (carrierId c) (.held ⟨.physical f,a,p,reset⟩)), true)
    | .setFtw f a p reset, _ => return (next.insert key (.tone (carrierId c) (.held ⟨.encoded f,a,p,reset⟩)), true)
    | .rampFtw f _, .tone prev (.held x) =>
      if prev != carrierId c then return (next, true)
      return (next.insert key (.tone (carrierId c) (.segment (x.linear (.frequency (.encoded f))))), true)
    | .update p, .tone prev (.held x) =>
      if prev != carrierId c then return (next, true)
      let y := x.patch p
      if !x.dirty y then return (s, false)
      return (next.insert key (.tone (carrierId c) (.held y)), true)
    | .ramp dst _, .tone prev (.held x) =>
      if prev != carrierId c then return (next, true)
      return (next.insert key (.tone (carrierId c) (.segment (x.linear (dst.mapM (m := Id) Tuning.physical id).run))), true)
    | .smooth f a _, .tone prev (.held x) =>
      if prev != carrierId c then return (next, true)
      return (next.insert key (.tone (carrierId c) (.segment ⟨.physical f,a,x.phase,false⟩)), true)
    | .stop (some (f,a,p)), .tone prev (.segment _) =>
      if prev != carrierId c then return (next, true)
      return (next.insert key (.tone (carrierId c) (.held ⟨.physical f,a,p,false⟩)), true)
    | .stop none, .tone prev (.segment target) | .finish, .tone prev (.segment target) =>
      if prev == carrierId c then return (next.insert key (.tone (carrierId c) (.held target)), true)
      return (next, true)
    | _, _ => return (next, true)
  | .feedback c edge => return (next.insert c.endpoint (.feedback edge), true)
  | .servo c anchor _ => return (next.insert c.endpoint (.servo anchor), true)
  | .flags i _ adc w => return (next.insert (.output i (RspControl.pin adc)) (.flags w), true)
  | .sample .. => return (next, true)

/-- A TTL write always survives transfer, even for a repeated level.
The next analysis observes the written expression on the physical pad. -/
theorem Op.ttl_transfer (c : TtlOut r) (x : Expr Γ .bit) (s : Facts r Γ) :
    let result := (Op.ttl c x).transfer s
    result.2 = true ∧ result.1.lookup (.output c.pin.board c.pin.index) = some (.ttl x) := by
  exact ⟨rfl, EndpointMap.lookup_insert (s.invalidate [c.endpoint]) c.endpoint (.ttl x)⟩

theorem Facts.invalidate_effect (s : Facts r Γ) (wires : List (WireEndpoint r))
    (j : WireEndpoint r) :
    (s.invalidate wires).lookup j =
      if wires.any (fun w => w.physicalKey == j.physicalKey) then some .unknown else s.lookup j := by
  unfold invalidate
  induction wires generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons,List.any_cons,ih]
    by_cases h : w.physicalKey = j.physicalKey
    · simp [EndpointMap.lookup,EndpointMap.insert,h,EndpointIndex.find_put]
    · simp [h,EndpointMap.lookup_insert_ne _ _ _ _ h]

/-- Characterization of *all* omissions by the source transfer. -/
theorem Op.omitted {op : Op r (Expr Γ)} {s : Facts r Γ} (h : (op.transfer s).2 = false) :
    ∃ c patch x, op = .rf c (.update patch) ∧
      s.lookup (.generator c.board c.sbg) = some (.tone (carrierId c) (.held x)) ∧
      (op.transfer s).1 = s ∧ x.dirty (x.patch patch) = false := by
  cases op with
  | rf c action =>
    cases action <;> try contradiction
    all_goals
      simp [transfer] at h
      split at h <;> simp_all
    all_goals split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i eq _ dirty
    cases h₀ : s.lookup (.generator c.board c.sbg) <;> simp [h₀] at eq
    subst_vars
    exact ⟨_,_,⟨rfl,rfl⟩,_,h₀,by simp [transfer,h₀,dirty],dirty⟩
  | _ => contradiction

theorem Op.omit_sound {op : Op r (Expr Γ)} {s : Facts r Γ} (h : (op.transfer s).2 = false) :
    ∃ c p x, op = .rf c (.update p) ∧
      s.lookup (.generator c.board c.sbg) = some (.tone (carrierId c) (.held x)) ∧
      (op.transfer s).1 = s ∧ (x.patch p).reset = false ∧
      ∀ b : Binding Γ.schema, ∀ env : Expr.Locals Γ,
        x.freq.eval b env = (x.patch p).freq.eval b env ∧
        x.amp.eval b env = (x.patch p).amp.eval b env ∧
        x.phase.eval b env = (x.patch p).phase.eval b env := by
  obtain ⟨c,p,x,opEq,known,same,dirty⟩ := omitted h
  exact ⟨c,p,x,opEq,known,same,(by simp [Tone.dirty, needsCapture, owesStop] at dirty; exact dirty.1),
    fun b env => (Tone.omit_sound dirty b env).2⟩

theorem Op.full_transfer (s : Facts r Γ) (c : RfChan r) (x : Tone Γ) :
    let result := (Op.rf c (.set x.freq x.amp x.phase x.reset)).transfer s
    result.2 = true ∧ result.1.lookup (.generator c.board c.sbg) = some (.tone (carrierId c) (.held x.carrier)) := by
  exact ⟨rfl,EndpointMap.lookup_insert (s.invalidate c.endpoints) _ _⟩

theorem Op.patch_unknown (s : Facts r Γ) (c : RfChan r) (p : Patch (Expr Γ))
    (unavailable : ∀ x, s.lookup (.generator c.board c.sbg) ≠ some (.tone (carrierId c) (.held x))) :
    (Op.rf c (.update p)).transfer s = (s.invalidate c.endpoints,true) := by
  cases h : s.lookup (.generator c.board c.sbg) with
  | none => simp [transfer,h,access]
  | some prior =>
    cases prior <;> simp [transfer,h,access] <;> try rfl
    rename_i prev state
    cases state <;> try rfl
    rename_i x
    have ne : prev ≠ carrierId c := fun eq => unavailable x (eq ▸ h)
    simp [ne]

theorem Op.live_finish (s : Facts r Γ) (c : RfChan r) (x : Carrier Γ)
    (live : s.lookup (.generator c.board c.sbg) = some (.tone (carrierId c) (.segment x))) :
    let result := (Op.rf c .finish).transfer s
    result.2 = true ∧ result.1.lookup (.generator c.board c.sbg) = some (.tone (carrierId c) (.held x)) := by
  simp [transfer,live,Id.run, pure, EndpointMap.lookup_insert]

theorem Op.ramp_transfer (s : Facts r Γ) (c : RfChan r) (x : Carrier Γ)
    (known : s.lookup (.generator c.board c.sbg) = some (.tone (carrierId c) (.held x))) (dst dt) :
    let result := (Op.rf c (.ramp dst dt)).transfer s
    result.2 = true ∧ result.1.lookup (.generator c.board c.sbg) =
      some (.tone (carrierId c) (.segment (x.linear (dst.mapM (m := Id) Tuning.physical id).run))) := by
  simp [transfer,known,Id.run, pure, EndpointMap.lookup_insert]


/-- Reconstruct a full command from the post-transfer state. The physical
and encoded frequency forms have different units. An absent, clobbered
or moving input never supplies a patch operand. -/
def Tone.command (x : Carrier Γ) : ToneOp (Expr Γ) :=
  match x.freq with
  | .physical f => .set f x.amp x.phase x.reset
  | .encoded w => .setFtw w x.amp x.phase x.reset

def Op.resolveEntry (op : Op r (Expr Γ)) (s : Facts r Γ) {after : Facts r Γ}
    (_step : after = (op.transfer s).1) :
    Except String {cmd : Op r (Expr Γ) // cmd.board = op.board ∧
      cmd.access.gpioRead = op.access.gpioRead} :=
  match op with
  | .rf c (action@(.update _)) | .rf c (action@(.stop (some _))) =>
    match after.lookup (.generator c.board c.sbg) with
    | some (.tone _ (.held x)) =>
      .ok ⟨.rf c x.command,rfl,by
        cases x with
        | mk f a p reset => cases f <;> rfl⟩
    | _ => match action with
      | .update _ => .error "unknown RF tone or nonsteady patch entry"
      | _ => .error "stop without an open segment"
  | .rf c (a@(.ramp ..)) | .rf c (a@(.rampFtw ..)) | .rf c (a@(.smooth ..)) =>
    match after.lookup (.generator c.board c.sbg) with
    | some (.tone _ (.segment _)) => .ok ⟨.rf c a,rfl,by cases a <;> rfl⟩
    | _ => .error "unknown RF tone or nonsteady ramp entry"
  | .rf c .finish | .rf c (.stop none) =>
    match after.lookup (.generator c.board c.sbg) with
    | some (.tone _ (.held _)) => .ok ⟨.rf c .finish,rfl,rfl⟩
    | _ => .error "unknown RF tone or finish without a moving entry"
  | other => .ok ⟨other,rfl,rfl⟩

theorem Op.patch_requires_steady {c : RfChan r} {p : Patch (Expr Γ)} {s : Facts r Γ}
    (unavailable : ∀ x, s.lookup (.generator c.board c.sbg) ≠ some (.tone (carrierId c) (.held x))) :
    let op := Op.rf c (.update p)
    op.resolveEntry s rfl = .error "unknown RF tone or nonsteady patch entry" := by
  simp [patch_unknown s c p unavailable,resolveEntry,Facts.invalidate_effect,access,RfChan.endpoints]

theorem Op.patch_resolved (c : RfChan r) (p : Patch (Expr Γ)) (s : Facts r Γ) (x : Carrier Γ)
    (prior : s.lookup (.generator c.board c.sbg) = some (.tone (carrierId c) (.held x))) :
    let op := Op.rf c (.update p)
    ∃ out, op.resolveEntry s rfl = .ok out ∧
      out.val = .rf c (if x.dirty (x.patch p) then x.patch p else x).command := by
  cases clean : x.dirty (x.patch p) <;>
    simp [resolveEntry,transfer,prior,Id.run,pure,clean,EndpointMap.lookup_insert]

theorem Op.moving_rejects_restart (c d : RfChan r) (s : Facts r Γ) (x : Carrier Γ)
    (live : s.lookup (.generator c.board c.sbg) = some (.tone d (.segment x))) (dst w dt) :
    (Op.rf c (.ramp dst dt)).resolveEntry s rfl = .error "unknown RF tone or nonsteady ramp entry" ∧
    (Op.rf c (.rampFtw w dt)).resolveEntry s rfl = .error "unknown RF tone or nonsteady ramp entry" := by
  simp [resolveEntry,transfer,live,Facts.invalidate_effect,access,RfChan.endpoints]

theorem Op.smooth_entry (s : Facts r Γ) (c : RfChan r) (f a dt) :
    let op := Op.rf c (.smooth f a dt)
    (op.resolveEntry s rfl).isOk = true ↔
      ∃ x, s.lookup (.generator c.board c.sbg) = some (.tone (carrierId c) (.held x)) := by
  generalize prior : s.lookup (.generator c.board c.sbg) = entry
  cases entry with
  | none => simp [resolveEntry,transfer,prior,Facts.invalidate_effect,access,RfChan.endpoints,
      Except.isOk,Except.toBool]
  | some v =>
    cases v <;> try simp [resolveEntry,transfer,prior,Facts.invalidate_effect,access,RfChan.endpoints,
      Except.isOk,Except.toBool]
    rename_i prev mode
    cases mode <;> by_cases h : prev = carrierId c <;>
      simp_all [Id.run,pure,EndpointMap.lookup_insert,Facts.invalidate_effect]

theorem Op.steady_rejects_finish (c d : RfChan r) (s : Facts r Γ) (x : Carrier Γ)
    (known : s.lookup (.generator c.board c.sbg) = some (.tone d (.held x))) :
    (Op.rf c .finish).resolveEntry s rfl = .error "unknown RF tone or finish without a moving entry" := by
  simp [resolveEntry,transfer,known,Facts.invalidate_effect,access,RfChan.endpoints]

theorem Op.stop_target (c : RfChan r) (s : Facts r Γ) (x : Carrier Γ)
    (live : s.lookup (.generator c.board c.sbg) = some (.tone (carrierId c) (.segment x)))
    (f a p) :
    ∃ out, (Op.rf c (.stop (some (f,a,p)))).resolveEntry s rfl = .ok out ∧
      out.val = .rf c (.set f a p false) := by
  simp [resolveEntry,transfer,live,Id.run,pure,EndpointMap.lookup_insert,Tone.command]

theorem Op.steady_rejects_stop (c d : RfChan r) (s : Facts r Γ) (x : Carrier Γ)
    (known : s.lookup (.generator c.board c.sbg) = some (.tone d (.held x))) (t) :
    ((Op.rf c (.stop t)).resolveEntry s rfl).isOk = false := by
  cases t <;> simp [resolveEntry,transfer,known,Facts.invalidate_effect,access,RfChan.endpoints,
    Except.isOk,Except.toBool]

theorem Tone.patch_literal (t : StaticTone) (p : TonePatch) :
    (literal t).patch ⟨p.freq?.map .lit,p.amp?.map .lit,p.phase?.map .lit,p.phaseReset?⟩ =
      literal ((Patch.ofConcrete p).resolve id StaticTone.mk t.freq t.amp t.phase t.phaseReset) := by
  cases p with
  | mk f a phase reset =>
    cases f <;> cases a <;> cases phase <;> rfl

/-- The concrete adapter supplies a single held lane. Only this key
can affect transfer or omission of a patch on that lane. -/
def heldLane (c : RfChan r) (t : StaticTone) : Facts r {schema := Schema.empty} :=
  EndpointMap.insert {} (.generator c.board c.sbg) (.tone (carrierId c) (.held (.literal t)))

def literalEdit (c : RfChan r) (p : TonePatch) : Op r (Expr {schema := Schema.empty}) :=
  .rf c (.update ⟨p.freq?.map .lit,p.amp?.map .lit,p.phase?.map .lit,p.phaseReset?⟩)

theorem literalEdit_local (s : Facts r {schema := Schema.empty}) (c : RfChan r)
    (t : StaticTone) (p : TonePatch)
    (prior : s.lookup (.generator c.board c.sbg) = some (.tone (carrierId c) (.held (.literal t)))) :
    let run := fun st =>
      let out := (literalEdit c p).transfer st
      (out.1.lookup (.generator c.board c.sbg),out.2)
    run s = run (heldLane c t) := by
  simp [literalEdit,Op.transfer,heldLane,prior,EndpointMap.lookup_insert,Id.run,pure]
  split <;> simp [prior,EndpointMap.lookup_insert]

/-- Consume the selected value and keep bit together. Neither the
concrete adapter nor its caller applies a second field inheritance rule. -/
def applyEdit (c : RfChan r) (t : StaticTone) (p : TonePatch) : Except String (StaticTone × Bool) := do
  let out := (literalEdit c p).transfer (heldLane c t)
  let some (.tone _ (.held ⟨.physical (.lit f),.lit a,.lit phase,reset⟩)) :=
    out.1.lookup (.generator c.board c.sbg) | throw "literal RF patch lost its concrete carrier"
  return (⟨f,a,phase,reset⟩,out.2)

theorem applyEdit_spec (c : RfChan r) (t : StaticTone) (p : TonePatch) :
    let y := (Patch.ofConcrete p).resolve id StaticTone.mk t.freq t.amp t.phase t.phaseReset
    let keep := (Tone.literal t).dirty (.literal y)
    applyEdit c t p = .ok (if keep then y else t,keep) := by
  simp [applyEdit,literalEdit,Op.transfer,heldLane,EndpointMap.lookup_insert,Id.run,pure,
    Tone.patch_literal t p,Except.pure]
  cases (Tone.literal t).dirty (Tone.literal
    ((Patch.ofConcrete p).resolve id StaticTone.mk t.freq t.amp t.phase t.phaseReset)) <;>
      simp [EndpointMap.lookup_insert,Tone.literal]

end CatSeq.Source
