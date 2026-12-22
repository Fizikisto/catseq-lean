import Conversion.CatSeqToRTMQ.Host.Intent

namespace CatSeq.Source.RF
open RTMQ.Spec RTMQ.IR Template BoardSelection
variable {r : Rig} {s : Schema} {caps : RwgCaps}

def axes (b : Binding s) (x : Capture s) : Axes :=
  (x.freqState.eval b,x.ampState.eval b)

/-- The state of a bound lane is determined by the previously committed
axes and the actual write, even when a coefficient is selected at bind. -/
def record (prior : Option Axes) (w : ToneSpec) : Axes :=
  ((prior.map Prod.fst |>.getD {}).record (some (w.ft0,w.pof)) w.fte,
   (prior.map Prod.snd |>.getD {}).record (some (0,w.ap0)) w.ape)

def form (prior : Option Axes) (x selected : Capture s) (b : Binding s) (word : ToneSpec) :=
  word = payload x.caps prior x.reset (x.ftw.eval b) (x.ap0.eval b) (x.pof.eval b)
    (x.frequency.map (·.eval b)) (x.amplitude.map (·.eval b)) ∧
  axes b selected = record prior word

theorem static_form {c : RfChan r} {t : Tone {schema := s}} {x}
    (h : compileTone c t = .ok x) (b : Binding s) : form none x x b (x.concrete b) := by
  unfold compileTone at h
  repeat' obtain ⟨_,_,h⟩ := Block.bind_ok h
  simp only at h
  split at h <;> try contradiction
  cases h
  constructor
  · simp [Capture.concrete,payload,axisWord,Capture.reloadF,Capture.reloadA,SbgAxis.resolve,
      SbgAxis.step,SbgAxis.record,captureControl]
  · rfl

theorem linear_form {c : RfChan r} {t u : Tone {schema := s}} {dt x}
    (h : compileLinear c t u dt = .ok x) (b : Binding s) : form none x x b (x.concrete b) := by
  unfold compileLinear at h
  obtain ⟨_,_,h⟩ := Block.bind_ok h
  dsimp only at h
  split at h <;> try contradiction
  obtain ⟨base,hb,h⟩ := Block.bind_ok h
  repeat' obtain ⟨_,_,h⟩ := Block.bind_ok h
  rename_i freq _ _ amp _ _ _ _
  cases h
  unfold compileTone at hb
  repeat' obtain ⟨_,_,hb⟩ := Block.bind_ok hb
  simp only at hb
  split at hb <;> try contradiction
  cases hb
  cases freq <;> cases amp <;> constructor <;> first | rfl | simp [Capture.concrete,
    payload,axisWord,Capture.reloadF,Capture.reloadA,SbgAxis.resolve,SbgAxis.step,SbgAxis.record,
    captureControl,Capture.reload,Capture.freqBase,Capture.ampBase,Operand.zipWith,Operand.fixed,Operand.map]

theorem warm_form (x p : Capture s) (b : Binding s) :
    form (some (axes b p)) x (x.after p) b ((x.after p).concrete b) := by
  unfold form
  simp only [Capture.concrete,Capture.after,Capture.reloadF,Capture.reloadA,Option.map_some]
  cases x.frequency <;> cases x.amplitude <;> exact ⟨rfl,rfl⟩

abbrev Scene (r : Rig) (s : Schema) := Facts r {schema := s}
abbrev Lanes := Fin 128 → Option Axes

def staticAction : ToneOp (Expr {schema := s}) → Bool
  | .set .. | .update _ | .stop .. | .finish => true
  | _ => false

private theorem own {c d : RfChan r} {before after : Scene r s} {op t}
    (move : Advances before (.rf c op) after) (static : staticAction op)
    (known : after.lookup (.generator c.board c.sbg) = some (.tone d (.held t))) :
    d = carrierId c := by
  unfold Advances at move
  cases op <;> try contradiction
  all_goals simp [Op.transfer,Id.run,pure] at move
  all_goals repeat' split at move
  all_goals try simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, and_true] at move
  all_goals try contradiction
  all_goals rw [← move] at known
  all_goals simp [EndpointMap.lookup_insert,Facts.invalidate_effect,Op.access,RfChan.endpoints] at known
  all_goals exact known.1.symm
private theorem rampOwn {c d e : RfChan r} {before after : Scene r s} {dst dt t u}
    (move : Advances before (.rf c (.ramp dst dt)) after)
    (known : before.lookup (.generator c.board c.sbg) = some (.tone d (.held t)))
    (endFact : after.lookup (.generator c.board c.sbg) = some (.tone e (.segment u))) :
    d = carrierId c ∧ e = carrierId c := by
  simp [Advances,Op.transfer,known,Id.run,pure] at move
  split at move
  · simp only [Prod.mk.injEq,and_true] at move
    rw [← move,EndpointMap.lookup_insert] at endFact
    cases endFact
    exact ⟨by assumption,rfl⟩
  · simp only [Prod.mk.injEq,and_true] at move
    rw [← move] at endFact
    simp [Facts.invalidate_effect,Op.access,RfChan.endpoints] at endFact

inductive Target (c : RfChan r) (b : Binding s) (before after : Scene r s)
    (prior : Option Axes) : ToneOp (Expr {schema := s}) → ToneSpec → Prop where
  | steady {op x f a p} (static : staticAction op)
      (fact : after.lookup (.generator c.board c.sbg) = some (.tone (carrierId c) (.held (Tone.carrier x))))
      (base : BaseAt c x b f a p) :
      Target c b before after prior op (payload c.caps prior x.reset f a p none none)
  | ramp {x y f a p df da}
      (start : before.lookup (.generator c.board c.sbg) = some (.tone (carrierId c) (.held (Tone.carrier x))))
      (finish : after.lookup (.generator c.board c.sbg) = some (.tone (carrierId c) (.segment (Tone.carrier y))))
      (base : BaseAt c x b f a p)
      (slope : LinearAt c x y dt b df da) :
      Target c b before after prior (.ramp dst dt) (payload c.caps prior false f a p df da)

def lanes (b : Binding s) (before : BoardCarry r s) : Lanes :=
  fun j => (before.lanes[j]?).map (axes b)

theorem value {c : RfChan r} (before : BoardCarry r s) {x : Capture s}
    (b : Binding s) (h : form none x x b (x.concrete b)) :
    form (lanes b before c.sbg) x (sparse before c x) b ((sparse before c x).concrete b) := by
  unfold lanes sparse
  cases before.lanes[c.sbg]? with
  | none => exact h
  | some p => exact warm_form _ _ _

private theorem physical_carrier {t : Carrier Γ} {x : Tone Γ} :
    t.physical = .ok x ↔ t = x.carrier := by
  obtain ⟨f,a,p,r⟩ := t
  obtain ⟨g,b,q,z⟩ := x
  cases f <;> simp [Tone.physical,Tone.carrier]

theorem target {c : RfChan r} {before : BoardCarry r s} {x : Capture s} {after action}
    (b : Binding s)
    (move : Advances before.facts (.rf c action) after)
    (ok : capture c before.facts after action = .ok x) :
    x.lane = c.sbg ∧ axes b (sparse before c x) = record (lanes b before c.sbg) ((sparse before c x).concrete b) ∧
      Target c b before.facts after
      (lanes b before c.sbg) action ((sparse before c x).concrete b) := by
  have steady {t : Tone {schema := s}} {old}
      (static : staticAction action)
      (known : after.lookup (.generator c.board c.sbg) = some (.tone old (.held t.carrier)))
      (h : compileTone c t = .ok x) :
      x.lane = c.sbg ∧ axes b (sparse before c x) = record (lanes b before c.sbg) ((sparse before c x).concrete b) ∧
      Target c b before.facts after
        (lanes b before c.sbg) action ((sparse before c x).concrete b) := by
    obtain ⟨lane,reset,base⟩ := static_base h b
    obtain ⟨caps,_,f,a,_⟩ := static_controls h
    obtain ⟨val,eq⟩ := value (c := c) before b (static_form h b)
    refine ⟨lane,eq,?_⟩
    rw [val,caps,reset,f,a]
    have eq := own move static known
    subst old
    exact .steady static known base
  unfold capture at ok
  obtain ⟨input,step,ok⟩ := Block.bind_ok ok
  cases action <;> simp only [Facts.captureInput,bind,Except.bind,pure,Except.pure] at step
  all_goals repeat' first | contradiction | (split at step)
  all_goals cases step <;> simp only [bind,Except.bind] at ok
  all_goals repeat' first | contradiction | (split at ok)
  all_goals simp only [physical_carrier,Fact.segment_iff,Fact.held_iff] at *
  all_goals subst_vars
  all_goals try exact steady rfl (by assumption) ok
  obtain ⟨lane,reset,base,slope⟩ := linear_base ok b
  obtain ⟨val,eq⟩ := value (c := c) before b (linear_form ok b)
  refine ⟨lane,eq,?_⟩
  rw [val,(linear_controls ok).1,reset]
  have matchOwners {d e t u dst dt} (step : Advances before.facts (.rf c (.ramp dst dt)) after)
      (first : before.facts.lookup (.generator c.board c.sbg) = some (.tone d (.held t)))
      (last : after.lookup (.generator c.board c.sbg) = some (.tone e (.segment u))) :=
    rampOwn step first last
  obtain ⟨first,last⟩ := matchOwners move (by assumption) (by assumption)
  subst_vars
  exact .ramp (by assumption) (by assumption) base slope

abbrev InputAt (r : Rig) (s : Schema) := UserEvent r {schema := s} × Duration

def due (i : BoardId r) (t : Duration) (op : Op r (Expr {schema := s})) : Int :=
  t.cycles - r.boards[i].trigSkew - r.boards[i].outputDelay op.access.channel -
    op.access.pathDelay.cycles

def change (xs : Lanes) (j : Fin 128) (v : Axes) : Lanes :=
  fun lane => if j = lane then some v else xs lane

inductive Edit (i : BoardId r) (b : Binding s) (rest : List (InputAt r s)) (facts : Scene r s) (xs : Lanes) :
    InputAt r s → Scene r s → Lanes → List (Int × Intent) → Prop where
  | skip (away : owner e ≠ some i) : Edit i b rest facts xs (e,t) facts xs []
  | anchor (op : Op r (Expr {schema := s})) (here : op.board = i) (state : Advances facts op after)
      (resolved : CaptureRole.input op after = some cmd) (input : CaptureRole.base cmd)
      (covered : ∃ next left right, rest = left ++ (.device next,t) :: right ∧
        (∀ x ∈ left, CaptureRole.Transparent cmd after x.1) ∧
        CaptureRole.lane cmd next ∧ CaptureRole.ramp next) :
      Edit i b rest facts xs (.device op,t) after xs []
  | silent {c : RfChan r} (here : c.board = i)
      (known : facts.lookup (.generator c.board c.sbg) = some (.tone (carrierId c) (.held x)))
      (same : x.dirty (x.patch p) = false)
      (equal : ∀ env, (x.patch p).reset = false ∧
        x.freq.eval b env = (x.patch p).freq.eval b env ∧ x.amp.eval b env = (x.patch p).amp.eval b env ∧
        x.phase.eval b env = (x.patch p).phase.eval b env) :
      Edit i b rest facts xs (.device (.rf c (.update p)),t) facts xs []
  | gate {c : RfChan r} (here : c.board = i) (on : Bool) (kind : GateEntry)
      (state : Advances facts (.rf c (.gate on kind)) after) :
      Edit i b rest facts xs (.device (.rf c (.gate on kind)),t) after xs
        [(due (s := s) i t (.rf c (.gate on kind)),⟨.pdmWrite (pdmValue c.port on),portMask c.port,[]⟩)]
  | tone {c : RfChan r} {value : ToneSpec} (here : c.board = i) (a : ToneOp (Expr {schema := s}))
      (state : Advances facts (.rf c a) after)
      (target : Target c b facts after (xs c.sbg) a value) :
      Edit i b rest facts xs (.device (.rf c a),t) after (change xs c.sbg (record (xs c.sbg) value))
        [(due i t (.rf c a),⟨.rwgCommit (1 <<< c.port.val) 0 0 0,0,[(c.sbg,value)]⟩)]

inductive Requests (i : BoardId r) (b : Binding s) :
    Scene r s → Lanes → List (InputAt r s) → List (Int × Intent) → Prop where
  | done : Requests i b facts xs [] []
  | next (one : Edit i b es facts xs e next ys here)
      (tail : Requests i b next ys es later) :
      Requests i b facts xs (e :: es) (here ++ later)

theorem due_eq (i : BoardId r) (b : Binding s) (t : Time s) (op : DeviceOp r s)
    (p : BoardOp r.boards[i].kind) :
    ((drive i t op.access p).issue.eval b).cycles = due i (t.eval b) op := by
  have h := drive_calibrated i t op.access p b
  unfold due
  omega

theorem clean_start (state : State r s) (op : DeviceOp r s) :
    establish {} state op = (state.carry,0) := by
  cases op <;> try rfl
  rename_i c act
  cases act <;> try rfl
  simp [establish,Wiring.establish,parking,Fact.held?,EndpointMap.lookup,EndpointIndex.find]

end CatSeq.Source.RF
