import Pipeline.RTMQ.Host.Actions

open CatSeq
namespace Pipeline.RTMQ.Host.Coherent.Response
open RTMQ.Spec RTMQ.IR RTMQ.Lowering ImageReplay IslandScheduler Servo

/-- A floating coefficient can only observe a varying input through an
    external MUA sample. Only those explicitly sampled buses must hold.
    Anchor reads, including dynamic route sources, remain timed. -/
def Stable (x : RspState) (d : DspSetting) :=
  let w := d.value &&& rspFieldMask d.reg.addr
  let src := w.extractLsb' 20 6
  d.reg = .muaInput → w >>> 28 = 0 → src ≠ 0 →
    ∀ t, x.dspInput t src = x.dspInput 0 src

def Hold (x : RspState) (sites : Sites) :=
  ∀ site ∈ sites, ∀ i a ds, site.2.op = .peripheral (.servo i a ds) →
    ∀ d ∈ ds, Stable x d

def field (i : Fin 2) (x : RspState) (d : DspSetting) :=
  {x with lanes := (Rsp.setting x 0 i d).lanes}

def staged (x : RspState) : Loaded → RspState
  | .idle => x
  | .fields i ds d => (ds ++ [d]).foldl (field i) x

def view (x : RspState) := {x with configTrace := []}

variable {i : Fin 2} {d : DspSetting} {ds : List DspSetting}
  {x : RspState} {q : Loaded} {sites : Sites}

theorem hold_next (first : First sites i (q.writes ++ d::ds)) (hold : Hold x sites) :
    Stable x d := by
  generalize eq : q.writes ++ d::ds = writes at first
  induction first with
  | skip _ _ ih => exact ih (fun _ hs => hold _ (.tail _ hs)) eq
  | servo => exact hold _ (.head _) _ _ _ rfl d (eq ▸ List.mem_append_right _ (.head _))

theorem stable_field (h : Stable x d) (i : Fin 2) (t : Nat) :
    view (Rsp.setting x t i d) = field i (view x) d := by
  let w := d.value &&& rspFieldMask d.reg.addr
  have same : Rsp.configure x t x.lanes[i] d.reg w =
      Rsp.configure (view x) 0 x.lanes[i] d.reg w := by
    have read (m : d.reg = .muaInput) (top : w >>> 28 = 0) :
        Rsp.bus x t w = Rsp.bus (view x) 0 w := by
      by_cases n : w.extractLsb' 20 6 = 0
      · simp [Rsp.bus,n]
      have stable : x.dspInput t (w.extractLsb' 20 6) = x.dspInput 0 (w.extractLsb' 20 6) := h m top n t
      simp only [Rsp.bus,view,stable];rfl
    generalize e : d.reg = r
    cases r <;> try rfl
    all_goals try (simp only [Rsp.configure];rfl)
    simp only [Rsp.configure]
    split
    · rename_i ok
      rw [read e (beq_iff_eq.mp ok)]
    rfl
  unfold field Rsp.setting
  dsimp only [view] at same ⊢
  rw [same]

theorem staged_input (x : RspState) (q : Loaded) :
    (staged x q).dspInput = x.dspInput := by
  have all (i : Fin 2) (ds : List DspSetting) (z : RspState) :
      (ds.foldl (field i) z).dspInput = z.dspInput := by
    induction ds generalizing z with
    | nil => rfl
    | cons _ _ ih => rw [List.foldl_cons,ih];rfl
  cases q with
  | idle => rfl
  | fields => exact all _ _ _


theorem previous (ok : q.accepts i) (x : RspState) :
    staged x q = q.writes.foldl (field i) x := by
  cases q with
  | idle => rfl
  | fields j => change i = j at ok;subst i;rfl

theorem advance {state : RspState}
    (same : view state = staged x q) (ok : q.accepts i) (constant : Stable x d) (t : Nat) :
    view (Rsp.setting state t i d) = staged x (.fields i q.writes d) := by
  have inp : state.dspInput = x.dspInput := by
    change (view state).dspInput = _
    rw [same,staged_input]
  have stable : Stable state d := by unfold Stable;rw [inp];exact constant
  rw [stable_field stable,same,previous ok]
  simp [staged]

theorem through_dac (x : RspState) (q : Loaded) (t : Nat) (i : Fin 6) (v : BitVec 20) :
    Rsp.dac (staged x q) t i v = staged (Rsp.dac x t i v) q := by
  have one (z : RspState) (ds : List DspSetting) (j : Fin 2) :
      Rsp.dac (ds.foldl (field j) z) t i v = ds.foldl (field j) (Rsp.dac z t i v) := by
    induction ds generalizing z with
    | nil => rfl
    | cons d ds ih =>
      rw [List.foldl_cons,ih,List.foldl_cons]
      have eq : Rsp.dac (field j z d) t i v = field j (Rsp.dac z t i v) d := by
        unfold Rsp.dac
        dsimp only
        split <;> rfl
      rw [eq]
  cases q with
  | idle => rfl
  | fields => exact one _ _ _

theorem through_flags (x : RspState) (q : Loaded) (t : Nat) (adc : Bool) (v : Word) :
    Rsp.flags (staged x q) t adc v = staged (Rsp.flags x t adc v) q := by
  have one (z : RspState) (ds : List DspSetting) (j : Fin 2) :
      Rsp.flags (ds.foldl (field j) z) t adc v = ds.foldl (field j) (Rsp.flags z t adc v) := by
    induction ds generalizing z with
    | nil => rfl
    | cons d ds ih =>
      rw [List.foldl_cons,ih,List.foldl_cons]
      have eq : Rsp.flags (field j z d) t adc v = field j (Rsp.flags z t adc v) d := by
        cases adc <;> rfl
      rw [eq]
  cases q with
  | idle => rfl
  | fields => exact one _ _ _


inductive Observe (x : RspState) (t : Nat) : RspOp → RspState → Output → Prop where
  | dac : Observe x t (.dacInp j v) (Rsp.dac x t j v) (.dac j.val (v.zeroExtend 32))
  | flags : Observe x t (RspOp.control adc v) (Rsp.flags x t adc v)
      (if adc then .extAdc (v &&& 0xfff00003) else .extDds (v &&& 0x3fffffff))
  | latch {j : Fin 2} {a : ServoAnchor} {settings : List DspSetting} :
      Observe x t (.servo j a settings) (Rsp.latch (settings.foldl (field j) x) t j a)
        (let y := Rsp.latch (settings.foldl (field j) x) t j a
         match a with
        | .route _ => .route j.val a.value y.lanes
        | _ => .gate j.val a.value y.lanes)

def active (q : Loaded) := match q with
  | .idle => servoLive 0 none
  | .fields j _ d => servoLive j (some (rspSelector d.reg.addr))

theorem start : active .idle = free := by
  funext _ _ _
  simp [active,servoLive,free]

theorem selector (ok : q.accepts i) : active q = servoLive i q.owner := by
  cases q with
  | idle => funext _ _ _;simp [active,Loaded.owner,servoLive]
  | fields j => change i = j at ok;subst i;rfl

theorem distinct (q : Loaded) : ∃ j, active q = servoLive j q.owner ∧ q.owner ≠ some dacInpAddr := by
  cases q with
  | idle => exact ⟨_,rfl,by decide⟩
  | fields i ds d =>
    refine ⟨i,rfl,?_⟩
    simp only [Loaded.owner]
    generalize d.reg = reg
    cases reg <;> decide

private theorem latch_view (x : RspState) (t : Nat) (i : Fin 2) (a : ServoAnchor) :
    view (Rsp.latch x t i a) = Rsp.latch (view x) t i a := by cases a <;> rfl

private theorem input {y : RspState} {op t o}
    (h : Observe x t op y o) : y.dspInput = x.dspInput := by
  cases h with
  | dac => unfold Rsp.dac;split <;> rfl
  | flags => unfold Rsp.flags;split <;> rfl
  | @latch j a settings =>
    change (settings.foldl (field j) x).dspInput = _
    induction settings generalizing x with
    | nil => rfl
    | cons d ds ih => rw [List.foldl_cons,ih]; rfl


def transactionWords (op : RspOp) :=
  trailer (op.lower 19) ++ [(op.lower 19).issue]

theorem commit {op : RspOp} {u : Loaded} {state : RspState}
    (same : view state = staged x q) (done : Finish q op u) (t : Nat) :
    ∃ y next o, Observe x t op y o ∧ view next = staged y u ∧
      Action ((t : Int) - (trailer (op.lower 19)).length) (transactionWords op)
        state next (active q) (active u) [⟨t,o⟩] := by
  cases done with
  | plain passive =>
    cases passive with
    | @dac j v =>
      obtain ⟨bank,sel,ne⟩ := distinct q
      refine ⟨_,Rsp.dac state t j v,_,.dac,?_,?_⟩
      · rw [← through_dac,← same]
        unfold Rsp.dac;split <;> rfl
      rw [sel]
      exact Action.dac state t j v 19 bank q.owner ne
    | @adc v =>
      refine ⟨_,Rsp.flags state t true v,_,.flags (adc := true),?_,?_⟩
      · rw [← through_flags,← same];rfl
      exact Action.flags state t true v 19 _
    | @dds v =>
      refine ⟨_,Rsp.flags state t false v,_,.flags (adc := false),?_,?_⟩
      · rw [← through_flags,← same];rfl
      exact Action.flags state t false v 19 _
  | @servo i a l accept =>
    refine ⟨_,Rsp.latch state t i a,_,.latch,?_,?_⟩
    · rw [latch_view,same,previous accept];rfl
    have lane := congrArg RspState.lanes (latch_view state t i a)
    rw [same,previous accept] at lane
    have words : transactionWords (.servo i a q.writes) =
        selectBank a.addr i.val :: compactWrite a.addr a.value := by
      change trailer (RspOp.servoPlan i a q.writes) ++ _ = _
      rw [trailer_words]
      unfold compactWrite
      split <;> rfl
    dsimp only
    rw [words,start,← lane]
    change Action ((t : Int) - (trailer (RspOp.servoPlan i a q.writes)).length) _ _ _ _ _ _
    have len : (trailer (RspOp.servoPlan i a q.writes)).length =
        (compactWrite a.addr a.value).length := by
      rw [trailer_words];unfold compactWrite;split <;> rfl
    rw [len]
    exact Action.latch state t i a _

theorem hold_after {y : RspState} {op t o} {first} (hold : Hold x (first::sites))
    (h : Observe x t op y o) : Hold y sites := by
  intro s hs i a ds eq d hd
  unfold Stable
  rw [input h]
  exact hold _ (.tail _ hs) i a ds eq d hd

theorem prepare {state : RspState} (same : view state = staged x q)
    (ok : q.accepts i) (constant : Stable x d) (atTime : Int) (pos : 0 ≤ atTime) :
    let words := (servoAtoms i q.owner [d]).flatten
    ∃ next, view next = staged x (.fields i q.writes d) ∧
      Action atTime words state next (active q) (active (.fields i q.writes d)) [] := by
  intro words
  let t := (atTime + words.length - 1).toNat
  refine ⟨_,advance same ok constant t,?_⟩
  have len : 0 < words.length := by
    unfold words
    simp only [servoAtoms,List.flatten_cons,List.flatten_nil,List.append_nil]
    unfold compactWrite
    split <;> split <;> simp [writeWord]
  have act := Action.setting state i d q.owner t
  change Action ((t : Int)+1-words.length) words _ _ _ _ _ at act
  rw [show (t : Int)+1-words.length = atTime by unfold t;omega] at act
  rw [selector ok]
  exact act

end Pipeline.RTMQ.Host.Coherent.Response
