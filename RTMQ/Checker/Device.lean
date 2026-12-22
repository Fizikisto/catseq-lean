import RTMQ.Checker.History
import RTMQ.Conversion.BoardToSchedule.Peripheral

namespace RTMQ.Lowering.ImageReplay
open RTMQ.Spec RTMQ.IR CoreDefs

/-- Preparation may be interrupted by other scheduled work. Each step
below is a contiguous fragment with no externally visible commit. -/
inductive Silent (k : BoardKind) (im : Array Word) :
    List Instr → Machine k → Machine k → Prop where
  | nil : Silent k im [] s s
  | step {s u v : Machine k} (fetch : im[s.pc]?.bind decode = some op)
      (run : fetchStep im s = some u)
      (quiet : outputs s.wallClock s.toCoreState op k u.ext.board = .ok #[])
      (rest : Silent k im xs u v) : Silent k im (op :: xs) s v

theorem Silent.thenIssue {k : BoardKind} {s u v : Machine k}
    (setup : Silent k im xs s u) (fetch : im[u.pc]?.bind decode = some op)
    (run : fetchStep im u = some v)
    (event : outputs u.wallClock u.toCoreState op k v.ext.board = .ok events) :
    Observed k im (xs.length+1) s v events.toList := by
  induction setup with
  | nil => simpa using Observed.step (k := k) fetch run event .nil
  | step f h q _ ih =>
    rw [List.length_cons]
    exact Observed.step f h q (ih fetch run event)

private theorem gpio {core : CoreState} {g out : Gpio}
    (h : gpioPut core g ttlAddr m v pins owned = some out) :
    out = {g with ttl := v,trace := ⟨core.wallClock,ttlAddr,m,v,none⟩ :: g.trace} := by
  simp [gpioPut,recordCommit,Option.bind_eq_some_iff,guard] at h
  obtain ⟨_,_,_,⟨_,rfl⟩,rfl⟩ := h
  rfl

theorem master_put (c : CoreState) (b u : MasterState) (m v : Word)
    (h : BoardIO.put c b ttlAddr m (masked b.ttl m v) = some u) :
    u = {b with ttl := masked b.ttl m v,trace :=
      ⟨c.wallClock,ttlAddr,m,masked b.ttl m v,none⟩ :: b.trace} := by
  change ((gpioPut c b.toGpio ttlAddr m (masked b.ttl m v) (-1) 0).bind
    fun g => some {b with toGpio := g}) = _ at h
  obtain ⟨g,ok,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  rw [gpio ok]

theorem rwg_put (c : CoreState) (b u : RwgState caps) (m v : Word)
    (h : BoardIO.put c b ttlAddr m (masked b.ttl m v) = some u) :
    u = {b with ttl := masked b.ttl m v,trace :=
      ⟨c.wallClock,ttlAddr,m,masked b.ttl m v,none⟩ :: b.trace} := by
  change ((gpioPut c b.toGpio ttlAddr m (masked b.ttl m v) 15 b.markOwned).bind
    fun g => some {b with toGpio := g}) = _ at h
  obtain ⟨g,ok,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  rw [gpio ok]

theorem dac_put (c : CoreState) (b u : RspState) (ch : Fin 6) (v : BitVec 20)
    (banked : bank c (rspSelector dacInpAddr) = ch.val)
    (h : BoardIO.put c b dacInpAddr (-1) (v.zeroExtend 32) = some u) :
    let w := v.zeroExtend 32
    let tr := ObsEvent.mk c.wallClock dacInpAddr (-1) w (some ch.val) :: b.trace
    u = if ch.val < 2 then {b with dac := b.dac.set! ch.val w,trace := tr}
      else {b with dacBias := b.dacBias.set! (ch.val-2) w,trace := tr} := by
  have bits : v.zeroExtend 32 &&& 0xfffff = v.zeroExtend 32 := by
    have mask : (0xfffff : Word) = (BitVec.allOnes 20).zeroExtend 32 := by decide
    rw [mask,← BitVec.setWidth_and,BitVec.and_allOnes]
  simp [BoardIO.put,recordCommit,guard,Option.bind_eq_some_iff] at h
  dsimp only
  split <;> simp_all <;> obtain ⟨_,⟨_,rfl⟩,rfl⟩ := h <;> rfl


/-- Operand readiness at the AMK boundary, allowing both immediate and
scratch-backed encodings. A zero mask is a no-op, not a TTL commit. -/
def ReadyTtl (s : Machine .master) (op : Instr) (m v : Word) : Prop :=
  m ≠ 0 ∧ issue s op = writeCsr {s with gloStaged := none,chiStaged := none}
    ttlAddr .next (some m) v 0

private theorem master_issue (s u : Machine .master) (op : Instr) (m v : Word)
    (ready : ReadyTtl s op m v) (run : stepInstr s op = some u) :
    u.ext.board = {s.ext.board with ttl := masked s.ext.board.ttl m v,trace :=
      ⟨s.wallClock,ttlAddr,m,masked s.ext.board.ttl m v,none⟩ :: s.ext.board.trace} := by
  obtain ⟨w,j,h,b⟩ := step_board s u op run
  rw [ready.2] at h
  let pre : Machine .master := {s with gloStaged := none,chiStaged := none}
  have kind : csrClass pre ttlAddr = some .flag := rfl
  have get : csrValue pre ttlAddr false = some s.ext.board.ttl := rfl
  change writeCsr pre _ _ _ _ _ = _ at h
  unfold writeCsr at h
  rw [kind] at h
  simp [ttlAddr] at get
  simp [get,guard] at h
  split at h
  · rename_i bad; exact (ready.1 bad).elim
  obtain ⟨x,hx,he⟩ := Option.bind_eq_some_iff.mp h
  cases he
  let core := {pre.toCoreState with csrReady := pre.csrReady.set! ttlAddr.toNat (pre.wallClock + 1 + csrGap)}
  change ((BoardIO.put core s.ext.board ttlAddr m (masked s.ext.board.ttl m v)).bind
    fun a => some {pre with toCoreState := core, ext.board := a}) = some w at hx
  obtain ⟨a,ha,eq⟩ := Option.bind_eq_some_iff.mp hx
  cases eq
  rw [b]
  exact master_put core _ _ m v ha


theorem master_fetch {s t u : Machine .master}
    (m v : Word) (dst : Reg)
    (setup : Silent .master im (MasterOp.lower (.ttlWrite m v) dst).prepare s t)
    (fetch : im[t.pc]?.bind decode = some (MasterOp.lower (.ttlWrite m v) dst).issue)
    (ready : ReadyTtl t (MasterOp.lower (.ttlWrite m v) dst).issue m v)
    (run : fetchStep im t = some u) :
    let w := masked t.ext.board.ttl m v
    Observed .master im ((MasterOp.lower (.ttlWrite m v) dst).prepare.length+1) s u
      [⟨t.wallClock,.ttl w⟩] ∧ u.ext.board.ttl = w ∧
      u.ext.board.ttl &&& ~~~m = t.ext.board.ttl &&& ~~~m := by
  obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨word,hw,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨op,hop,step⟩ := Option.bind_eq_some_iff.mp step
  rw [hw,Option.bind_some,hop] at fetch
  cases fetch
  have effect := master_issue _ _ _ m v ready step
  refine ⟨setup.thenIssue (events := #[⟨t.wallClock,.ttl (masked t.ext.board.ttl m v)⟩])
    (by rw [hw,Option.bind_some,hop]) run ?_,?_⟩
  · rw [effect]
    change pure (if t.wallClock == t.wallClock then _ else _) = _
    rw [beq_self_eq_true]; rfl
  · rw [effect]
    refine ⟨rfl,?_⟩
    change masked t.ext.board.ttl m v &&& ~~~m = _
    generalize t.ext.board.ttl = old
    unfold masked
    apply BitVec.eq_of_getLsbD_eq
    intro bit ok
    simp [ok]
    cases h : m[bit] <;> simp


private def recorded (value : Except String (Array Event)) (xs : Array Event) :
    Option (PLift (value = .ok xs)) :=
  match value with
  | .error _ => none
  | .ok ys => if h : ys = xs then some ⟨congrArg Except.ok h⟩ else none

private def quietPrefix (k : BoardKind) (im : Array Word) (xs : List Instr) (s : Machine k) :
    Option {u // Silent k im xs s u} :=
  match xs with
  | [] => some ⟨s,.nil⟩
  | i :: tail => do
    if f : im[s.pc]?.bind decode = some i then
      let some next := (fetchStep im s).attach | none
      let q ← recorded (outputs s.wallClock s.toCoreState i k next.val.ext.board) #[]
      let rest ← quietPrefix k im tail next.val
      return ⟨rest.val,.step f next.property q.down rest.property⟩
    else none

/-- Validate a contiguous device plan against the installed words. Timing is
an absolute input. Preparation cannot hide even a repeated same-value write. -/
structure Commit (k : BoardKind) (im : Array Word) (p : PeripheralPlan) (s : Machine k)
    (tick : Nat) (effects : Array Output) where
  prepared : Machine k
  exit : Machine k
  prefixRun : Silent k im p.prepare s prepared
  atTime : prepared.wallClock = tick
  issued : im[prepared.pc]?.bind decode = some p.issue
  ran : fetchStep im prepared = some exit
  exactEffects : Observed k im (p.prepare.length+1) s exit
    (effects.map (fun e => Event.mk tick e)).toList

def checkPlan (k : BoardKind) (im : Array Word) (p : PeripheralPlan) (s : Machine k)
    (tick : Nat) (effects : Array Output) : Option (Commit k im p s tick effects) := do
  let t ← quietPrefix k im p.prepare s
  if h : t.val.wallClock = tick ∧ im[t.val.pc]?.bind decode = some p.issue then
    let some u := (fetchStep im t.val).attach | none
    let e ← recorded (outputs t.val.wallClock t.val.toCoreState p.issue k u.val.ext.board)
      (effects.map (fun v => Event.mk tick v))
    return ⟨t.val,u.val,t.property,h.1,h.2,u.property,
      t.property.thenIssue h.2 u.property e.down⟩
  else none

end RTMQ.Lowering.ImageReplay
