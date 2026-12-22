import CatSeq.Analysis.Timing
import RTMQ.Spec.RtCore

/-! A closed word plan. Source operators and truncation are selected before
any storage or register allocation. The two input conventions describe
which argument bits are guaranteed by the caller. -/
namespace CatSeq.Source.WordMaterializer
open RTMQ.Spec Template

def encodeValue (pass : Nat) : (t : Ty) → t.Value → Except String Word
  | .frequency, f => ((Encode.ftw pass).apply f).mapError (fun _ => "frequency outside lane tuning range")
  | .amplitude, a => do return (← Encode.ap0.apply a).zeroExtend 32
  | .phase, p => do return (← Encode.pof.apply p).zeroExtend 32
  | .index, n => .ok n.toBitVec
  | .ftw, w | .word, w => .ok w
  | .ap0, w | .pof, w | .dac, w => .ok (w.zeroExtend 32)
  | .bit, x => .ok (if x then 1 else 0)
  | .duration, _ => .error "realtime duration requires a timing contract"

inductive Inputs | encoded | cells
  deriving DecidableEq

inductive Plan where
  | argument (index : Nat)
  | result (id : ReadKey)
  | literal (w : Word)
  | binary (op : Option AluOp) (lhs rhs : Plan)
  | select (flag yes no : Plan)

def dacMask : Word := 0xfffff

/-- A DAC sink already masks its input. Returned values and memory do not. -/
inductive Sink | full | dac

def truncate (sink : Sink) (p : Plan) : Plan :=
  match sink with
  | .dac => p
  | .full => .binary (some .and_) p (.literal dacMask)

def read (inputs : Inputs) (t : Ty) (i : Nat) : Plan :=
  match inputs,t with
  | .cells,.dac => truncate .full (.argument i)
  | _,_ => .argument i

private def fixed (b : Binding Γ.schema) (inputs : Inputs) {t : Ty}
    (x : Expr Γ t) : Except String Plan :=
  if t == .frequency then .error "return an explicitly encoded FTW"
  else if inputs == .cells && !(t == .word || t == .index || t == .dac) then
    .error "unsupported local literal"
  else do return .literal (← encodeValue 1 _ (← x.host b))

def project (b : Binding Γ.schema) (inputs : Inputs) (sink : Sink) {t : Ty} :
    Expr Γ t → Except String Plan
  | .ref x => pure (read inputs t x.index.val)
  | .result x => pure (.result x.key)
  | .select f x y => do
    return .select (← project b inputs .full f) (← project b inputs .full x)
      (← project b inputs .full y)
  | .encode .dacLow x => do return truncate sink (← project b inputs .full x)
  | .binary .addIndex x y | .binary .addFtw x y => do
    return .binary (some .add) (← project b inputs .full x) (← project b inputs .full y)
  | .binary .subFtw x y | .binary .trimFtw x y => do
    return .binary (some .sub) (← project b inputs .full x) (← project b inputs .full y)
  | .binary .scaleFtw x y => do
    return .binary none (← project b inputs .full x) (← project b inputs .full y)
  | x => fixed b inputs x

def Plan.value (args : Nat → Word) (reads : ReadKey → Word) : Plan → Word
  | .argument i => args i
  | .result id => reads id
  | .literal w => w
  | .binary op x y => op.elim (x.value args reads * y.value args reads)
      (fun o => aluValue o (x.value args reads) (y.value args reads))
  | .select f x y => if f.value args reads != 0 then x.value args reads else y.value args reads

theorem dac_exact (w : Word) :
    w &&& dacMask = (w.truncate 20).zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.truncate, BitVec.toNat_setWidth]
  change w.toNat &&& (2^20-1) = w.toNat % 2^20 % 2^32
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : w.toNat % 2^20 < 2^32)]

theorem index_exact (x y : UInt32) :
    (x + y).toBitVec = x.toBitVec + y.toBitVec := rfl

theorem narrow (p : Plan) (args reads) :
    (truncate .full p).value args reads =
      (((truncate .dac p).value args reads).truncate 20).zeroExtend 32 :=
  dac_exact _

private theorem host_eq (x : Expr Γ t) (b : Binding Γ.schema) (env : Expr.Locals Γ)
    {v} (h : x.host b = .ok v) : x.eval b env = .ok v := by
  unfold Expr.host at h
  induction x with
  | ref i => obtain ⟨_,rfl⟩ := i; contradiction
  | lit | input | result => exact h
  | encode _ _ ih =>
    rw [Expr.eval] at h ⊢
    obtain ⟨_,hx,rest⟩ := Block.bind_ok h
    rw [ih hx]
    exact rest
  | binary _ _ _ ih ig =>
    rw [Expr.eval] at h ⊢
    obtain ⟨_,hx,rest⟩ := Block.bind_ok h
    obtain ⟨_,hy,rest⟩ := Block.bind_ok rest
    rw [ih hx,ig hy]
    exact rest
  | select _ _ _ ih ig ik =>
    rw [Expr.eval] at h ⊢
    obtain ⟨_,hx,rest⟩ := Block.bind_ok h
    obtain ⟨_,hy,rest⟩ := Block.bind_ok rest
    obtain ⟨_,hz,rest⟩ := Block.bind_ok rest
    rw [ih hx,ig hy,ik hz]
    exact rest

private theorem fixed_value {x : Expr Γ t} {b : Binding Γ.schema} {env : Expr.Locals Γ}
    {inputs p v} (args reads) (ok : fixed b inputs x = .ok p)
    (ev : x.eval b env = .ok v) : encodeValue 1 t v = .ok (p.value args reads) := by
  unfold fixed at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨w,h,rest⟩ := Block.bind_ok ok
  obtain ⟨_,e,r⟩ := Block.bind_ok rest
  rw [host_eq x b env h] at ev
  cases ev; cases r; exact e

/-- Agreement with the ABI is needed only for referenced words. A result
read has no source value in Expr.eval and is resolved by its owning frame. -/
theorem project_value {b : Binding Γ.schema} {env : Expr.Locals Γ}
    {inputs : Inputs} (args reads)
    (abi : ∀ {u} (i : Ref Γ u) w, (Expr.ref i).eval b env = .ok w →
      encodeValue 1 u w = .ok ((read inputs u i.index.val).value args reads))
    (x : Expr Γ t) {p v}
    (ok : project b inputs .full x = .ok p) (ev : x.eval b env = .ok v) :
    encodeValue 1 t v = .ok (p.value args reads) := by
  induction x generalizing p with
  | lit | input => exact fixed_value args reads ok ev
  | result => contradiction
  | ref i => cases ok; exact abi i _ ev
  | encode op x ih =>
    cases op with
    | ftw | pof | ap0 => exact fixed_value args reads ok ev
    | dacLow =>
      rw [project] at ok
      rw [Expr.eval] at ev
      obtain ⟨a,h,r⟩ := Block.bind_ok ok
      obtain ⟨u,e,s⟩ := Block.bind_ok ev
      cases r; cases s
      have hx := ih h e
      simp only [encodeValue,Except.ok.injEq] at hx
      rw [narrow]
      simp only [truncate,← hx]
      rfl
  | binary op x y ih ig =>
    cases op with
    | addFreq | scaleFreq | addTime | subTime => exact fixed_value args reads ok ev
    | addIndex | addFtw | subFtw | scaleFtw | trimFtw =>
      rw [project] at ok
      rw [Expr.eval] at ev
      obtain ⟨a,h,r⟩ := Block.bind_ok ok
      obtain ⟨c,g,r⟩ := Block.bind_ok r
      obtain ⟨u,e,s⟩ := Block.bind_ok ev
      obtain ⟨w,f,s⟩ := Block.bind_ok s
      cases r; cases s
      have hx := ih h e
      have hy := ig g f
      simp only [encodeValue,Except.ok.injEq] at hx hy
      rw [Plan.value,← hx,← hy]
      rfl
  | select f x y ih ig ik =>
    rw [project] at ok
    rw [Expr.eval] at ev
    obtain ⟨_,a,r⟩ := Block.bind_ok ok
    obtain ⟨_,c,r⟩ := Block.bind_ok r
    obtain ⟨_,d,r⟩ := Block.bind_ok r
    obtain ⟨u,e,s⟩ := Block.bind_ok ev
    obtain ⟨_,g,s⟩ := Block.bind_ok s
    obtain ⟨_,h,s⟩ := Block.bind_ok s
    cases r; cases s
    have ha := ih a e
    have hc := ig c g
    have hd := ik d h
    simp only [encodeValue,Except.ok.injEq] at ha hc hd
    rw [Plan.value,← ha,← hc,← hd]
    by_cases z : u = 0
    · simp [encodeValue,z]
    · have hne : u.toBitVec ≠ 0#32 := fun h => z (UInt32.toBitVec_inj.mp h)
      simp [encodeValue,z,hne]

end CatSeq.Source.WordMaterializer
