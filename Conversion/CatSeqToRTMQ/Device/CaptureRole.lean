import CatSeq.Analysis.StateTransfer
import CatSeq.Analysis.Timing

namespace CatSeq.CaptureRole
open RTMQ.IR Source Template

variable {V W : Ty → Type} {r : Rig} {τ : Type}

/-- Compare fixed issues or prove a tie across the entire declared box. -/
inductive Clock : Type → Type where
  | fixed : Clock Int
  | point : Clock Duration
  | family {s : Schema} : Clock (Time s)

def Clock.tied : Clock τ → τ → τ → Bool
  | .fixed => (· == ·)
  | .point => (· == ·)
  | .family => sameDeadline

def base : Op r V → Bool
  | .rf _ (.set _ _ _ false) | .rf _ (.setFtw _ _ _ false) | .rf _ .finish => true
  | _ => false

def ramp : Op r V → Bool
  | .rf _ (.ramp ..) | .rf _ (.rampFtw ..) => true
  | _ => false

/-- Calibration is irrelevant to physical identity. Even an incompatible
alias is a use and must stop the search. -/
def sameGenerator (cmd : Op r V) (later : Op r W) :=
  cmd.access.tone.isSome && later.board == cmd.board && later.access.tone == cmd.access.tone

def lane (cmd : Op r V) (later : Op r W) :=
  sameGenerator cmd later && later.access.rf.map carrierId == cmd.access.rf.map carrierId

/-- A full command from the actual held output. A gate has no tone
and a segment, clobber or missing input cannot yield a held carrier. -/
def input (op : Op r V) (after : Facts r Γ) : Option (Op r (Expr Γ)) := do
  let c ← op.access.rf
  let j ← op.access.tone
  let (_,x) ← Fact.held? (after.lookup (.generator c.board j))
  return .rf c x.command

/-- The selected stream in CALL already excludes silent patches.
On a raw suffix apply the very same transfer to the held input. Only a
proved omission with matching carrier identity can be crossed. -/
def blocks (cmd : Op r V) (after : Facts r Γ) (op : Op r (Expr Γ)) :=
  sameGenerator cmd op && (!lane cmd op || (op.transfer after).2)

theorem skipped {cmd : Op r V} {after : Facts r Γ} {op : Op r (Expr Γ)}
    (same : sameGenerator cmd op) (skip : blocks cmd after op = false) :
    lane cmd op ∧ op.transfer after = (after,false) := by
  simp only [blocks,same,Bool.true_and,Bool.or_eq_false_iff,Bool.not_eq_false'] at skip
  obtain ⟨_,_,_,_,_,eq,_⟩ := Op.omitted skip.2
  exact ⟨skip.1,Prod.ext eq skip.2⟩

def devices (cmd : Op r V) (after : Facts r Γ) :
    List (Event r Γ E × τ) → List (Op r (Expr Γ) × τ)
  | (.device op,t) :: es =>
    if blocks cmd after op then [(op,t)] else devices cmd after es
  | (.stamp _,_) :: es => devices cmd after es
  | _ => []

/-- Only stamps and nonblocking device edits can precede an anchor. -/
def Transparent (cmd : Op r V) (after : Facts r Γ) : Event r Γ E → Prop
  | .device op => blocks cmd after op = false
  | .stamp _ => True
  | _ => False

/-- A candidate on the bound suffix has no earlier visible edit or control boundary.
`skipped` and `Op.omit_sound` justify every same-generator exception. -/
theorem first {cmd : Op r V} {after : Facts r Γ} {es : List ((Event r Γ E × τ) × Nat)} {op t}
    (mem : (op,t) ∈ devices cmd after (es.map Prod.fst)) (f : τ → σ) :
    ∃ left right, es.map (fun x => (x.1.1,f x.1.2)) = left ++ (.device op,f t) :: right ∧
      ∀ x ∈ left, Transparent cmd after x.1 := by
  induction es with
  | nil => contradiction
  | cons x es ih =>
    obtain ⟨⟨e,u⟩,n⟩ := x
    simp only [List.map_cons] at mem ⊢
    by_cases later : (op,t) ∈ devices cmd after (es.map Prod.fst) ∧
        Transparent cmd after e
    · obtain ⟨left,right,eq,ok⟩ := ih later.1
      exact ⟨(e,f u) :: left,right,by rw [eq]; rfl, List.forall_mem_cons.mpr ⟨later.2,ok⟩⟩
    cases e <;> try contradiction
    · simp only [devices] at mem
      split at mem
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
        exact ⟨[],_,rfl,by simp⟩
      · exact False.elim (later ⟨mem,by simp_all [Transparent]⟩)
    · exact False.elim (later ⟨mem,trivial⟩)

/-- Inspect the first use on this generator. A different issue on that
generator blocks forwarding, even if a later use would match. -/
def nextUse (clock : Clock τ) (cmd : Op r V) (issue : τ) (rest : List (Op r W × τ)) :=
  if cmd.access.tone.isSome then
    (rest.find? (fun x => sameGenerator cmd x.1)).filter fun x =>
      clock.tied x.2 issue && lane cmd x.1
  else none

inductive Valid (clock : Clock τ) (cmd : Op r V) (issue : τ) (rest : List (Op r W × τ)) : Bool → Prop where
  | issueNow (alone : nextUse clock cmd issue rest = none) : Valid clock cmd issue rest false
  | anchor (next : nextUse clock cmd issue rest = some x) (input : base cmd)
      (uses : ramp x.1) : Valid clock cmd issue rest true

def select (clock : Clock τ) (cmd : Op r V) (issue : τ) (rest : List (Op r W × τ)) :
    Except String {covered : Bool // Valid clock cmd issue rest covered} :=
  match h : nextUse clock cmd issue rest with
  | none => .ok ⟨false,.issueNow h⟩
  | some x =>
    if pair : base cmd ∧ ramp x.1 then .ok ⟨true,.anchor h pair.1 pair.2⟩
    else .error "same-cycle generator collision"

/-- Only a held result can supply an input. A forwarded base keeps its
physical axes until the witness issues. -/
def Forwarded (clock : Clock τ) (op : Op r V) (after : Facts r Γ) (t : τ)
    (rest : List (Event r Γ E × τ)) :=
  ∃ cmd, input op after = some cmd ∧ Valid clock cmd t (devices cmd after rest) true

/-- Both raw source consumers select from a post-transfer held lane.
Fixed CALL consumes the already resolved and filtered commands. -/
def forward (clock : Clock τ) (op : Op r V) (after : Facts r Γ) (t : τ)
    (rest : List (Event r Γ E × τ)) :
    Except String {yes : Bool // yes → Forwarded clock op after t rest} := do
  match h : input op after with
  | none => return ⟨false,by simp⟩
  | some cmd =>
    let role ← select clock cmd t (devices cmd after rest)
    return ⟨role.val,fun yes => ⟨cmd,h,yes ▸ role.property⟩⟩

variable {flag : Bool} {clock : Clock τ} {issue : τ} {rest : List (Op r W × τ)}

theorem Valid.covered {cmd : Op r V} (h : Valid clock cmd issue rest true) :
    base cmd ∧ ∃ x ∈ rest, clock.tied x.2 issue ∧ lane cmd x.1 ∧ ramp x.1 ∧
      (rest.find? (fun y => sameGenerator cmd y.1)) = some x := by
  cases h with
  | @anchor x next input uses =>
    unfold nextUse at next
    split at next <;> try contradiction
    obtain ⟨found,tied⟩ := Option.filter_eq_some_iff.mp next
    obtain ⟨tied,same⟩ := Bool.and_eq_true_iff.mp tied
    exact ⟨input,x,List.mem_of_find?_eq_some found,tied,same,uses,found⟩

/-- A covering ramp cannot itself disappear into another anchor. -/
theorem Valid.ramp_issues {cmd : Op r V} (starts : ramp cmd)
    (h : Valid clock cmd issue rest flag) : flag = false := by
  cases h with
  | issueNow => rfl
  | anchor _ input _ =>
    unfold ramp at starts
    split at starts <;> subst_vars <;> contradiction

theorem Valid.reset {c : RfChan r} {f a p}
    (h : Valid clock (Op.rf (V := V) c (.set f a p true)) issue rest flag) : flag = false := by
  cases h with
  | issueNow => rfl
  | anchor _ input _ => contradiction

theorem Valid.encodedReset {c : RfChan r} {f a p}
    (h : Valid clock (Op.rf (V := V) c (.setFtw f a p true)) issue rest flag) : flag = false := by
  cases h with
  | issueNow => rfl
  | anchor _ input _ => contradiction

end CatSeq.CaptureRole
