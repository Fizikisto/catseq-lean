import CatSeq.Semantics.Pins

/-! Execution of a source region. The lexical trace used for timing analysis
can contain mutually exclusive branches. Only the selected history contributes
effects here. No placement, machine state or generated code enters the input. -/
namespace CatSeq.Observation
open RTMQ.IR Source Template
variable {r : Rig} {Γ : Scope} {E α : Type}

/-- The epoch and ordinal in the taken execution identify an occurrence.
The ordinal breaks no ties between simultaneous physical writes. -/
structure Region (r : Rig) where
  cursor : Duration
  commands : List (PinCommand r) := []

def Region.latest (x : Region r) : Option Int :=
  (x.commands.map (·.time.cycles)).max?

def Region.append (x y : Region r) : Region r :=
  ⟨y.cursor,x.commands ++ y.commands⟩

def Region.join (x y : Region r) : Region r :=
  ⟨⟨max x.cursor.cycles y.cursor.cycles⟩,x.commands ++ y.commands⟩

/-- Input decisions are keyed by epoch and source path (including iteration).
Calls have a source specification relative to the call site. P5 must justify
instantiation with a real callee. The default admits neither reads nor calls. -/
structure Inputs (r : Rig) (E : Type) where
  gpio : Nat → List Nat → BoardId r → Option Bool := fun _ _ _ => none
  invoke : E → Option (Region r) := fun _ => none

def Region.atCall (x : Region r) (now : Duration) : Region r :=
  ⟨now + x.cursor,x.commands.map fun e => {e with time := now + e.time}⟩

/-- Concrete TTL slice. Unmodelled events, dynamic loops and unsupported
expressions have no derivation. A fixed join uses both durations, never
both histories. A path join consults only its taken branch. -/
def execute (b : Binding Γ.schema) (input : Inputs r E) (epoch : Nat)
    (path : List Nat) (base now : Duration) : Block r Γ E → Option (Region r)
  | .wait dt => do
    guard ((dt.eval b).cycles ≥ 0)
    return ⟨now + dt.eval b,[]⟩
  | .emit (.stamp _) => some ⟨now,[]⟩
  | .emit (.device (.ttl ch (.lit v))) => some ⟨now,[⟨now,ch,v⟩]⟩
  | .emit (.external op dt _) => do
    let run ← input.invoke op
    guard (run.cursor == dt)
    return run.atCall now
  | .pulse ch dt => do
    guard ((dt.eval b).cycles > 0)
    let stop := now + dt.eval b
    return ⟨stop,[⟨now,ch,true⟩,⟨stop,ch,false⟩]⟩
  | .located _ x => execute b input epoch path base now x
  | .stage _ x => execute b input epoch path now now x
  | .atTime dt x => do
    let target := base + dt.eval b
    guard (0 ≤ (dt.eval b).cycles && now.cycles ≤ target.cycles)
    execute b input epoch path base target x
  | .offset early dt x => do
    guard (0 ≤ (dt.eval b).cycles)
    let atTick := if early then now - dt.eval b else now + dt.eval b
    return {← execute b input epoch path base atTick x with cursor := now}
  | .seq l h => do
    let x ← execute b input epoch (0::path) base now l
    return x.append (← execute b input epoch (1::path) base x.cursor h)
  | .par l h => do
    return (← execute b input epoch (0::path) base now l).join
      (← execute b input epoch (1::path) base now h)
  | .choice policy test yes no => do
    let takeYes ← match test with
      | .flag (.lit v) => some v
      | .gpio i => input.gpio epoch path i
      | _ => none
    let left := fun _ : Unit => execute b input epoch (0::path) base now yes
    let right := fun _ : Unit => execute b input epoch (1::path) base now no
    match policy with
    | .path => if takeYes then left () else right ()
    | .fixed =>
      let x ← left ()
      let y ← right ()
      return ⟨⟨max x.cursor.cycles y.cursor.cycles⟩,if takeYes then x.commands else y.commands⟩
  | .loop (.counted n) none prepare body => do
    let mut out : Region r := ⟨now,[]⟩
    for k in [:n] do
      let x ← execute b input epoch (0::k::path) base out.cursor prepare
      let y ← execute b input epoch (1::k::path) base x.cursor body
      out := (out.append x).append y
    return out
  | _ => none

abbrev Levels (r : Rig) := TtlPin r → Bool

/-- Stable chronological order with a structurally recursive definition
so concrete reference histories reduce in the kernel. -/
def Region.ordered (x : Region r) (time : PinCommand r → Int) :=
  x.commands.foldr insert []
where
  insert (e : PinCommand r) : List (PinCommand r) → List (PinCommand r)
    | [] => [e]
    | a :: tail => if time e ≤ time a then e :: a :: tail else a :: insert e tail

/-- Independently of lexical order, a pin may have only one writer at a
logical instant. Distinct pins commute. Physical collisions are checked
separately after calibration. -/
def Region.exit (x : Region r) (initial : Levels r) : Option (Levels r) := do
  let ordered := x.ordered (·.time.cycles)
  let mut levels := initial
  let mut seen : List (Int × TtlOut r) := []
  for e in ordered do
    -- A single endpoint has one path delay. Different aliases must not
    -- reverse the order when the board projection subtracts that delay.
    guard (!seen.any fun (t,c) => c.pin == e.channel.pin &&
      (t == e.time.cycles || c.lead != e.channel.lead))
    seen := (e.time.cycles,e.channel) :: seen
    let prev := levels
    levels := fun pin => if pin = e.channel.pin then e.high else prev pin
  return levels

structure Epoch (r : Rig) where
  number : Nat
  initial : Levels r
  region : Region r
  exit : Levels r

def Epoch.events (x : Epoch r) :=
  x.region.commands.zipIdx.map fun (e,i) => ((x.number,i),e)

/-- Cuts retain their source identity. The continuation starts a fresh
epoch at logical zero, inheriting the latch state of the preceding region. -/
def history (b : Binding Γ.schema) (input : Inputs r E) (n : Nat) (initial : Levels r) :
    Epochs r (Block r Γ E) → Option (Epochs r (Epoch r))
  | .last x => do
    let run ← execute b input n [] 0 0 x
    return .last ⟨n,initial,run,← run.exit initial⟩
  | .sync x cut rest => do
    let run ← execute b input n [] 0 0 x
    let exit ← run.exit initial
    return .sync ⟨n,initial,run,exit⟩ cut (← history b input (n+1) exit rest)

/-- Both ProgramM and Builder elaborate through Build.run. -/
def observe [Source.Vocabulary r Γ E] (p : Build r Γ E α) (b : Binding Γ.schema) (input : Inputs r E) (initial : Levels r) :
    Option (α × Epochs r (Epoch r)) := do
  let (a,x) ← p.run.toOption
  return (a,← history b input 0 initial x.epochs)

theorem observe_run [Source.Vocabulary r Γ E] {p : Build r Γ E α} {a : α} {x : Block r Γ E}
    (run : p.run = .ok (a,x)) (b : Binding Γ.schema) (input : Inputs r E) (initial : Levels r) :
    observe p b input initial = (history b input 0 initial x.epochs).map (a,·) := by
  simp [observe,run,Except.toOption,Option.bind]
  cases history b input 0 initial x.epochs <;> rfl

end CatSeq.Observation
