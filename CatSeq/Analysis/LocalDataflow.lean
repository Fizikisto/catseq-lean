import CatSeq.Analysis.ReadScope
import CatSeq.Analysis.Transport

namespace CatSeq.Source
open RTMQ.IR

/-- A definition may span boards. A consuming operation must still use
snapshots owned by its board. A local entry fixes the board for all uses. -/
def ReadScope.check (s : ReadScope) (x : Expr Γ t) (atBoard : Option Nat := none) :
    Except String Unit := do
  discard x.analyze
  let keys := x.snapshots
  let site := atBoard <|> keys.head?.map (·.owner)
  for key in keys do
    s.useKey key
    unless site == some key.owner do throw "snapshot consumed on a different board"

/-- A cell is in scope exactly when it has an entry. A known version
identifies an immutable observation of the current contents. Other writes
forget the equality while leaving previous observations in scope. -/
structure LocalFlow (r : Rig) where
  reads : ReadScope := {}
  versions : List (Cell r × Option ReadKey) := []

namespace LocalFlow

def requireCell (s : LocalFlow r) (c : Cell r) : Except String Unit := do
  s.reads.localTo c.board.val
  unless (s.versions.lookup c).isSome do throw s!"undeclared local {c.name}"

def write (s : LocalFlow r) (c : Cell r) (version : Option ReadKey := none) :
    Except String (LocalFlow r) := do
  s.requireCell c
  return {s with versions := s.versions.map fun (d,k) => (d, if d = c then version else k)}

theorem write_reads {s next : LocalFlow r} (ok : s.write c v = .ok next) :
    next.reads = s.reads := by
  unfold write at ok
  cases h : s.requireCell c <;> simp [h, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  subst next
  rfl

/-- A join exposes only pre-existing cells and immutable reads. Preserve
a version only if all paths still agree with the incoming observation. -/
def join (s : LocalFlow r) (arms : List (LocalFlow r)) : LocalFlow r :=
  {s with versions := s.versions.map fun (c,k) =>
    (c, if arms.all (fun a => a.versions.lookup c == some k) then k else none)}

def carried (s : LocalFlow r) : LocalFlow r :=
  {s with versions := s.versions.map fun (c,_) => (c,none)}

theorem join_reads (s : LocalFlow r) (arms) : (s.join arms).reads = s.reads := rfl

theorem carried_cells (s : LocalFlow r) :
    s.carried.versions.map Prod.fst = s.versions.map Prod.fst := by
  simp [carried, Function.comp_def]

def word (s : LocalFlow r) : LocalOp r → Except String (LocalFlow r)
  | .declare c _ => do
    s.reads.localTo c.board.val
    if (s.versions.lookup c).isSome then throw s!"duplicate local {c.name}"
    return {s with versions := (c,none) :: s.versions}
  | .assign c _ | .clock c => s.write c
  | .binary c _ x y => do
    s.requireCell x
    unless x.board == c.board do throw "remote arithmetic operand"
    if let .cell z := y then
      s.requireCell z
      unless z.board == c.board do throw "remote arithmetic operand"
    s.write c
  | .capture id src => do
    unless id.owner == src.board.val do throw "invalid snapshot definition"
    -- Reading again adds an immutable name for the same version.
    let version := (s.versions.lookup src).join <|> some id.key
    let next ← s.write src version
    return {next with reads := ← s.reads.define .word id.owner id.serial}
  | .restore dst id => do
    s.reads.useKey id.key
    unless id.owner == dst.board.val do throw "remote snapshot restore"
    s.write dst (some id.key)

def condition (s : LocalFlow r) : Condition r Γ → Except String Unit
  | .nonzero c => s.requireCell c
  | .flag x => s.reads.check x
  | .gpio i => s.reads.localTo i.val

def iteration (s : LocalFlow r) : Iteration r Γ → Except String Unit
  | .whileTrue t => s.condition t
  | .indexed c => s.reads.localTo c.owner.val
  | .counted _ | .forever => pure ()

def selection (s : LocalFlow r) (src : Selection r) : Except String (LocalFlow r) := do
  s.reads.localTo src.pin.board.val
  unless src.pin.board == src.inbox.owner && src.generation.board == src.pin.board do
    throw "remote selection operand"
  s.write src.generation

end LocalFlow

private def LocalFlow.event (external : LocalFlow r → E → Except String (LocalFlow r))
    (s : LocalFlow r) : Event r Γ E → Except String (LocalFlow r)
  | .external e _ _ => external s e
  | .memory (.load obj _ n) => do
    return {s with reads := ← s.reads.define obj.element.ty obj.owner.val n}
  | .memory (.store obj _ x) => do
    s.reads.localTo obj.owner.val
    s.reads.check x obj.owner.val
    return s
  | .commitDA8 writes => do
    for (ch,x) in writes do
      s.reads.localTo ch.board.val
      s.reads.check x ch.board.val
    return s
  | .loadDA8 ch x => do
    s.reads.localTo ch.board.val
    s.reads.check x ch.board.val
    return s
  | .device op => do
    s.reads.localTo op.board.val
    if let .sample board _ n := op then
      return {s with reads := ← s.reads.define .word board.val n}
    discard (op.mapM (W := Expr Γ) fun x => do s.reads.check x op.board.val; return x)
    return s
  | .receive box _ id => do
    unless id.owner == box.owner.val do throw "invalid receive owner"
    return {s with reads := ← s.reads.define .word id.owner id.serial}
  | .publish sender _ hi lo => do
    s.reads.localTo sender.val
    s.reads.check hi sender.val
    s.reads.check lo sender.val
    return s
  | .sync (.edge pin _ stamp) => do
    s.reads.localTo pin.board.val
    let some c := stamp | return s
    unless c.board == pin.board do throw "remote timestamp destination"
    s.write c
  | .sync (.trigger pin _) => do s.reads.localTo pin.board.val; return s
  | .sync (.message box) | .arm box => do s.reads.localTo box.owner.val; return s
  | .branch p | .dynamicBranch p => do s.condition p; return s
  | .loopStart k => do s.iteration k; return s
  | .selectStart src => s.selection src
  | .widthCall p .. => do s.reads.localTo p.board.val; return s
  | .stamp _ | .loopEnd | .halt | .alternate | .join => pure s

open ControlIR

/-- Scope follows the checked control nodes. Monitor preparation is
sequential and both alternatives start with the incoming frame. -/
private def ControlIR.Layout.readFlow {source : Block r Γ E} {k : ExitDemand}
    (external : LocalFlow r → E → Except String (LocalFlow r)) (s : LocalFlow r)
    (tree : Layout source k) : Except String (LocalFlow r) :=
  match tree with
  | .seq _ _ a b => do b.readFlow external (← a.readFlow external s)
  | .stage b | .located b | .atTime b | .offset b => b.readFlow external s
  | .monitor box b => do
    s.reads.localTo box.owner.val
    b.readFlow external s
  | .select (src := src) a b c => do
    let message ← s.selection src
    return s.join [← a.readFlow external s, ← b.readFlow external message, ← c.readFlow external s]
  | .choice (test := test) _ _ a b => do
    s.condition test
    return s.join [← a.readFlow external s, ← b.readFlow external s]
  | .par a b => do
    return s.join [← a.readFlow external s, ← b.readFlow external s]
  | .loop (kind := kind) _ _ prep body => do
    let header := s.carried
    let prepared ← prep.readFlow external header
    prepared.iteration kind
    discard (body.readFlow external prepared)
    return header
  | .wait => pure s
  | .pulse (c := c) => do s.reads.localTo c.pin.board.val; return s
  | .event (e := e) => s.event external e

/-- The checked plan retains index scope and buffer owner evidence. -/
def ControlIR.Region.localReads {block : Block r Γ E} (plan : Region extra block)
    (external : LocalFlow r → E → Except String (LocalFlow r)) (s : LocalFlow r) :=
  plan.structurePlan.readFlow external s

def Body.checkDataflow (body : Body r Γ ts) (owner : Option Nat := none) :
    Except String (ControlIR.Region (fun e => nomatch e) body.region) := do
  let plan ← ControlIR.prepare (fun e => nomatch e) body.region
  let scope ← plan.localReads (fun _ e => nomatch e) {reads := {owner}}
  for ⟨_,x⟩ in Tuple.fields ts body.outputs do scope.reads.check x
  return plan

def Callable.checkLocalReads (c : Callable r ps ts) (i : BoardId r) : Except String Unit := do
  discard ((← c.body).checkDataflow i.val)

def checkEntryFlow (i : BoardId r) (s : LocalFlow r) : UserOp r → Except String (LocalFlow r)
  | .word op => s.word op
  | .invoke q site => do
    match ← Transport.selectFixed (Transport.framePort i) q site with
    | .localService (.bind c args results _) =>
      for x in EntryOperand.cells args do s.requireCell x
      let dst := EntryOperand.cells results
      unless dst.Nodup do throw "aliased result locals"
      c.checkLocalReads i
      dst.foldlM (fun frame x => frame.write x) s
    | .projected req _ =>
      for ⟨_,x⟩ in Tuple.fields _ req.site.inputs do s.reads.check x i.val
      req.callee.checkLocalReads i
      return s
  | .compound _ => throw "operation needs scheduled projection"

end CatSeq.Source
