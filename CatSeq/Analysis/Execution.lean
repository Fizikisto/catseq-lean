import CatSeq.Analysis.Callable

namespace CatSeq.Source
open RTMQ.IR

def Callable.execution (c : Callable r ps ts) : Except String (ExecutionUse r) := do
  let body ← c.body
  body.region.checkIndices []
  let args := (Tuple.fields ts body.outputs).flatMap fun ⟨_,x⟩ => x.snapshots.map (·.owner)
  return ExecutionUse.region body.region ++ {boards := args}

end CatSeq.Source

namespace CatSeq
open RTMQ.IR Source

def cellUse (c : Cell r) (mode : AccessMode) : ExecutionUse r :=
  {boards := [c.board.val], effects := [⟨.cell c,mode,.all⟩]}

private def operands (mode : AccessMode) (ts : List Ty) (xs : Tuple (EntryOperand r) ts) :
    ExecutionUse r := (EntryOperand.cells xs).foldl (fun acc c => acc ++ cellUse c mode) {}

private def wordUse : LocalOp r → ExecutionUse r
  | .declare c _ | .assign c _ | .clock c => cellUse c .write
  | .restore c id => cellUse c .write ++ {boards := [id.owner]}
  | .capture _ c => cellUse c .read
  | .binary c _ x y => cellUse c .write ++ cellUse x .read ++
    (match y with | .cell z => cellUse z .read | .imm _ => {})

private def toneUse (c : RfChan r) : ExecutionUse r :=
  ExecutionUse.event (.device (.rf c .finish) : Event r (arguments []))

private def lanes (xs : List (RfChan r × α)) : ExecutionUse r :=
  xs.foldl (fun acc x => acc ++ toneUse x.1) {}

def Compound.execution : Compound r V → ExecutionUse r
  | .sampled c .. | .piecewise c _ | .reset c => toneUse c
  | .forceOff c | .pulse c _ =>
    ExecutionUse.event (.device (.rf c (.gate false)) : Event r (arguments []))
  | .gate b _ => {boards := [b.board.val], effects := [⟨.wire (.rwgPdm b.board b.port),.write,.all⟩]}
  | .patch b xs => lanes (bankLanes b xs)
  | .ramp b xs _ => lanes (bankLanes b xs)
  | .knots b xs => lanes (bankLanes b (xs.flatMap (·.lanes)))
  | .grid b tones clear =>
    lanes (gridLanes b tones clear)

/-- The cursor and the footprint belong to the same source operation.
Machine entry, occupancy and release are supplied by the selected ABI. -/
structure Source.Summary (r : Rig) where
  duration : Duration
  use : ExecutionUse r

def Source.Invocation.summary : Invocation r Γ → Except String (Summary r)
  | .command c => .ok ⟨c.duration,c.use⟩
  | .imported p => .ok ⟨⟨p.width⟩,p.use⟩
  | .wired q => do return ⟨← q.callee.duration,← q.callee.execution⟩
  | .compute i q => do
    let d ← q.callee.duration
    discard q.callee.execution
    return ⟨d,.atBoard i⟩
  | .register c xs ys => do
    return ⟨← c.duration,(← c.execution) ++ operands .read _ xs ++ operands .write _ ys⟩
  | .periods c n dt => do
    if dt.cycles ≤ 0 then throw "counted period must be positive"
    let use ← if n == 0 then pure {} else c.execution
    return ⟨⟨n * dt.cycles⟩,use⟩

/-- A checked invocation owns one typed site and one successful summary.
All subsequent checks against untrusted event metadata read these fields. -/
structure Source.Invocation.Checked (q : Invocation r Γ) where
  value : Summary r
  produced : q.summary = .ok value
  nonnegative : 0 ≤ value.duration.cycles

theorem Source.Invocation.Checked.wired_use {q : Request r ps ts Γ}
    (original : (Invocation.wired q).Checked) : q.callee.execution = .ok original.value.use := by
  have h := original.produced
  cases hd : q.callee.duration <;> cases hu : q.callee.execution <;>
    simp [Invocation.summary,hd,hu,bind,Except.bind,pure,Except.pure] at h
  rw [← h]

theorem Source.Invocation.Checked.periodic_use {c : Callable r [] []} {dt : Duration}
    (contract : (Invocation.periods (Γ := Γ) c (n+1) dt).Checked) :
    c.execution = .ok contract.value.use := by
  have h := contract.produced
  cases hu : c.execution <;>
    simp [Invocation.summary,hu,bind,Except.bind,pure,Except.pure] at h
  all_goals split at h <;> try contradiction
  rw [← Except.ok.inj h]

/-- Register arguments refer to cells. They do not capture expression
slots from the caller. Changing the phantom expression scope leaves the
exact summary unchanged. -/
def Source.Invocation.Checked.registers {c : Callable r ps ts}
    {xs : Tuple (EntryOperand r) (inputTypes ps)} {ys : Tuple (EntryOperand r) ts}
    (site : (Invocation.register (Γ := Γ) c xs ys).Checked) :
    (Invocation.register (Γ := arguments []) c xs ys).Checked :=
  ⟨site.value,site.produced,site.nonnegative⟩

/-- A closed wired request can enter a register frame without any moves.
No additional cells appear in its footprint. -/
def Source.Invocation.Checked.closed {q : Request r [] [] Γ}
    (site : (Invocation.wired q).Checked) :
    (Invocation.register (Γ := arguments []) q.callee () ()).Checked := by
  refine ⟨site.value,?_,site.nonnegative⟩
  have h := site.produced
  cases d : q.callee.duration <;> cases u : q.callee.execution <;>
    simp [Invocation.summary,d,u,bind,Except.bind,pure,Except.pure] at h ⊢
  rw [← h]
  have empty (x : ExecutionUse r) : x ++ ({} : ExecutionUse r) = x := by
    change ExecutionUse.mk (x.boards ++ []) (x.deliveries ++ []) (x.effects ++ []) = x
    simp
  simp [operands,EntryOperand.cells,Tuple.fields,empty]

theorem Source.Invocation.Checked.unique {q : Invocation r Γ} (a b : q.Checked) :
    a = b := by
  have same := Except.ok.inj (a.produced.symm.trans b.produced)
  cases a
  cases b
  cases same
  rfl

/-- Closing a counted loop reuses the checked footprint without running
analysis of its provider again. A zero-trip loop has no effects. -/
def Source.Invocation.Checked.periods {q : Request r [] [] Γ}
    (original : (Invocation.wired q).Checked) (n : Nat) (dt : Duration)
    (positive : 0 < dt.cycles) : (Invocation.periods (Γ := Γ) q.callee n dt).Checked :=
  ⟨⟨⟨n * dt.cycles⟩,if n == 0 then {} else original.value.use⟩,by
    cases n <;> simp [Invocation.summary,Int.not_le.mpr positive,original.wired_use,
      bind,Except.bind,pure,Except.pure],Int.mul_nonneg (Int.natCast_nonneg n) (Int.le_of_lt positive)⟩

def Source.Invocation.bindContract (q : Invocation r Γ) : Except String q.Checked :=
  match h : q.summary with
  | .error e => .error e
  | .ok value =>
    if ok : 0 ≤ value.duration.cycles then .ok ⟨value,h,ok⟩
    else .error "negative operation duration"

/-- Closed operations shared by point, template and function construction.
Only deployment shells choose a different effect vocabulary. -/
inductive UserOp (r : Rig) (Γ : Scope := arguments []) where
  | compound (op : Compound r (Expr Γ))
  | invoke (request : Invocation r Γ) (contract : request.Checked)
  | word (op : LocalOp r)

abbrev Source.UserBlock (r : Rig) (Γ : Scope) := Block r Γ (UserOp r Γ)
abbrev Source.UserTrace (r : Rig) (Γ : Scope) (α : Type) := Trace r Γ α (UserOp r Γ)
abbrev Source.UserEvent (r : Rig) (Γ : Scope) := Event r Γ (UserOp r Γ)

def UserOp.summary : UserOp r Γ → Except String (Summary r)
  | .invoke _ contract => .ok contract.value
  | .compound op => do return ⟨← op.duration,op.execution⟩
  | .word op => .ok ⟨0,wordUse op⟩

end CatSeq
