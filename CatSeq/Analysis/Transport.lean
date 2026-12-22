import CatSeq.Analysis.Execution

/-! Source call admission. The consumer selects a column. Only the matrix
inspects an invocation to determine which transfer is available. Physical
eligibility (placement, entry state, code and slack) is still required. -/

namespace CatSeq.Source.Transport
open RTMQ.IR
variable {r : Rig} {Γ : Scope}

/-- Direct service parameters, including the caller-owned destinations.
A closed wired request on a local board has two empty tuples. -/
inductive Registers (r : Rig) where
  | bind (callee : Callable r ps ts) (inputs : Tuple (EntryOperand r) (inputTypes ps))
      (outputs : Tuple (EntryOperand r) ts)
      (site : (Invocation.register (Γ := arguments []) callee inputs outputs).Checked)

/-- A fixed invocation has no template transport. A template's variable
pulse has its own typed expression and cannot be issued as a fixed call. -/
inductive Fixed (r : Rig) (Γ : Scope) : Port → Type where
  | wired (q : Request r ps ts Γ)
      (site : (Invocation.wired (Γ := Γ) q).Checked) : Fixed r Γ .indexed
  | compute (i : BoardId r) (q : Request ⟨#[]⟩ ps ts Γ)
      (site : (Invocation.compute (Γ := Γ) i q).Checked) : Fixed r Γ .indexed
  | periods (c : Callable r [] []) (n : Nat) (dt : Duration)
      (site : (Invocation.periods (Γ := Γ) c n dt).Checked) : Fixed r Γ .indexed
  | imported (p : MasterPulse r)
      (site : (Invocation.imported (Γ := Γ) p).Checked) : Fixed r Γ .indexed
  | projected (req : Request r ps ts Γ) (onMaster : master = true) : Fixed r Γ (.frame master)
  | localService (args : Registers r) : Fixed r Γ (.frame master)
  | external (p : MasterPulse r) : Fixed r Γ .detached
  | candidate (c : Callable r ps ts) (remote : Bool) (use : ExecutionUse r)
      (exactUse : c.execution = .ok use) : Fixed r Γ .deployment
  | active (i : BoardId r) : Fixed r Γ .deployment
  | empty : Fixed r Γ .deployment
  | published (c : CommandImport r) : Fixed r Γ .deployment

def selectFixed (port : Port) (q : Invocation r Γ) (site : q.Checked) :
    Except String (Fixed r Γ port) :=
  match port with
  | .indexed =>
    match q with
    | .wired req => .ok (.wired req site)
    | .compute i req => .ok (.compute i req site)
    | .periods f n dt => .ok (.periods f n dt site)
    | .imported p => .ok (.imported p site)
    | .register .. => .error "local operation requires an entry"
    | .command .. => .error "command requires a deployment"
  | .frame master =>
    match q with
    | .register c xs ys => .ok (.localService (.bind c xs ys site.registers))
    | .wired (ps := []) (ts := []) req =>
      if h : master then .ok (.projected req h) else .ok (.localService (.bind req.callee () () site.closed))
    | .wired req =>
      if h : master then .ok (.projected req h) else .error "not a register service"
    | _ => .error "operation needs scheduled projection"
  | .detached =>
    match q with
    | .imported p => .ok (.external p)
    | .register .. => .error "register CALL requires a local entry"
    | .command .. => .error "command requires a deployment"
    | _ => .error "mixed local and imported code"
  | .deployment =>
    match q, site with
    | .register .., _ => .error "register CALL requires a local entry"
    | .command c, _ => .ok (.published c)
    | .imported _, _ => .error "external CALL needs a relocatable client"
    | .wired req, h => .ok (.candidate req.callee true h.value.use h.wired_use)
    | .periods _ 0 _, _ => .ok .empty
    | .periods c (_+1) _, h => .ok (.candidate c false h.value.use h.periodic_use)
    | .compute i _, _ => .ok (.active i)
  | .template => .error "template requires a supported CALL contract"

theorem detached_exact (q : Invocation r Γ) (site : q.Checked) (p : MasterPulse r) :
    selectFixed .detached q site = .ok (.external p) ↔ q = .imported p := by
  cases q <;> simp [selectFixed]

theorem published_exact (q : Invocation r Γ) (site : q.Checked) (c : CommandImport r) :
    selectFixed .deployment q site = .ok (.published c) ↔ q = .command c := by
  cases q with
  | periods _ n _ => cases n <;> simp [selectFixed]
  | _ => simp [selectFixed]

/-- Indexed admission must preserve the actual request, including any
arguments or public contract and both periodic parameters. -/
def source : Fixed r Γ .indexed → Invocation r Γ
  | .wired req _ => .wired req
  | .imported p _ => .imported p
  | .compute i req _ => .compute i req
  | .periods c n dt _ => .periods c n dt

theorem indexed_exact {q : Invocation r Γ} {site : q.Checked}
    {out} (ok : selectFixed .indexed q site = .ok out) : source out = q := by
  cases q <;> simp [selectFixed] at ok <;> cases ok <;> rfl

/-- Recover the original witness for a selected ABI without storing the
whole invocation twice. In particular a periodic transfer cannot acquire
an invalid period or change its footprint during selection. -/
theorem indexed_checked {q : Invocation r Γ} {site : q.Checked}
    {out} (ok : selectFixed .indexed q site = .ok out) :
    ∃ h : (source out).Checked, h.value = site.value := by
  rw [indexed_exact ok]
  exact ⟨site,rfl⟩

theorem period_positive {q : Invocation r Γ} {site : q.Checked}
    {issued : (Invocation.periods (Γ := Γ) c n dt).Checked}
    (ok : selectFixed .indexed q site = .ok (.periods c n dt issued)) : 0 < dt.cycles := by
  obtain ⟨h,_⟩ := indexed_checked ok
  apply Int.lt_of_not_ge
  intro invalid
  have eq := h.produced
  simp [source,Invocation.summary,invalid,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at eq

/-- The Master frame can project any wired request. A site requiring
registers even here cannot run in a pure scheduled stream. A projection
requirement rules out every frame. -/
def needs (q : Invocation r Γ) (site : q.Checked) : ControlIR.Needs :=
  match selectFixed (.frame true) q site with
  | .ok (.projected ..) => {}
  | .ok (.localService _) => {localState := true}
  | .error _ => {projection := true}

theorem register_exact (c : Callable r ps ts) (xs : Tuple (EntryOperand r) (inputTypes ps))
    (ys : Tuple (EntryOperand r) ts) (master : Bool)
    (site : (Invocation.register (Γ := Γ) c xs ys).Checked) :
    selectFixed (.frame master) (.register c xs ys) site =
      .ok (.localService (.bind c xs ys site.registers)) := rfl

theorem projection_excludes_frame (q : Invocation r Γ) (site : q.Checked)
    (projection : (needs q site).projection) (master : Bool) :
    (selectFixed (.frame master) q site).isOk = false := by
  cases q with
  | wired req =>
    rename_i ps ts
    cases ps <;> cases ts <;> simp [needs,selectFixed] at projection
  | register => contradiction
  | _ => rfl

def framePort (i : BoardId r) := Port.frame (r.boards[i].kind matches .master)

end CatSeq.Source.Transport
