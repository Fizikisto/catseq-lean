import RTMQ.Checker.RTFuncChecker
import RTMQ.Conversion.ScheduleToMachine.BoardPlan
import RTMQ.Replay.ImageReplay

namespace RTMQ.Lowering.IslandChecker
open RTMQ.Spec RTMQ.IR IslandScheduler

abbrev State (k : BoardKind) := NodeState (CohExt k.State)

def project (m : RigidIsland r d) (i : BoardId r) (j : d.Index) (s : State r.boards[i].kind) :
    Option IslandObservation := do
  let sites ← ordered m i
  return sites.foldl (fun obs (due,op) =>
    let cycle := s.wallClock + due.eval j
    op.op.project cycle obs) (observeIsland _ s.ext.board)

/-- Shared by standalone islands and the linked kernel. Both projections
    must succeed, so a failed replay can never match a failed request. -/
def checkPdm (m : RigidIsland r d) (i : BoardId r) (j : d.Index) (s : State r.boards[i].kind)
    (im : Array Word) (fetches : Nat) :
    Option {obs // project m i j s = some obs ∧
      ImageReplay.fetchedPdm im fetches _ s = some obs.pdmWrites} := do
  match h : project m i j s with
  | none => none
  | some obs =>
    if ok : ImageReplay.fetchedPdm im fetches _ s = some obs.pdmWrites then
      return ⟨obs,h,ok⟩
    else none

/-- The PC-zero certificate can also be consumed by clients that embed
    a linear segment in another CFG. -/
def verifyBlock [BoardIO B] (ws : List Instr) (s : NodeState (CohExt B)) (width : Nat) :
    Option {u // VerifiedBlock ws {s with pc := 0} u} :=
  match h : checkRegAlloc ws {s with pc := 0} ⟨s.stk.toNat,width⟩ with
  | none => none
  | some u => some ⟨u,(checkRegAlloc_block_sound h).1⟩

structure Execution [Peripherals E] (im : Array Word) (s : NodeState E) where
  exit : NodeState E
  fetches : Nat
  run : runImage im fetches s = some exit

def Execution.thenRun [Peripherals E] (a : Execution im (s : NodeState E))
    (b : Execution im a.exit) : Execution im s :=
  ⟨b.exit,a.fetches+b.fetches,by rw [runImage_add,a.run,Option.bind_some,b.run]⟩

/-- A real CALL instruction reached by fetching the linked image. Its outgoing
    trace supplies the observable peripheral edges in the same absolute clock. -/
structure IssuedCall {k : BoardKind} (im : Array Word) (s : State k) where
  desired : CycleExpr
  fn : Nat
  target : Nat
  pre : State k
  post : State k
  prefixSteps : Nat
  words : List Instr
  summary : BodySummary
  fetches : Nat
  entered : runImage im 1 pre = some (jumpState pre target)
  traced : CallTrace im target pre words summary fetches
  encoded : EncodedAt im target words
  boundary : CallBoundaryOK summary.toCallBoundary pre.wallClock k pre.ext.board post.ext.board
  reach : runImage im prefixSteps s = some pre
  instruction : im[pre.pc]? = some (encode (.clo ptrAddr (BitVec.ofNat 20 target) .pause))
  execute : runImage im fetches pre = some post
  signature : RTCallContract
  callerWidth : Nat
  expected : IslandObservation
  result : observeIsland k post.ext.board = expected
  clock : post.wallClock = pre.wallClock + signature.roundtripCycles?.getD 0
  duration : signature.roundtripCycles? = some (post.wallClock - pre.wallClock)
  returns : post.pc = pre.pc+1 ∧ post.stk = pre.stk
  frame : CallerFrame pre.stk.toNat callerWidth pre post
  protectedState : kernelValues post = kernelValues pre

/-- Keep the selected path summary, timing and ABI evidence when a
linked CALL is inserted into either kind of execution trace. -/
def IssuedCall.ofCert {entry pre : State k} {code : FuncCode k}
    (desired : CycleExpr) (fn : Nat) (reach : runImage im n entry = some pre)
    (expected : IslandObservation)
    (cert : CertifiedFunctionCall im addr code pre width
      (fun e _ => decide (observeIsland k e.board = expected))) : IssuedCall im entry :=
  ⟨desired,fn,addr,pre,cert.exit,n,cert.words,cert.summary,cert.fetches,cert.entered,
    cert.traced,cert.encoded,cert.boundary,reach,cert.instruction,cert.fetch,
    code.signature,width,expected,of_decide_eq_true cert.result,cert.clock,by
      rw [cert.clock]
      simp [FuncCode.roundtripCycles?,RTCallContract.roundtripCycles?,cert.scheduled],
    ⟨cert.pc,cert.stack⟩,cert.frame,cert.kernel⟩

theorem IssuedCall.complete {s : State k} (c : IssuedCall im s) :
    runImage im (c.prefixSteps+c.fetches) s = some c.post ∧
    c.post.wallClock = c.pre.wallClock + c.signature.roundtripCycles?.getD 0 ∧
    CallerFrame c.pre.stk.toNat c.callerWidth c.pre c.post ∧
    kernelValues c.post = kernelValues c.pre ∧ observeIsland k c.post.ext.board = c.expected := by
  refine ⟨by rw [runImage_add,c.reach,Option.bind_some,c.execute],?_,c.frame,c.protectedState,c.result⟩
  exact c.clock

private def insertCycle (t : Nat) : List Nat → List Nat
  | [] => [t]
  | x :: xs => if t ≤ x then t :: x :: xs else x :: insertCycle t xs

/-- A kernel-reducible ordering of the short timestamp lists at each CALL. -/
def orderCycles (xs : List Nat) := xs.foldr insertCycle []

private theorem mem_insertCycle : v ∈ insertCycle t xs ↔ v = t ∨ v ∈ xs := by
  induction xs with
  | nil => simp [insertCycle]
  | cons x xs ih => by_cases h : t ≤ x <;> simp [insertCycle,h,ih,or_left_comm]

theorem mem_orderCycles : v ∈ orderCycles xs ↔ v ∈ xs := by
  induction xs with
  | nil => simp [orderCycles]
  | cons x xs ih => change v ∈ insertCycle x (orderCycles xs) ↔ v ∈ x :: xs
                    simp only [mem_insertCycle, ih, List.mem_cons]

private theorem insertCycle_perm (t : Nat) (xs : List Nat) :
    (insertCycle t xs).Perm (t :: xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [insertCycle]
    split
    · rfl
    · exact (ih.cons x).trans (List.Perm.swap ..)

private theorem insertCycle_sorted (t : Nat) {xs : List Nat} (h : xs.Pairwise (· ≤ ·)) :
    (insertCycle t xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insertCycle]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    simp only [insertCycle]
    split
    next le =>
      apply List.pairwise_cons.mpr ⟨?_,h⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le
      · exact Nat.le_trans le (head _ hy)
    next gt =>
      apply List.pairwise_cons.mpr ⟨?_,ih tail⟩
      intro y hy
      rcases mem_insertCycle.mp hy with rfl | hy
      · omega
      · exact head y hy

/-- The structural evaluator preserves the Stage 5A timestamp ordering, including duplicates. -/
theorem orderCycles_eq_mergeSort (xs : List Nat) : orderCycles xs = xs.mergeSort := by
  have sorted : (orderCycles xs).Pairwise (· ≤ ·) := by
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact insertCycle_sorted _ ih
  have perm : (orderCycles xs).Perm xs := by
    clear sorted
    induction xs with
    | nil => rfl
    | cons x xs ih => exact (insertCycle_perm x _).trans (ih.cons x)
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm) sorted
  · simpa using (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; omega) (by simp; omega) xs)
  · exact perm.trans (List.mergeSort_perm ..).symm

def IssuedCall.edges {s : State k} (c : IssuedCall im s) :=
  let prior := (observeIsland k c.pre.ext.board).trace
  let after := (observeIsland k c.post.ext.board).trace
  let commits := (after.take (after.length-prior.length)).map ObsEvent.cycle
  let switches := c.summary.pdmWrites.map (fun w => c.pre.wallClock+w.cycle)
  orderCycles (commits ++ switches)

structure CallExecution {k : BoardKind} (im : Array Word) (s : State k) extends Execution im s where
  calls : List (IssuedCall im s)

private theorem encodedBody {id : Nat} {block : LinkBlock} (linked : linkProgram bs = some (sym,im)) (hb : bs[id]? = some block)
    (entry : sym.entryPc[id]? = some pc) : EncodedAt im pc block.body := by
  obtain ⟨p⟩ := linkProgram_slice linked hb
  have eq := Option.some.inj (entry.symm.trans p.entry)
  subst pc
  intro j hj
  have hw := p.encoded j (by simp; omega)
  rw [List.getElem_append_left hj] at hw
  exact hw

private def runSegments (p : Scheduled k stk mode span) (j callerF : Nat) (sym : SymTab)
    (im : Array Word) (linked : linkProgram (p.blocks j) = some (sym,im)) (entry : State k) :
    Option (CallExecution im entry) := do
  let mut path : Execution im entry := ⟨entry,0,rfl⟩
  let mut calls := []
  for (seg,id) in p.segments.zipIdx do
    let s := path.exit
    match seg.target with
    | none =>
      let part ← checkPath (p.blocks j) sym s none [(id,true)]
      path := path.thenRun ⟨part.exit,part.fetches,link_cfg_sound linked part.sound⟩
    | some call =>
      match hb : (p.blocks j)[id]? with
      | none => return ← none
      | some placed =>
        if ok : sym.entryPc[id]? = some s.pc ∧ s.pc+placed.body.length ≤ ichCapacity ∧
            placed.body.all Instr.pcIndependent ∧ placed.term = .call call.entry (id+1) then
          let ⟨u,body⟩ ← checkPlacedBody s placed.body ⟨s.stk.toNat,callerF⟩
          guard (u.wallClock == entry.wallClock+call.due.eval j)
          let code ← p.library.functions[call.fn]?
          let addr ← sym.entryPc[call.entry]?
          let expected := call.effect u.wallClock (observeIsland k u.ext.board)
          let cert ← checkFunctionCall im addr code u callerF
            (fun e _ => decide (observeIsland k e.board = expected.snapshot))
          let prefixRun := runBody_fetch _ im s u (encodedBody linked hb ok.1)
            (List.all_eq_true.mp ok.2.2.1) ok.2.1 body
          let prefixRun := path.thenRun ⟨u,placed.body.length,prefixRun⟩
          calls := IssuedCall.ofCert call.desired call.fn prefixRun.run expected.snapshot cert :: calls
          path := prefixRun.thenRun ⟨cert.exit,_,cert.fetch⟩
        else return ← none
  return ⟨path,calls.reverse⟩

structure CallKey where
  desired : CycleExpr
  fn : Nat
  cycle : Nat
  args : List Word
  callerWidth : Nat
  deriving DecidableEq

/-- Compare the source roster with actual fetch witnesses, including identity,
    logical anchor, physical issue, projected private inputs and caller width. This also certifies the zero-call case. -/
def callRoster (m : RigidIsland r d) (i : BoardId r) (j : d.Index) (base width : Nat) :
    Option (List CallKey) := do
  let sites ← ordered m i
  return sites.filterMap fun (due,site) => match site.op with
    | .callIso fn args _ => some ⟨site.desired,fn,base+due.eval j,args,width⟩
    | _ => none

def IssuedCall.key {s : State k} (c : IssuedCall im s) : CallKey :=
  ⟨c.desired,c.fn,c.pre.wallClock,returnValues c.signature.inputs c.pre,c.callerWidth⟩

theorem IssuedCall.inputs {s : State k} (c : IssuedCall im s) (request : CallKey)
    (equal : c.key = request) :
    request.args.length = c.signature.inputs.val ∧ request.callerWidth = c.callerWidth ∧
    ∀ i : Nat, i < request.args.length →
      request.args[i]? = some (c.pre.tcsMem.getD (argAddress i) 0) := by
  subst request
  simp [key,returnValues]
  intro i hi
  exact ⟨i,by rw [List.getElem?_eq_getElem (by simpa using hi),List.getElem_range],rfl⟩

/-- Compare each physical DSP write with the ordered operations and the
    fetched call summaries, starting with the caller's real crossbar. -/
def servoRefinement (m : RigidIsland r d) (i : BoardId r) (s : State r.boards[i].kind)
    (out : State r.boards[i].kind) (calls : List (IssuedCall im s)) : Bool := Id.run do
  let checkServo : (k : BoardKind) → k.State → k.State → List (CycleExpr × Site k) → Bool
    | .rsp, a, b, sites => Id.run do
      let mut calls := calls.map IssuedCall.summary
      let mut expected := #[]
      for (_,site) in sites do
        match site.op with
        | .peripheral op => expected := expected ++ (op.lower 19).servoWrites.toArray
        | .callIso .. =>
          let call :: more := calls | return false
          expected := expected ++ call.servoWrites.toArray
          calls := more
      return rspSafeRun a b && rspRunWrites a b == some expected.toList
    | _, _, _, _ => true
  if r.boards[i].kind matches .rsp then
    let some sites := ordered m i | return false
    return checkServo _ s.ext.board out.ext.board sites
  return true

structure Checked (m : RigidIsland r d) (i : BoardId r) (j : d.Index) (s : State r.boards[i].kind)
    (im : Array Word) (width : Nat) extends CallExecution im s where
  roster : callRoster m i j s.wallClock width = some (calls.map IssuedCall.key)
  running : exit.holdAt = none ∧ exit.resumeMisaligned = false ∧ exit.fetchAt = exit.wallClock
  kernel : kernelValues exit = kernelValues s
  stack : exit.stk = s.stk
  frame : CallerFrame s.stk.toNat width s exit
  clock : exit.wallClock = s.wallClock + m.duration.eval (d.param j)
  refinement : ∃ obs, project m i j s = some obs ∧
    obs.snapshot = observeIsland _ exit.ext.board ∧
    ImageReplay.fetchedPdm im fetches _ s = some obs.pdmWrites
  servo : servoRefinement m i s exit calls = true

private def validate (m : RigidIsland r d) (i : BoardId r) (j : d.Index) (s : State r.boards[i].kind)
    (im : Array Word) (exec : CallExecution im s) (width : Nat) : Option (Checked m i j s im width) := do
  if hp : (exec.exit.holdAt = none ∧ exec.exit.resumeMisaligned = false ∧
      exec.exit.fetchAt = exec.exit.wallClock) ∧ kernelValues exec.exit = kernelValues s ∧
      exec.exit.stk = s.stk ∧ frameOK s exec.exit width then
    let obs ← checkPdm m i j s im exec.fetches
    if h : exec.exit.wallClock = s.wallClock + m.duration.eval (d.param j) ∧
      obs.val.snapshot = observeIsland _ exec.exit.ext.board ∧
      callRoster m i j s.wallClock width = some (exec.calls.map IssuedCall.key) ∧
      servoRefinement m i s exec.exit exec.calls = true then
      return ⟨exec,h.2.2.1,hp.1,hp.2.1,hp.2.2.1,frameChecked _ _ width hp.2.2.2,h.1,
        ⟨obs.val,obs.property.1,h.2.1,obs.property.2⟩,h.2.2.2⟩
    else none
  else none

def check {m : RigidIsland r d} (p : BoardPlan mode m i stk backedgeGap) (j : d.Index) (s : State r.boards[i].kind)
    : Option (Σ im, Checked (r := r) (d := d) m i j s im p.callerWidth) := do
  let callerF := p.callerWidth
  guard (!s.pendingResume && s.pc == 0 && s.stk.toNat == stk && stk+32+callerF ≤ tcsCapacity)
  let code := p.code
  match hl : linkProgram (code.blocks j) with
  | none => none
  | some (sym,im) =>
    let run ← runSegments code j callerF sym im hl s
    return ⟨im,← validate m i j s im run callerF⟩

/-- Assemble dependent certificates for a finite hardware inventory or scan. -/
private def collect : (n : Nat) → {F : Fin n → Type u} →
    ((i : Fin n) → Option (F i)) → Option ((i : Fin n) → F i)
  | 0, _, _ => some (fun i => Fin.elim0 i)
  | n+1, _, f => do
    let head ← f 0
    let tail ← collect n (fun i => f i.succ)
    return Fin.cases head tail

structure Input (k : BoardKind) where
  functions : Array (RTFunc k) := #[]
  entry : State k
  callerWidth : Nat := 0

abbrev RigInput (r : Rig) := (i : BoardId r) → Input r.boards[i].kind

/-- Simultaneous logical call anchors are a family at this scan point. Check
    absolute instruction issue and each cycle-stamped peripheral commit. -/
def familyAligned (param : Nat) {images : BoardId r → Array Word}
    {entry : (i : BoardId r) → State r.boards[i].kind}
    (calls : (i : BoardId r) → List (IssuedCall (images i) (entry i))) : Bool :=
  (List.finRange r.boards.size).all fun i => (calls i).all fun a =>
    (List.finRange r.boards.size).all fun k => i == k || (calls k).all fun b =>
      a.desired.eval param != b.desired.eval param ||
        (a.pre.wallClock == b.pre.wallClock && a.edges == b.edges)

theorem familyCall_lockstep {images : BoardId r → Array Word}
    {entry : (i : BoardId r) → State r.boards[i].kind}
    {calls : (i : BoardId r) → List (IssuedCall (images i) (entry i))}
    {i k : BoardId r} {a : IssuedCall (images i) (entry i)} {b : IssuedCall (images k) (entry k)}
    (ok : familyAligned param calls) (distinct : i ≠ k) (ha : a ∈ calls i) (hb : b ∈ calls k)
    (same : a.desired.eval param = b.desired.eval param) :
    a.pre.wallClock = b.pre.wallClock ∧ a.edges = b.edges := by
  have row := List.all_eq_true.mp ok i (List.mem_finRange i)
  have col := List.all_eq_true.mp (List.all_eq_true.mp row a ha) k (List.mem_finRange k)
  simp [distinct] at col
  simpa [same] using col b hb

def CallMatches (g : CallGrid r) (i : BoardId r) {k : BoardKind} {s : State k} (c : IssuedCall im s) (param : Nat) : Bool :=
  g.members.contains (i,c.fn) && c.desired.eval param ==
    g.issue.eval param + r.boards[i].trigSkew + r.boards[i].outputDelay 0

def projectedEdges (g : CallGrid r) (i : BoardId r) (issue : Nat) :=
  orderCycles ((g.expandedEvents.filter (·.board == i)).map (fun e => issue + e.cycle - e.delay))

def gridPdmOK (mask value : Word) (s : State k) : Bool :=
  mask == 0 || (observeIsland k s.ext.board).rf.any (fun rf => ((rf.pdm ^^^ value) &&& mask) == 0)

def projectedRow (g : CallGrid r) (i : BoardId r) (issue : Nat) {k : BoardKind} {s : State k} (c : IssuedCall im s) : Bool :=
  gridPdmOK (g.pdmInput i).1 (g.pdmInput i).2 c.pre &&
    c.pre.wallClock == issue && c.post.wallClock == issue + g.duration && c.edges == projectedEdges g i issue

/-- Each member is a unique fetched CALL. The grid comes from source deadlines and
    contains only the genuine edges requested on the corresponding board. -/
def projectedAligned (g : CallGrid r) (param issue : Nat) {images : BoardId r → Array Word}
    {entry : (i : BoardId r) → State r.boards[i].kind}
    (calls : (i : BoardId r) → List (IssuedCall (images i) (entry i))) :=
  !g.members.isEmpty && (g.members.map Prod.fst).Nodup &&
  g.events.all (fun e => (g.members.map Prod.fst).contains e.board && e.delay ≤ e.cycle) &&
  g.members.all fun (i,id) =>
    match (calls i).filter (fun c => CallMatches g i c param && c.fn == id) with
    | [c] => projectedRow g i issue c
    | _ => false

theorem familyCall_projected_lockstep {g : CallGrid r} {images : BoardId r → Array Word}
    {entry : (i : BoardId r) → State r.boards[i].kind}
    {calls : (i : BoardId r) → List (IssuedCall (images i) (entry i))}
    {i : BoardId r} {id : Nat} (ok : projectedAligned g param issue calls) (member : (i,id) ∈ g.members) :
    ∃ c ∈ calls i, c.fn = id ∧ gridPdmOK (g.pdmInput i).1 (g.pdmInput i).2 c.pre ∧ c.pre.wallClock = issue ∧
      c.post.wallClock = issue + g.duration ∧ c.edges = projectedEdges g i issue := by
  have rows := (Bool.and_eq_true_iff.mp ok).2
  have row := List.all_eq_true.mp rows (i,id) member
  dsimp only at row
  split at row
  next c found =>
    have h := List.mem_filter.mp (show c ∈ _ from found ▸ List.mem_cons_self)
    obtain ⟨⟨⟨gate,start⟩,finish⟩,events⟩ := by simpa [projectedRow] using row
    exact ⟨c,h.1,by simpa using (Bool.and_eq_true_iff.mp h.2).2,gate,start,finish,events⟩
  next => contradiction

/-- The same source cycle on different boards gives the same absolute effect
    time after calibration, even when their raw CSR timestamps differ. -/
theorem projected_edge_at {g : CallGrid r} {e : GridEdge r} (inGrid : e ∈ g.events)
    (calibrated : e.delay ≤ e.cycle) {k : BoardKind} {s : State k} (c : IssuedCall im s)
    (exactEdges : c.edges = projectedEdges g e.board issue) :
    ∃ raw ∈ c.edges, raw + e.delay = issue + e.cycle := by
  refine ⟨issue + e.cycle - e.delay,?_,by omega⟩
  rw [exactEdges,projectedEdges,mem_orderCycles]
  exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨List.mem_append_left _ inGrid,by simp⟩,rfl⟩

def alignedCalls (m : RigidIsland r d) (param : Nat) {images : BoardId r → Array Word}
    {entry : (i : BoardId r) → State r.boards[i].kind}
    (calls : (i : BoardId r) → List (IssuedCall (images i) (entry i))) :=
  m.grids.all (fun g => match g.members with
    | [] => false
    | (first,_) :: _ => projectedAligned g param
        ((entry first).wallClock + m.lead + g.issue.eval param) calls) &&
    familyAligned param (fun i => (calls i).filter (fun c => !m.grids.any (fun g => CallMatches g i c param)))

/-- Sites and every CALL grid reference must belong to the selected domain. -/
def contained (m : RigidIsland r d) (active : BoardId r → Bool) : Bool :=
  (List.finRange r.boards.size).all (fun i => active i || (m.sites i).isEmpty) &&
  m.grids.all fun g => g.members.all (fun row => active row.1) && g.events.all (fun e => active e.board)

theorem inactive_empty (ok : contained m active) (off : active i = false) : m.sites i = [] := by
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 i (List.mem_finRange i)
  simpa [off] using row

/-- Quantify over physical ids, with a membership witness before any
    preparation, image or replay can be requested. -/
private def selected (active : BoardId r → Bool) {F : (i : BoardId r) → active i → Type}
    (f : (i : BoardId r) → (h : active i) → Option (F i h)) :
    Option ((i : BoardId r) → (h : active i) → F i h) :=
  collect r.boards.size fun i => do
    if h : active i then
      let out ← f i h
      return fun _ => out
    else return fun a => False.elim (h a)

private def alignedMembers (m : RigidIsland r d) (inputs : RigInput r) (active : BoardId r → Bool)
    (j : d.Index) (width : (i : BoardId r) → active i → Nat)
    (runs : (i : BoardId r) → (h : active i) →
      Σ im, Checked m i j (inputs i).entry im (width i h)) : Bool :=
  -- The existing alignment relation only needs the calls. At an excluded
  -- address the list is empty, with no executed image or processor state.
  alignedCalls m (d.param j) (entry := fun i => (inputs i).entry)
    (images := fun i => if h : active i then (runs i h).1 else #[]) fun i => by
      by_cases h : active i
      · simp only [dite_eq_left h]
        exact (runs i h).2.calls
      · exact []

/-- One linked execution at the fixed point. Only the active board set is traversed. -/
structure PointRun (mode : WaitMode) (m : RigidIsland r ⟨0,0⟩) (inputs : RigInput r)
    (active : BoardId r → Bool := fun _ => true) where
  inside : contained m active
  planAt : (i : BoardId r) → active i → BoardPlan mode m i (inputs i).entry.stk.toNat
  planned : ∀ i h, prepare mode m i (inputs i).functions (inputs i).entry.stk.toNat
    (inputs i).callerWidth = some (planAt i h)
  runAt : (i : BoardId r) → (h : active i) →
    Σ im, Checked m i 0 (inputs i).entry im (planAt i h).callerWidth
  images : ∀ i h, check (planAt i h) 0 (inputs i).entry = some (runAt i h)
  aligned : alignedMembers m inputs active 0 (fun i h => (planAt i h).callerWidth) runAt

def checkPoint (mode : WaitMode) (m : RigidIsland r ⟨0,0⟩) (inputs : RigInput r)
    (active : BoardId r → Bool := fun _ => true) : Option (PointRun mode m inputs active) := do
  if hi : contained m active then
    let prepared ← selected active fun i _ =>
      let input := inputs i
      match h : prepare mode m i input.functions input.entry.stk.toNat input.callerWidth with
      | none => none
      | some plan => some (⟨plan,h⟩ : {p // prepare mode m i input.functions input.entry.stk.toNat
          input.callerWidth = some p})
    let plans := fun i h => (prepared i h).val
    let runs ← selected active fun i h =>
      match ok : check (plans i h) 0 (inputs i).entry with
      | none => none
      | some run => some (⟨run,ok⟩ : {v // check (plans i h) 0 (inputs i).entry = some v})
    if ok : alignedMembers m inputs active 0 (fun i h => (plans i h).callerWidth)
        (fun i h => (runs i h).val) then
      return ⟨hi,plans,fun i h => (prepared i h).property,fun i h => (runs i h).val,
        fun i h => (runs i h).property,ok⟩
    else none
  else none

theorem PointRun.sound {m : RigidIsland r ⟨0,0⟩} {inputs : RigInput r} {active : BoardId r → Bool} (exec : PointRun mode m inputs active)
    (i : BoardId r) (hi : active i := by decide) :
    let ⟨im,out⟩ := exec.runAt i hi
    runImage im out.fetches (inputs i).entry = some out.exit ∧
      out.exit.wallClock = (inputs i).entry.wallClock + m.duration.eval 0 ∧
      ∃ obs, project m i 0 (inputs i).entry = some obs ∧
        obs.snapshot = observeIsland _ out.exit.ext.board ∧
        ImageReplay.fetchedPdm im out.fetches _ (inputs i).entry = some obs.pdmWrites := by
  exact ⟨(exec.runAt i hi).2.run,(exec.runAt i hi).2.clock,(exec.runAt i hi).2.refinement⟩

theorem PointRun.lockstep {m : RigidIsland r ⟨0,0⟩} {inputs : RigInput r} {active : BoardId r → Bool} (exec : PointRun mode m inputs active)
    (i k : BoardId r) (hi : active i := by decide) (hk : active k := by decide) :
    (exec.runAt i hi).2.exit.wallClock - (inputs i).entry.wallClock =
    (exec.runAt k hk).2.exit.wallClock - (inputs k).entry.wallClock := by
  rw [(exec.runAt i hi).2.clock,(exec.runAt k hk).2.clock]
  omega

/-- Endpoint certificates for the three-word timer on the whole domain. -/
theorem symbolicTimerBounds {x y : CycleExpr} (h : timerBounds span x y)
    (j : Fin (span+1)) : 11 ≤ y.eval j - x.eval j ∧ y.eval j - x.eval j ≤ 2^32 := by
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp h
  have hj : j.val ≤ span := Nat.le_of_lt_succ j.isLt
  have a := before_sound lo hj
  have b := before_sound hi hj
  simp only [later,Scheduling.CycleExpr.eval,Gap.Load.minDelay,Gap.Load.maxDelay,Gap.Load.offset,timMinLoad] at a b ⊢
  omega

theorem symbolicTimer_sound [BoardIO B] (s : NodeState (CohExt B)) {x y : CycleExpr}
    (bounds : timerBounds span x y) (j : Fin (span+1)) (q : Quiet s)
    (room : s.pc+2 < ichCapacity) (clear : s.pendingResume = false) :
    let delta := y.eval j-x.eval j
    ∃ u, runBody s ((Piece.timer (mode := .loopFixed3Word) x y bounds).emit j) = some u ∧
      u.pc = s.pc+3 ∧ u.wallClock = s.wallClock+delta ∧ u.holdAt = none ∧
      u.fetchAt = u.wallClock ∧ u.ext.deadline = none ∧ waitView u = waitView s ∧
      (∀ t, t ≤ s.wallClock → t ≤ u.wallClock) := by
  obtain ⟨lo,hi⟩ := symbolicTimerBounds bounds j
  obtain ⟨_,u,run,pc,clock,free,fetch,idle,view,_⟩ :=
    wait_tim_sound s _ lo hi q room clear
  exact ⟨u,run,pc,clock,free,fetch,idle,view,fun _ h => clock ▸ Nat.le_trans h (Nat.le_add_right ..)⟩

end RTMQ.Lowering.IslandChecker
