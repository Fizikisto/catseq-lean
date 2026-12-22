import Conversion.CatSeqToRTMQ.Indexed.Point
import RTMQ.Checker.Pulse

namespace CatSeq.Source
open RTMQ.IR RTMQ.Spec RTMQ.Lowering

namespace MasterPulse
open Call.Pulse
variable {r : Rig} (p : MasterPulse r)

def expected (s : NodeState MasterExt) : List ObsEvent :=
  let t := s.wallClock + p.first
  let before := s.ext.board.ttl
  ⟨t+p.timing.duration,ttlAddr,p.mask,before &&& ~~~p.mask,none⟩ ::
    ⟨t,ttlAddr,p.mask,before ||| p.mask,none⟩ :: s.ext.board.trace

/-- Frame and quiet-core checks are shared with the ordinary CALL checker.
The initial TTL level is arbitrary, but the pin must be an output. -/
def acceptsEntry (s : NodeState MasterExt) (callerWidth : Nat) : Bool :=
  s.holdAt.isNone && !s.resumeMisaligned && s.fetchAt == s.wallClock &&
    s.ext.deadline.isNone && s.pc + 1 < ichCapacity &&
    s.stk.toNat + 32 + callerWidth ≤ tcsCapacity &&
    s.rsm == 4 && !s.pendingResume && s.chiStaged.isNone && s.gloStaged.isNone &&
    (s.ext.board.dio.getD 0 0 &&& p.mask) == 0 &&
    (s.ext.board.trace.head?.all fun e => e.cycle < s.wallClock) &&
    @decide (linkReadable s) (by unfold linkReadable;infer_instance)

theorem entry {s : Master.State} {width} (h : p.acceptsEntry s width) :
    Call.Pulse.Input p.mask s ∧ s.pc+1 < ichCapacity ∧ s.stk.toNat+32+width ≤ tcsCapacity := by
  simp only [acceptsEntry,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true',
    beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨free,align⟩,clock⟩,idle⟩,bound⟩,stk⟩,on⟩,clear⟩,clean⟩,_⟩,dio⟩,past⟩,link⟩ := h
  refine ⟨⟨⟨⟨⟨⟨free,align,clock.symm,by omega⟩,idle⟩,on,clear,clean⟩,link⟩,dio,?_⟩,bound,stk⟩
  cases g : s.ext.board.trace.head? <;> simp [g] at past ⊢
  exact past

def observes (s : NodeState MasterExt) (e : MasterExt) (_ : List Word) : Bool :=
  e.board.trace == p.expected s && e.board.ttl == (s.ext.board.ttl &&& ~~~p.mask)

def changes := edges p.mask p.first p.timing.duration

/-- The static certificate retains the decoded instruction constraints and
closed ABI. The concrete execution remains a separate diagnostic. -/
structure Provider (r : Rig) where
  private mk ::
  abi : MasterPulse r
  body : IsoBody .master
  calibrated : abi.calibrated
  leaf : body.frame = none
  closed : body.returns = 0
  shape : Call.Pulse.Trace abi.mask 10 (parseTimedWords body.words) abi.changes
  cost : body.overhead + body.cycles = abi.timing.completion

private def certify (abi : MasterPulse r) (body : IsoBody .master) : Except String (Provider r) := do
  let some trace := inspectTrace abi.mask 10 (parseTimedWords body.words)
    | throw "unsupported pulse instruction"
  unless validExport abi.symbol do throw "unqualified or noncanonical symbol"
  if h : abi.calibrated = true ∧ body.frame = none ∧ body.returns = 0 ∧
      trace.val = abi.changes ∧
      body.overhead + body.cycles = abi.timing.completion then
    return ⟨abi, body, h.1, h.2.1, h.2.2.1, h.2.2.2.1 ▸ trace.property, h.2.2.2.2⟩
  throw "unsupported leaf instructions or return cost"

/-- Check an independently implemented leaf, including the actual return word.
There is no caller-supplied proof of timing, clobbers or preconditions. -/
def verifyImplementation (abi : MasterPulse r) (image : Array Word) : Except String (Provider r) := do
  let some last := image.back? | throw "missing return"
  let some words := image.pop.toList.mapM decode | throw "unknown instruction"
  unless words.map encode == image.pop.toList do throw "noncanonical code"
  let some summary := (auditCallWords .master false words).attach | throw "invalid body"
  let b : IsoBody .master := ⟨words,codeCycles words,none,0,summary.val,summary.property,rfl⟩
  unless last == encode b.retWord do throw "wrong return"
  certify abi b

def resultBoard (s : Master.State) : MasterState :=
  {s.ext.board with ttl := s.ext.board.ttl &&& ~~~p.mask,trace := p.expected s}

/-- What a caller needs at a resolved symbol. No private body, fetch count,
or replay assumption appears in the contract. -/
structure Installed (im : Array Word) (pc : Nat) : Prop where
  calibrated : p.calibrated
  bound : pc < ichCapacity
  issue : 10 ≤ p.first
  drain : p.first + p.timing.duration + 1 + 10 ≤ p.timing.completion
  run : ∀ (s : Master.State) (width : Nat), p.acceptsEntry s width →
    im[s.pc]? = some (encode (.clo ptrAddr (BitVec.ofNat 20 pc) .pause)) →
    ∃ v, Call.Return im s v p.timing.completion ∧ v.ext.board = p.resultBoard s

variable {im : Array Word} {pc : Nat}

theorem Provider.refines (c : Provider r)
    (room : pc + c.body.words.length < ichCapacity)
    (code : EncodedAt im pc (c.body.prefixWords ++ [c.body.retWord])) :
    c.abi.Installed im pc := by
  have range := c.shape.range
  simp only [changes,edges,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq] at range
  rw [← codeCycles,c.body.cost] at range
  have bound : pc < ichCapacity := by omega
  have cost := c.cost
  simp [IsoBody.overhead,c.leaf] at cost
  refine ⟨c.calibrated,bound,by omega,by omega,?_⟩
  intro s width legal callWord
  obtain ⟨q,cont,_⟩ := MasterPulse.entry _ legal
  let addr := BitVec.ofNat 20 pc
  have addrPc : addr.toNat = pc := by
    change pc < 131072 at bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]; omega
  let start := jumpState s pc
  have input : Call.Pulse.Input c.abi.mask start :=
    ⟨q.core.jump bound,q.direction,fun e he => Nat.lt_of_lt_of_le (q.past e he) (Nat.le_add_right _ 10)⟩
  have space : start.pc + ((parseTimedWords c.body.words).flatMap TimedWord.words).length < ichCapacity := by
    rw [parseTimedWords_exact];exact room
  obtain ⟨u,exec,_,out⟩ := c.shape.exec (base := s.wallClock) input rfl space
  have static := c.shape.independent
  rw [parseTimedWords_exact] at static exec
  rw [← codeCycles,c.body.cost] at exec
  obtain ⟨v,ret,post,_⟩ := Call.Body.returned (fn := addr) (u := u) q.core
    (by rw [addrPc];exact bound) cont callWord c.leaf static (by rw [addrPc];exact room)
    (by rw [addrPc];exact code) (by rw [addrPc];exact exec)
  rw [c.cost] at ret
  exact ⟨v,ret,by rw [post,out,changes,levels];rfl⟩

/-- A local leaf does not need a portable symbol. It uses the same
instruction and exit proof as a separately installed implementation. -/
theorem local_refines (body : IsoBody .master) (calibrated : p.calibrated)
    (leaf : body.frame = none) (closed : body.returns = 0)
    (trace : (inspectTrace p.mask 10 (parseTimedWords body.words)).map Subtype.val = some p.changes)
    (cost : body.overhead + body.cycles = p.timing.completion)
    (room : pc + body.words.length < ichCapacity)
    (code : EncodedAt im pc (body.prefixWords ++ [body.retWord])) :
    p.Installed im pc := by
  obtain ⟨⟨_,shape⟩,_,eq⟩ := Option.map_eq_some_iff.mp trace
  change _ = p.changes at eq
  exact Provider.refines ⟨p,body,calibrated,leaf,closed,eq ▸ shape,cost⟩ room code

/-- Both executions are derived from the two installed instances. -/
theorem substitute (a : p.Installed im pc) (b : p.Installed other addr)
    {s width} (entry : p.acceptsEntry s width)
    (left : im[s.pc]? = some (encode (.clo ptrAddr (BitVec.ofNat 20 pc) .pause)))
    (right : other[s.pc]? = some (encode (.clo ptrAddr (BitVec.ofNat 20 addr) .pause))) :
    ∃ u v, Call.Return im s u p.timing.completion ∧ Call.Return other s v p.timing.completion ∧
      u.ext.board = v.ext.board ∧ u.wallClock = v.wallClock ∧ u.pc = v.pc ∧
      u.stk = v.stk ∧ kernelValues u = kernelValues v := by
  obtain ⟨u,x,hx⟩ := a.run _ _ entry left
  obtain ⟨v,y,hy⟩ := b.run _ _ entry right
  exact ⟨u,v,x,y,hx.trans hy.symm,x.clock.trans y.clock.symm,x.resume.trans y.resume.symm,
    x.frame.stack.trans y.frame.stack.symm,(x.frame.frame width).2.trans (y.frame.frame width).2.symm⟩

theorem Installed.window {s width} (h : p.Installed im pc)
    (legal : p.acceptsEntry s width)
    (word : im[s.pc]? = some (encode (.clo ptrAddr (BitVec.ofNat 20 pc) .pause)))
    (start : Int) (reentry : Nat) :
    let w := p.window id start p.width reentry
    (s.wallClock : Int) = w.issue →
      ∃ v, Call.Return im s v p.timing.completion ∧ v.ext.board = p.resultBoard s ∧
        w.rising = (s.wallClock : Int) + p.first ∧
        w.falling = (s.wallClock : Int) + p.first + p.width ∧
        w.release = (v.wallClock : Int) + reentry ∧
        (∀ e ∈ v.ext.board.trace.head?, e.cycle < v.wallClock) := by
  intro w startAt
  obtain ⟨v,ret,out⟩ := h.run _ _ legal word
  obtain ⟨hi,lo,_,release⟩ := p.fixed_window h.calibrated start reentry
  refine ⟨v,ret,out,startAt.symm ▸ hi,?_,?_,?_⟩
  · change w.falling = w.rising + p.width at lo
    rw [lo,hi,startAt]
  · rw [release,ret.clock]
    simp [Scheduling.CallTiming.rearm,timing,CallPlan.pulse]
    change (w.issue + _) = _
    rw [← startAt]; omega
  · rw [out,ret.clock]
    simp [resultBoard,expected]
    have := h.drain
    omega

/-- Project and allocate once. Check the independent literal source
observation against the static instruction profile and inferred clobbers. -/
def extract (owner : Lean.Name) (f : Callable r [] []) : Except String (Provider r) := do
  if owner.isAnonymous || f.name.isEmpty then throw "unqualified export"
  let src := (← f.body).region.reference (← Template.Schema.empty.bind []) 0 0
  let [(.device (.ttl ch (.lit true)),start), (.device (.ttl last (.lit false)),stop)] :=
    src.events | throw "expected one literal pulse"
  let .master i hm pin := ch.pin | throw "expected Master output"
  unless ch == last && ch.lead == 0 && start == 0 && stop == src.cursor && 0 < stop.cycles do
    throw "expected a positive zero-lead pulse"
  let (contract,state) ← (f.install).run {}
  let [b] := contract.boards | throw "expected one board"
  let abi : MasterPulse r := ⟨owner ++ Lean.Name.mkSimple f.name, i, hm, pin,
    b.timing.origin, b.timing.duration, b.timing.completion⟩
  unless b.member.handle.board == i && b.member.handle.clobbers == [ch.endpoint] &&
      b.signature.leaf && b.signature.inputs == 0 && b.signature.outputs == 0 &&
      abi.timing.duration == stop.cycles.toNat && abi.timing.origin ≥ r.boards[i].issueDelay pin.val do
    throw "invalid Master leaf contract"
  let (code,_) ← (CompileM.registeredCode i b.member.handle.id).run state
  let masterCode : FuncCode .master := hm ▸ code
  let some body := masterCode.isoBody? | throw "expected fixed body"
  certify abi body

end MasterPulse
end CatSeq.Source
