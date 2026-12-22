import RTMQ.Linking.Relocation
import Pipeline.RTMQ.Parameters
import Pipeline.RTMQ.Onboard.Timing
import Conversion.CatSeqToRTMQ.Host.Schedule
import RTMQ.Controller.Onboard
import RTMQ.Conversion.FuncToMachine.RTFuncCompiler

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source Conversion.CatSeqToRTMQ.Host RTMQ.Spec RTMQ.IR RTMQ.Lowering
open RTMQ.Controller.Onboard

variable {s : Schema} {r : Rig}

inductive Codec (s : Schema) where
  | ticks (column : s.Index)
  | rf (destination : CsrAddr) (value : Template.Operand s Word)

def Codec.word (b : Binding s) : Codec s → Word
  | .ticks i => BitVec.ofInt 32 b.values[i].scalar
  | .rf _ value => value.eval b

/-- One use of a prepared timer. The same word may have several consumers. -/
structure Arm (s : Schema) where
  block : Nat
  slot : Nat
  arm : Time s
  nextFetch : Time s
  timer : Timer s
  exact : timer.delay = nextFetch - arm

def Arm.term (a : Arm s) (next : Nat) : RelocTerm := .preparedWait (window a.slot) next

def Arm.instr (a : Arm s) : Instr := timerLoadReg (window a.slot)

structure Plan (s : Schema) where
  private mk ::
  arms : Array (Arm s) := #[]
  inputs : Array (Codec s) := #[]
  timers : Array (Timer s) := #[]
  blocks : Array LinkBlock := #[]
  service : Array LinkBlock := #[]
  /-- End of a drained body and start after its wake, in local block indices. -/
  cuts : Array (Nat × Nat) := #[]
  imports : Array (Lean.Name × String × Nat) := #[]

def Plan.payload (p : Plan s) (b : Binding s) := p.inputs.toList.map (Codec.word b)

def gap (p : Plan s) (arm nextFetch : Time s) (base := 0) : Except String (Plan s) := do
  let d := nextFetch - arm
  let n := base+p.blocks.size+1
  if d.lower == d.upper then
    unless d.bounds.fits ⟨0,2^32⟩ do throw "invalid fixed gap"
    let k := d.lower.cycles.toNat
    let words := Gap.emit .fixed k
    return {p with blocks := p.blocks.push ⟨words,.fallthrough n⟩}
  match hj : p.timers.findFinIdx? (fun t => t.delay == d) with
  | none => throw "missing timer allocation"
  | some j =>
    have eq : p.timers[j].delay = d := eq_of_beq (Array.findFinIdx?_eq_some_iff.mp hj).1
    let use : Arm s := ⟨base+p.blocks.size,p.inputs.size+j.val,arm,nextFetch,p.timers[j],eq⟩
    let block : LinkBlock := ⟨[],use.term n⟩
    return {p with blocks := p.blocks.push block, arms := p.arms.push use}

/-- Fixed packet setup may write local scratch, never a persistent
    slot, link register or the driver. Preserve the one-tick issue model. -/
def packetWord (w : Instr) : Bool :=
  w.isLinearBody && w.flow == .next && match w with
    | .glo r _ | .ghi r _ => 2 ≤ r.toNat && r.toNat < RTMQ.RegisterWindow.reservedBase.toNat
    | .sfs _ (.direct _) => true
    | .chi a _ | .clo a .. | .amk a .. => a != stkAddr && a != rsmAddr && a != timAddr
    | _ => false

/-- A relocation consumes one input slot. A wide field keeps its high
cycle free and commits the entire prepared word on the low cycle. -/
private def render : Nat → List (Materialization s) → List Instr
  | _, [] => []
  | n, .fixed w :: xs => w :: render n xs
  | n, .wide a _ :: xs =>
    .nop .next :: amkWriteSubfile a (.reg (window n)) :: render (n+1) xs
  | n, .narrow a _ :: xs => amkWriteSubfile a (.reg (window n)) :: render (n+1) xs

def materialize (offset : Nat) (work : List (Materialization s)) :=
  ((Materialization.inputs work).map (fun (addr,v) => Codec.rf addr v), render offset work)

/-- The sizing fact holds before admission, including a zero-valued high
half. In particular no binding can change the length of an accepted packet. -/
theorem materialize_width (n : Nat) (xs : List (Materialization s)) :
    (materialize n xs).2.length = (xs.flatMap Materialization.slots).length := by
  unfold materialize
  simp only
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [render,Materialization.slots,ih]

def packet (p : Packet r s) (offset : Nat) :
    Except String (List (Codec s) × List Instr) := do
  let (inputs,body) := materialize offset p.work
  unless body.all packetWord do throw "unsupported timed packet"
  return (inputs,body)

theorem packet_spec {p : Packet r s} {n cs ws} (ok : packet p n = .ok (cs,ws)) :
    materialize n p.work = (cs,ws) ∧ ws.length = p.prep+1 ∧ ws.all packetWord := by
  unfold packet at ok
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  refine ⟨rfl,?_,by assumption⟩
  rw [materialize_width,← p.bound_width s.lowerBinding,List.length_map]
  rfl

/-- Preloaded registers and Host patch fields realize the same charged
packet. The number of inputs need not equal the number of setup cycles. -/
theorem packet_charge {p : Packet r s} {n cs ws} (ok : packet p n = .ok (cs,ws))
    (b : Binding s) :
    cs.length = (Materialization.inputs p.work).length ∧
    cs.map (Codec.word b) = (Materialization.inputs p.work).map (·.2.eval b) ∧
    ws.length = (p.bind b).words.length ∧
    (p.start.eval b).cycles + ws.length = (p.issue.eval b).cycles + 1 ∧
    TimedOp.Budget.peripheral .commit (p.bind b) = p.budget := by
  obtain ⟨eq,width,_⟩ := packet_spec ok
  have codecs := congrArg Prod.fst eq
  simp only [materialize] at codecs
  subst cs
  refine ⟨List.length_map _,?_,?_,?_,p.charge b⟩
  · rw [List.map_map]; rfl
  · rw [width,p.bound_words,p.bound_width]
  · rw [width,p.start_cycle]; omega

def servicePad (ticks : Nat) := Gap.emit .interlock ticks

/-- Allocate a leaf from an explicit invocation. Preserve the caller
continuation and relocate each timer use against its own block base. -/
def linkPulse (plan : Plan s) (base : Nat) {c : Syscall.WidthCall r s}
    {high low : Packet r s} (_placed : PulsePlacement c high low) : Except String (Plan s) := do
  let _ ← c.linked
  let entry := base + plan.service.size
  let start : LinkBlock := ⟨high.plan.words,.fallthrough (entry+1)⟩
  let inside := callInterior high low
  let leaf ← gap {plan with blocks := #[start]} inside.arm inside.fetch entry
  let pad := servicePad c.padding
  let stop : LinkBlock := ⟨low.plan.words ++ pad,.retLnk⟩
  return {plan with
    blocks := plan.blocks.push ⟨[],.call entry (plan.blocks.size+1)⟩
    service := plan.service ++ leaf.blocks.push stop
    imports := plan.imports.push (c.profile.symbol,c.profile.contractId,entry)
    arms := leaf.arms}

abbrev Row (r : Rig) (s : Schema) := FetchGap s × Reservation r s × List Instr
abbrev Table (r : Rig) (s : Schema) := Array (Codec s) × Array (Row r s)

def collectRow (t : Table r s) (x : FetchGap s × Reservation r s) : Except String (Table r s) := do
  let (inputs,packets) := t
  match x.2 with
  | .ordinary pkt =>
    let (vs,words) ← packet pkt inputs.size
    return (inputs ++ vs.toArray,packets.push (x.1,x.2,words))
  | .invoke .. => return (inputs,packets.push (x.1,x.2,[]))

def placeRow (base : Nat) (p : Plan s) (x : Row r s) : Except String (Plan s) := do
  let plan ← gap p x.1.arm x.1.fetch
  match x.2.1 with
  | .ordinary _ =>
    return {plan with blocks := plan.blocks.push ⟨x.2.2,.fallthrough (plan.blocks.size+1)⟩}
  | .invoke _ _ _ placed => linkPulse plan base placed

def emptyPlan (inputs : Array (Codec s)) (timers : Array (Timer s)) : Plan s := {inputs,timers}

abbrev Stream (r : Rig) (s : Schema) := FetchStream s (Reservation r s)
abbrev Continuations (r : Rig) (s : Schema) := List (Array LinkBlock × Time s × Stream r s)

def placeStreams (base : Nat) (p : Plan s) (rows : Array (Row r s))
    (stream : Stream r s) : Continuations r s → Except String (Plan s)
  | [] => do
    let plan ← rows.foldlM (placeRow base) p
    gap plan stream.drain.arm stream.drain.fetch
  | (control,pad,next) :: tail => do
    let n := stream.steps.size
    let plan ← (rows.extract 0 n).foldlM (placeRow base) p
    let drained ← gap plan stream.drain.arm stream.drain.fetch
    let stop := drained.blocks.size
    let blocks := drained.blocks ++ control.map fun b => {b with term := b.term.relocate stop}
    let aligned ← gap {drained with blocks} (Time.fixed 0) pad
    let out := {aligned with cuts := drained.cuts.push (stop,aligned.blocks.size)}
    placeStreams base out (rows.extract n rows.size) next tail

/-- One allocation for the full shot. The service section follows the
last drain and epilogue, including when a CALL precedes the first cut. -/
def layoutStreams (stream : Stream r s) (rest : Continuations r s) : Except String (Plan s) := do
  let delays := rest.foldl (fun ds x => ds.push x.2.1 ++ x.2.2.delays) stream.delays
  let steps := rest.foldl (fun xs x => xs ++ x.2.2.steps) stream.steps
  let mut timers := #[]
  for d in delays do
    if d.lower != d.upper && !timers.any (fun (t : Timer s) => t.delay == d) then
      timers := timers.push (← timer d)
  let cols := (timers.toList.flatMap fun t => (terms t.delay).map Prod.fst).eraseDups
  for col in cols do
    let f := s.fields[col]
    unless f.lower.kind == .duration && 0 ≤ f.lower.scalar && f.upper.scalar < 2^32 do
      throw s!"unrepresentable duration input {f.name}"
  let (inputs,packets) ← steps.foldlM collectRow ((cols.map Codec.ticks).toArray,#[])
  checkWidth inputs.size timers.size
  let base := 2*steps.size + 2 + (rest.map fun x => x.1.size+2).sum
  placeStreams base (emptyPlan inputs timers) packets stream rest

def layout (a : Island r s) (i : BoardId r) := layoutStreams (a.stream i).1 []

private def suffix (fab : SyncFabric r) (i : BoardId r) :
    Epochs r (Island r s) → Except String (Continuations r s)
  | .last _ => pure []
  | .sync _ cut rest => do
    let (step,pad) ← cut.controlStep fab.leader (Barrier.domainClock fab) rest.nextOrigin
    let blocks ← RTProgramCompiler.domainFragment fab i step
    let next := match rest with
      | .last a | .sync a .. => a
    return (blocks,pad.getD (.fixed 0),(next.stream i).1) :: (← suffix fab i rest)

def layoutEpochs (fab : SyncFabric r) (es : Epochs r (Island r s)) (i : BoardId r) :
    Except String (Plan s) := do
  let first := match es with
    | .last a | .sync a .. => a
  layoutStreams (first.stream i).1 (← suffix fab i es)

variable {p q : Plan s} {g : FetchGap s}

inductive Delay (p : Plan s) (b : Binding s) (g : FetchGap s) (j : Nat) : LinkBlock → Prop
  | fixed (n : Nat) (ticks : (g.delay.eval b).cycles = n) (fit : n ≤ 2^32) :
      Delay p b g j ⟨Gap.emit .fixed n,.fallthrough (j+1)⟩
  | armed (a : Arm s) (k : Nat) (slot : a.slot = p.inputs.size+k)
      (timer : p.timers[k]? = some a.timer) (arm : a.arm = g.arm) (fetch : a.nextFetch = g.fetch) :
      Delay p b g j ⟨[],a.term (j+1)⟩

theorem allocated_gap_at {base} (ok : gap p g.arm g.fetch base = .ok q) (b : Binding s) :
    q.inputs = p.inputs ∧ q.timers = p.timers ∧
      ∃ z, q.blocks = p.blocks.push z ∧ Delay p b g (base+p.blocks.size) z := by
  unfold gap at ok
  dsimp only at ok
  split at ok
  · rename_i eq
    split at ok <;> try contradiction
    rename_i fit
    cases ok
    have same := congrArg Duration.cycles (eq_of_beq eq)
    have ⟨lo,hi⟩ := Scheduling.Bounds.fits_sound fit b
    have bounds : g.delay.lower.cycles ≤ (g.delay.eval b).cycles ∧ (g.delay.eval b).cycles ≤ g.delay.upper.cycles := g.delay.eval_bounds b
    change (0 : Int) ≤ (g.delay.eval b).cycles at lo
    change (g.delay.eval b).cycles ≤ 2^32 at hi
    change g.delay.lower.cycles = g.delay.upper.cycles at same
    exact ⟨rfl,rfl,_,rfl,.fixed _ (by change _ = (g.delay.lower.cycles.toNat : Int); omega)
      (by change g.delay.lower.cycles.toNat ≤ _;omega)⟩
  · split at ok <;> try contradiction
    rename_i j _
    cases ok
    exact ⟨rfl,rfl,_,rfl,.armed _ j.val rfl (by simp) rfl rfl⟩

theorem allocated_gap (ok : gap p g.arm g.fetch = .ok q) (b : Binding s) :
    q.inputs = p.inputs ∧ q.timers = p.timers ∧
      ∃ z, q.blocks = p.blocks.push z ∧ Delay p b g p.blocks.size z := by
  simpa only [Nat.zero_add] using allocated_gap_at (g := g) ok b

def Plan.argument (p : Plan s) (i : s.Index) : Except String Reg := do
  let some j := p.inputs.findIdx? (fun x => match x with
    | .ticks c => c == i
    | _ => false) | throw "missing duration input"
  return window j

def addition (cols : List s.Index) (t : Term s) : Except String (RTStmt k) :=
  let acc := RTMQ.IR.Value.localSlot 0
  let j := cols.idxOf t.1
  if h : j < 8 then
    .ok (.alu (op t.2) acc (.value acc) (.value (.arg ⟨j,h⟩)))
  else .error "invalid timer argument"

def timerLeaf (k : BoardKind) (arity : Fin 9) (bias : Word) (xs : List (RTStmt k)) : RTFunc k :=
  let acc := RTMQ.IR.Value.localSlot 0
  ⟨1,1,#[⟨arity,.constant acc bias :: xs,.ret [.value acc]⟩]⟩

/-- Use the existing typed RT function allocator, including the CALL
    argument bank and RAW scheduling. The live slot prefix is caller-owned. -/
def arithmetic (k : BoardKind) (p : Plan s) (t : Timer s) :
    Except String (RTFunc k × List Reg) := do
  let xs := terms t.delay
  let cols := (xs.map Prod.fst).eraseDups
  unless cols.length ≤ 8 do throw "timer exceeds CALL input bank"
  let args ← cols.mapM p.argument
  let body ← xs.mapM (addition cols)
  if h : args.length < 9 then
    return (timerLeaf k ⟨args.length,h⟩ (BitVec.ofInt 32 t.delay.ticks.bias) body,args)
  else throw "invalid CALL arity"

end Pipeline.RTMQ.Onboard
