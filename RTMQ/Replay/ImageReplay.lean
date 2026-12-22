import RTMQ.Dialect.Schedule.RigidIsland

namespace RTMQ.Lowering.ImageReplay
open RTMQ.Spec RTMQ.IR

inductive Output where
  | ttl (value : Word)
  | pdm (value : Word)
  | dac (channel : Nat) (value : Word)
  | extDds (control : Word)
  | extAdc (control : Word)
  | route (bank : Nat) (word : Word) (lanes : Vector RspLane 2)
  | gate (bank : Nat) (word : Word) (lanes : Vector RspLane 2)
  | strobe (control : Word)
  | capture (port : Fin 4) (lanes : Array (Vector Word 11))
  deriving BEq, DecidableEq, Repr

structure Event where
  cycle : Nat
  output : Output
  deriving BEq, DecidableEq, Repr

abbrev Machine (k : BoardKind) := NodeState (CohExt k.State)

/-- L0 records TTL, SBG and DAC in its commit log. PDM is a flag CSR
    without a log, so observe enabled writes at fetch, including same-value writes. -/
def writesPdm (s : CoreState) : Instr → Bool
  | .clo addr _ _ => addr == pdmAddr
  | .amk addr mask _ _ => addr == pdmAddr && (match mask with
    | .xp x p => (x.zeroExtend 32 <<< (2*p.toNat)) != 0
    | .reg r => (readTcs s r).any (· != 0))
  | _ => false

/-- Observe exactly the certified fetch prefix, following the actual PC
    through CALLs and returns. No expected sites or summary words are used. -/
def fetchedPdm (im : Array Word) (count : Nat) : (k : BoardKind) →
    Machine k → Option (List PdmWrite)
  | .rwg caps, entry => do
    let (_,rev) ← count.foldM (init := ((entry, []) : Machine (.rwg caps) × List PdmWrite))
      fun _ _ (s,rev) => do
        let op ← decode (← im[s.pc]?)
        let next ← fetchStep im s
        let rev := if writesPdm s.toCoreState op then
          ⟨s.wallClock,next.ext.board.pdm⟩ :: rev else rev
        return (next,rev)
    return rev.reverse
  | _, _ => some []

def outputs (tick : Nat) (pre : CoreState) (op : Instr) :
    (k : BoardKind) → k.State → Except String (Array Event)
  | .master, b => return match b.trace with
    | e :: _ => if e.cycle == tick then #[⟨tick,.ttl e.value⟩] else #[]
    | [] => #[]
  | .rsp, b => do
    let e :: _ := b.trace | return #[]
    if e.cycle != tick then return #[]
    if e.addr == extDioAddr then return #[⟨tick,.ttl e.value⟩]
    if e.addr == extDdsAddr then return #[⟨tick,.extDds e.value⟩]
    if e.addr == extAdcAddr then return #[⟨tick,.extAdc e.value⟩]
    let some ch := e.bank | throw "missing RSP event bank"
    if e.addr == dacInpAddr then return #[⟨tick,.dac ch e.value⟩]
    if e.addr == rfgInpAddr then return #[⟨tick,.route ch e.value b.lanes⟩]
    if e.addr == dgtCfgAddr then return #[⟨tick,.gate ch e.value b.lanes⟩]
    throw s!"unexpected RSP event CSR {e.addr.toNat}"
  | .rwg caps, b => do
    if writesPdm pre op then return #[⟨tick,.pdm b.pdm⟩]
    let e :: _ := b.trace | return #[]
    if e.cycle != tick then return #[]
    if e.addr == ttlAddr then return #[⟨tick,.ttl e.value⟩]
    let mut out := #[⟨tick,.strobe e.value⟩]
    for p in List.finRange 4 do
      if e.value.getLsbD (4*p.val) then
        let mut lanes := #[]
        for n in [:min caps.tonesPerPort 32] do
          let some (some words) := b.captured[32*p.val+n]? | throw "missing captured bank"
          lanes := lanes.push words
        out := out.push ⟨tick,.capture p lanes⟩
    return out
  | .flex _, _ => throw "use Flex.fetch for resident observations"

structure RspSnapshot where
  lanes : Vector RspLane 2
  adc : Word
  dds : Word
  dac : Vector Word 2
  bias : Vector Word 4
  deriving BEq, Repr

private def snapshot : (k : BoardKind) → k.State → Option RspSnapshot
  | .rsp, b => some ⟨b.lanes,b.extAdc,b.extDds,b.dac,b.dacBias⟩
  | _, _ => none

structure Trace where
  events : Array Event
  parkedAt : Nat
  digital : Option RspSnapshot
  deriving BEq, Repr

/-- Consume timer holds in L0. External holds can be supplied with the same
    input driver on both executions (e.g. an epoch-indexed trigger tape).
    Fuel exhaustion and malformed images never produce a successful trace. -/
def replay (k : BoardKind) (image : Array Word) (initial : Machine k) (fuel : Nat)
    (resume : Nat → Machine k → Except String (Option (Machine k)) := fun _ _ => pure none) :
    Except String Trace := do
  if let .flex _ := k then throw "use Flex.fetch for resident observations"
  let mut s := initial
  let mut out := #[]
  let mut index := 0
  for step in [:fuel+1] do
    if let some tick := s.holdAt then
      match ← resume index s with
      | none => return ⟨out,tick,snapshot k s.ext.board⟩
      | some next => s := next; index := index+1
    if step == fuel then break
    let some op := image[s.pc]?.bind decode | throw s!"invalid fetch at pc {s.pc}"
    let some next := stepInstr s op | throw s!"L0 rejected pc {s.pc} at cycle {s.wallClock}"
    out := out ++ (← outputs s.wallClock s.toCoreState op k next.ext.board)
    s := next
  throw s!"replay fuel exhausted at pc {s.pc}"

/-- Compare in issue order, retaining multiplicity at every physical port.
    Both runs use the same entry clock, wiring and external input. -/
def compare (k : BoardKind) (old new : Array Word) (initial : Machine k) (fuel : Nat)
    (resume : Nat → Machine k → Except String (Option (Machine k)) := fun _ _ => pure none) :
    Except String Unit := do
  let a ← replay k old initial fuel resume
  let b ← replay k new initial fuel resume
  for i in [:max a.events.size b.events.size] do
    if a.events[i]? != b.events[i]? then
      throw s!"event {i}: {repr a.events[i]?} != {repr b.events[i]?}"
  unless a.digital == b.digital do throw "terminal RSP digital state mismatch"
  if a.parkedAt != b.parkedAt then throw s!"parked at {a.parkedAt} != {b.parkedAt}"

def compareRig (rig : Rig) (old new : BoardId rig → Array Word)
    (entry : (i : BoardId rig) → Machine rig.boards[i].kind) (fuel : Nat)
    (resume : (i : BoardId rig) → Nat → Machine rig.boards[i].kind →
      Except String (Option (Machine rig.boards[i].kind)) := fun _ _ _ => pure none) :
    Except String Unit := do
  for i in List.finRange rig.boards.size do
    (compare rig.boards[i].kind (old i) (new i) (entry i) fuel (resume i)).mapError
      (fun msg => s!"board {i.val}: {msg}")

end RTMQ.Lowering.ImageReplay
