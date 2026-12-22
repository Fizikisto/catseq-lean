import CatSeq.Semantics.History
import Conversion.CatSeqToRTMQ.Observation.Master

namespace CatSeq.Observation
open RTMQ.IR RTMQ.Spec RTMQ.Lowering
variable {r : Rig}

/-- First fetch, or first available fetch after a cut. Resume includes
the externally specified release delay. No observed edge chooses the origin. -/
inductive Start where
  | shot (entry : Nat)
  | resume (arrival release : Nat)
  | inline (entry : Nat)

def Start.ready : Start → Nat
  | .shot entry => entry + 2 -- condition and running RSM
  | .resume arrival release => arrival + release
  | .inline entry => entry

/-- One constraint per physical issue group. Prefix work includes all
preparation up to this commit, in cycles from the first available fetch. -/
structure Demand where
  offset : Int
  prefixCycles : Nat
  targetEnd : Int

structure Clock where
  origin : Nat
  /-- First cycle after the last local TTL instruction. -/
  issueEnd : Nat
  /-- Reserved island end on the same fetch clock. The program drains
  through the desired output slot even when AMK issued earlier. -/
  finish : Nat
  deriving DecidableEq

def clock (start : Start) (cursor : Duration) (demands : List Demand) : Clock :=
  let shift := demands.foldl (fun n d => max n (d.prefixCycles - d.offset).toNat) 0
  let origin := start.ready + shift
  let cpu := demands.foldl (fun t d => max t ((origin : Int) + d.offset + 1).toNat) start.ready
  let stop := demands.foldl (fun t d => max t d.targetEnd) cursor.cycles
  ⟨origin,cpu,max cpu ((origin : Int) + stop).toNat⟩

theorem clock_finish_ge_ready (start : Start) (cursor : Duration) (ds : List Demand) :
    start.ready ≤ (clock start cursor ds).issueEnd ∧
    (clock start cursor ds).issueEnd ≤ (clock start cursor ds).finish := by
  refine ⟨?_,Nat.le_max_left _ _⟩
  let o := (clock start cursor ds).origin
  suffices ∀ (xs : List Demand) (n : Nat), n ≤ xs.foldl
      (fun t d => max t ((o : Int) + d.offset + 1).toNat) n from this ds start.ready
  intro xs
  induction xs with
  | nil => exact fun _ => Nat.le_refl _
  | cons d xs ih => exact fun _ => Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem covers (ds : List Demand) (n : Nat) :
    let shift := ds.foldl (fun k d => max k (d.prefixCycles - d.offset).toNat) n
    n ≤ shift ∧ ∀ d ∈ ds, (d.prefixCycles : Int) ≤ shift + d.offset := by
  induction ds generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.forall_mem_cons]
    have h := ih (max n (x.prefixCycles - x.offset).toNat)
    exact ⟨by omega,by omega,h.2⟩

theorem clock_ready (start : Start) (cursor : Duration) {ds : List Demand} {d : Demand}
    (mem : d ∈ ds) :
    (start.ready : Int) + d.prefixCycles ≤ (clock start cursor ds).origin + d.offset := by
  have h := (covers ds 0).2 d mem
  simp only [clock, Int.natCast_add]
  omega

/-- Signed offsets stay signed until the common shift has been computed.
Use the channel's one physical path, including sbgDelay for a tone. -/
def pinOffset (e : PinCommand r) :=
  let pin := e.channel.pin
  r.boards[pin.board].issueOffset e.time.cycles pin.index false e.channel.lead.cycles.toNat

theorem pin_calibrated (e : PinCommand r) (h : 0 ≤ e.channel.lead.cycles) :
    let i := e.channel.pin.board
    pinOffset e + e.channel.lead.cycles + r.boards[i].trigSkew +
      r.boards[i].outputDelay e.channel.pin.index = e.time.cycles := by
  have eq := r.boards[e.channel.pin.board].calibrated e.time.cycles e.channel.pin.index
    e.channel.lead.cycles.toNat false
  simp only [pinOffset,Int.toNat_of_nonneg h,Bool.false_eq_true,↓reduceIte] at *
  exact eq

def toneOffset (ch : RfChan r) (t : Duration) :=
  r.boards[ch.board].issueOffset t.cycles ch.port.val false ch.sbgDelay.cycles.toNat

theorem tone_calibrated (ch : RfChan r) (t : Duration) (h : 0 ≤ ch.sbgDelay.cycles) :
    toneOffset ch t + ch.sbgDelay.cycles + r.boards[ch.board].trigSkew +
      r.boards[ch.board].outputDelay ch.port.val = t.cycles := by
  have eq := r.boards[ch.board].calibrated t.cycles ch.port.val ch.sbgDelay.cycles.toNat false
  simp only [toneOffset,Int.toNat_of_nonneg h,Bool.false_eq_true,↓reduceIte] at *
  exact eq

structure Exposure where
  timing : Clock
  events : List ImageReplay.Event
  deriving DecidableEq

structure MasterScan where
  demands : List Demand := []
  last : Option (Int × Nat) := none
  pending : List (Int × Fin 32 × Bool) := []

/-- Fold one source command into the open group. The logical occurrence
is retained separately from its one-per-tick timing demand. -/
def MasterScan.add (i : BoardId r) (scan : MasterScan) (e : PinCommand r) :
    Option MasterScan := do
  let .master board _ pin := e.channel.pin | none
  guard (board == i && e.channel.lead.cycles ≥ 0)
  let t := pinOffset e
  let group := pin.val / 4
  let targetEnd := e.time.cycles - e.channel.lead.cycles + 1
  let demands ← match scan.last with
    | some (prev,g) =>
      if t == prev then do
        guard (group == g)
        let d :: ds := scan.demands | none
        pure ({d with targetEnd := max targetEnd d.targetEnd} :: ds)
      else pure (⟨t,scan.demands.length,targetEnd⟩ :: scan.demands)
    | none => pure [⟨t,0,targetEnd⟩]
  return ⟨demands,some (t,group),(t,pin,e.high) :: scan.pending⟩

/-- One Master, simultaneous edits within an aligned four-pin group. This
slice requires no mask setup. Other groups need a separate preparation
contract. Coincident edits share one slot regardless of lexical order. -/
def projectMaster (i : BoardId r) (start : Start) (initial : Word) (x : Region r) :
    Option Exposure := do
  guard (r.boards[i].kind matches .master)
  let scan ← (x.ordered pinOffset).foldlM (MasterScan.add i) {}
  let timing := clock start x.cursor scan.demands
  let writes := scan.pending.reverse.map fun (t,p,v) => (⟨(timing.origin + t).toNat,p,v⟩ : PinWrite)
  return ⟨timing,← latchTrace initial writes⟩

def masterLevels (i : BoardId r) (initial : Word) : Levels r :=
  fun p => p.board == i && initial.getLsbD p.index

/-- Single epoch, with an independently provided initial state. -/
def masterExposure [Source.Vocabulary r Γ E] (p : Source.Build r Γ E α) (b : Template.Binding Γ.schema)
    (input : Inputs r E) (i : BoardId r) (start : Start) (initial : Word) :
    Option Exposure := do
  let (_, .last x) ← observe p b input (masterLevels i initial) | none
  projectMaster i start initial x.region

/-- A legal wait continuation names the actual input, its arrival, and
the release allowance specified by the route. P6 must prove wake alignment
and availability from the selected control implementation. -/
structure Wake (r : Rig) where
  source : Source.EventSource r
  arrival : Nat
  release : Nat

/-- Project the same logical regions across cuts. A late event in one
region cannot be lost just because its logical cursor returned earlier. -/
def timeline (i : BoardId r) (start : Start) (initial : Word) (wakes : List (Wake r)) :
    Source.Epochs r (Epoch r) → Option (List (Nat × Exposure))
  | .last x => do
    guard wakes.isEmpty
    return [(x.number,← projectMaster i start initial x.region)]
  | .sync x source rest => do
    let wake :: tail := wakes | none
    let here ← projectMaster i start initial x.region
    guard (wake.source == source && here.timing.finish ≤ wake.arrival)
    let next ← match here.events.getLast? with
      | none => some initial
      | some ⟨_,.ttl w⟩ => some w
      | _ => none
    let later ← timeline i (.resume wake.arrival wake.release) next tail rest
    return (x.number,here) :: later

/-- Equality of complete lists preserves multiplicity, local order and
absence of extra effects. Different boards have no joint list order. -/
def Exact (active : BoardId r → Prop) (expected actual : BoardId r → List ImageReplay.Event) :=
  ∀ i, active i → actual i = expected i

end CatSeq.Observation
