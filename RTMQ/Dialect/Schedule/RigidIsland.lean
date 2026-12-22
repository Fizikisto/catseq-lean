import RTMQ.Machine.Board
import Scheduling.Dialect.Time
import RTMQ.Dialect.Func.RTFunc

namespace RTMQ.Lowering
open RTMQ.Spec

/-- Absolute issue cycle in an island, relative offset in a call summary.
    The value is the complete PDM after the enabled write (RWG CSR `&22:PDM`). -/
structure PdmWrite where
  cycle : Nat
  value : Word
  deriving DecidableEq, Repr

def PdmWrite.source (w : PdmWrite) (port : Fin 4) : BitVec 3 :=
  w.value.extractLsb' (4 * port.val) 3

/-- Chronological source changes on one port. Repeated writes remain in
    the input trace even when all four selectors are unchanged. -/
def PdmWrite.transitions (port : Fin 4) (initial : Word) :
    List PdmWrite → List (Nat × BitVec 3)
  | [] => []
  | w :: ws =>
    let rest := transitions port w.value ws
    if w.source port = initial.extractLsb' (4 * port.val) 3 then rest
    else (w.cycle, w.source port) :: rest

theorem PdmWrite.repeat (port : Fin 4) (t : Nat) (v : Word) (ws : List PdmWrite) :
    transitions port v (⟨t,v⟩ :: ws) = transitions port v ws := by
  simp [transitions, source]

end RTMQ.Lowering

namespace RTMQ.IR
open RTMQ.Spec

export Scheduling (CycleExpr)

/-- Closed interval [first, first + span], including singleton static scans. -/
structure ParamDomain where
  first : Nat
  span : Nat

abbrev ParamDomain.Index (d : ParamDomain) := Fin (d.span+1)
def ParamDomain.param (d : ParamDomain) (i : d.Index) := d.first+i.val

/-- Board-visible state used by source trace projection. Tone rows follow
    the hardware register order POF, FTE, FT0..3, APE, AP0..3. -/
structure ToneObservation where
  pdm : Word
  tones : ToneTable
  captured : Vector (Option (Vector Word 11)) 128
  pdmRev : List Lowering.PdmWrite := []
  deriving DecidableEq

structure IslandObservation where
  trace : List ObsEvent
  latch : Word
  marks : Word
  dac : Vector Word 2
  rf : Option ToneObservation
  deriving DecidableEq

def observeIsland : (k : BoardKind) → k.State → IslandObservation
  | .master, b => ⟨b.trace,b.ttl,0,.replicate 2 0,none⟩
  | .rwg _, b => ⟨b.trace,b.ttl,b.marks,.replicate 2 0,some ⟨b.pdm,b.tones,b.captured,[]⟩⟩
  | .rsp, b => ⟨b.trace,b.extDio,0,b.dac,none⟩
  | .flex _, b => ⟨b.gpio.trace,b.gpio.ttl,0,.replicate 2 0,none⟩

def IslandObservation.pdmWrites (s : IslandObservation) : List Lowering.PdmWrite :=
  (s.rf.map (·.pdmRev)).getD [] |>.reverse

/-- The frozen board state has no log for this flag CSR. -/
def IslandObservation.snapshot (s : IslandObservation) : IslandObservation :=
  {s with rf := s.rf.map fun r => {r with pdmRev := []}}

private def ttlEvent (s : IslandObservation) (cycle : Nat) (addr : CsrAddr) (mask value : Word) :=
  if mask == 0 then s else
    let v := masked s.latch mask value
    {s with latch := v, trace := ⟨cycle,addr,mask,v,none⟩ :: s.trace}

private def projectRwg (caps : RwgCaps) (cycle : Nat) (s : IslandObservation) :
    RwgOp → IslandObservation
  | .ttlWrite m v => ttlEvent s cycle ttlAddr (m.zeroExtend 32) (v.zeroExtend 32)
  | .pdmWrite v =>
    let value := v &&& 0x7777
    {s with rf := s.rf.map fun r => {r with pdm := value, pdmRev := ⟨cycle,value⟩ :: r.pdmRev}}
  | .rwgStage i tone =>
    let stage (r : ToneObservation) (row : Fin 11) : Vector Word 128 :=
      let n := row.val
      if n ≤ 1 || n == 6 || (2 ≤ n && n ≤ 2+caps.maxRampOrder.val) ||
          (7 ≤ n && n ≤ 7+caps.maxRampOrder.val) then
            Vector.set (r.tones[row]) i (tone.rows[row]) else r.tones[row]
    {s with rf := s.rf.map fun r => {r with tones := Vector.ofFn (stage r)}}
  | .rwgCommit ports rst m v =>
    let bits := (List.range 4).foldl (fun (w : Word) i =>
      w ||| (if ports.getLsbD i then 1 <<< (4*i) else 0) |||
            (if rst.getLsbD i then 2 <<< (4*i) else 0)) 0
    let mask := bits ||| (m.zeroExtend 32 <<< 16)
    if mask == 0 then s else
      let marks := masked s.marks (m.zeroExtend 32) (v.zeroExtend 32)
      let capture (r : ToneObservation) (i : Fin 128) :=
        if i.val % 32 < caps.tonesPerPort && ports.getLsbD (i.val/32) then
          some (Vector.ofFn fun row => r.tones[row][i]) else r.captured[i]
      {s with marks, trace := ⟨cycle,sbgAddr,mask,bits ||| (marks <<< 16),none⟩ :: s.trace
              rf := s.rf.map fun r => {r with captured := Vector.ofFn (capture r)}}
  | _ => s

/-- Source observations are computed from operation payloads and requested
    times, independently of instruction encoding and operand placement. -/
def projectOp (k : BoardKind) (cycle : Nat) (s : IslandObservation) : BoardOp k → IslandObservation :=
  match k with
  | .master => fun | .ttlWrite m v => ttlEvent s cycle ttlAddr m v | _ => s
  | .rwg caps => projectRwg caps cycle s
  | .rsp => fun
    | .servo ch anchor _ => {s with trace := ⟨cycle,anchor.addr,-1,anchor.value,some ch.val⟩ :: s.trace}
    | .extDds v => {s with trace := ⟨cycle,extDdsAddr,-1,v &&& 0x3fffffff,none⟩ :: s.trace}
    | .extAdc v => {s with trace := ⟨cycle,extAdcAddr,-1,v &&& 0xfff00003,none⟩ :: s.trace}
    | .extDio m v => ttlEvent s cycle extDioAddr m v
    | .dacInp i v =>
      {s with dac := (if h : i.val < 2 then s.dac.set i.val (v.zeroExtend 32) h else s.dac)
              trace := ⟨cycle,dacInpAddr,-1,v.zeroExtend 32,some i.val⟩ :: s.trace}
    | _ => s
  | .flex _ => fun _ => s

/-- The source PDM projection agrees with the frozen CSR write for every
    input, including mux modes that select a data-cache stream. -/
theorem projectPdm_write (core : CoreState) (b : RwgState caps) (mask v : Word) :
    (BoardIO.put core b pdmAddr mask v).map (observeIsland (.rwg caps)) =
      some (projectOp (.rwg caps) core.wallClock (observeIsland (.rwg caps) b) (.pdmWrite v)).snapshot := by
  rfl

theorem projectPdm_issue (caps : RwgCaps) (s : IslandObservation) (r : ToneObservation)
    (h : s.rf = some r) (t : Nat) (v : Word) :
    (projectOp (.rwg caps) t s (.pdmWrite v)).pdmWrites =
      s.pdmWrites ++ [⟨t,v &&& 0x7777⟩] := by
  simp [IslandObservation.pdmWrites, projectOp, projectRwg, h]

inductive IslandOp (k : BoardKind)
  | peripheral (op : BoardOp k)
  /-- The effect contract sees the absolute call cycle and the pre-call
      observation. Argument literals are loaded in the Stage 2a ABI bank. -/
  | callIso (fn : Nat) (args : List Word := [])
      (effect : Nat → IslandObservation → IslandObservation := fun _ s => s)

/-- A call supplies its own local trace. Its contract cannot discard
    earlier writes, even if it replaces the entire RF snapshot. -/
def IslandOp.project (cycle : Nat) (obs : IslandObservation) : IslandOp k → IslandObservation
  | .peripheral op => projectOp k cycle obs op
  | .callIso _ _ effect =>
    let out := effect cycle obs.snapshot
    {out with rf := out.rf.map fun r =>
      {r with pdmRev := r.pdmRev ++ (obs.rf.map (·.pdmRev)).getD []}}

structure Site (k : BoardKind) where
  desired : CycleExpr
  channel : Nat
  op : IslandOp k

/-- An edge on the common physical time grid, with its board's output delay. -/
structure GridEdge (r : Rig) where
  board : BoardId r
  cycle : Nat
  delay : Nat

structure CallGrid (r : Rig) where
  issue : CycleExpr
  duration : Nat
  members : List (BoardId r × Nat)
  events : List (GridEdge r)
  pdmInput : BoardId r → Word × Word := fun _ => (0,0)
  extraPeriods : Nat := 0
  period : Nat := 0

def CallGrid.expandedEvents (g : CallGrid r) :=
  g.events ++ (List.range g.extraPeriods).flatMap fun j =>
    g.events.map fun e => {e with cycle := e.cycle+(j+1)*g.period}

/-- A stage site's desired cycle is its completion deadline. All other
    sites name the exact issue cycle. The list orders causally dependent
    sites at equal deadlines. -/
structure RigidIsland (rig : Rig) (dom : ParamDomain) where
  lead : Nat := 0
  logicalDuration : CycleExpr
  tail : Nat := 0
  sites : (i : BoardId rig) → List (Site rig.boards[i].kind)
  grids : List (CallGrid rig) := []
  /-- Deferred diagnostic lookup. Never consulted when placing a valid island. -/
  origin : BoardId rig → CycleExpr → Option String := fun _ _ => none

def RigidIsland.duration (m : RigidIsland r d) :=
  m.logicalDuration.plus (.fixed (m.lead+m.tail))

def RigidIsland.seq (m n : RigidIsland r d) : RigidIsland r d :=
  let shift := m.logicalDuration.plus (.fixed (m.tail+n.lead))
  { lead := m.lead, logicalDuration := shift.plus n.logicalDuration, tail := n.tail
    grids := m.grids ++ n.grids.map (fun g => {g with issue := shift.plus g.issue})
    sites := fun i => m.sites i ++ (n.sites i).map fun s => {s with desired := shift.plus s.desired} }

def RigidIsland.par (m n : RigidIsland r d) : Option (RigidIsland r d) := do
  let fits (x y : CycleExpr) := x.eval d.first ≤ y.eval d.first &&
    x.eval (d.first+d.span) ≤ y.eval (d.first+d.span)
  let duration ← if fits m.logicalDuration n.logicalDuration then some n.logicalDuration
    else if fits n.logicalDuration m.logicalDuration then some m.logicalDuration else none
  return {lead := max m.lead n.lead, logicalDuration := duration, tail := max m.tail n.tail
          grids := m.grids ++ n.grids
          sites := fun i => m.sites i ++ n.sites i}

end RTMQ.IR
