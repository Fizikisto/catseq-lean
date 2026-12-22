import RTMQ.Analysis.Fragment.State
import RTMQ.Analysis.Fragment.Timing
import RTMQ.Checker.IslandChecker

namespace RTMQ.Fragment
open RTMQ.Spec RTMQ.IR RTMQ.Lowering IslandScheduler

/-- Closed fallthrough fragments may use local scratch, never a register
    value inherited from another fragment (except the constant pair). -/
structure Registers where
  reads : List Reg := []
  clobbers : List Reg := []

def registers (body : List Instr) : Except String Registers := do
  let mut regs : Registers := {}
  for ins in body do
    let mut uses := []
    match ins with
    | .glo r _ =>
      unless abiDest ins && r.toNat < fixedGprLimit do throw "fragment scratch outside ABI"
      regs := {regs with clobbers := r :: regs.clobbers}
    | .ghi r _ =>
      unless regs.clobbers.contains r do throw "orphan high register write"
      uses := [r]
    | .amk _ m v _ =>
      if let .reg r := m then uses := r :: uses
      if let .reg r := v then uses := r :: uses
      if let .csr _ := v then throw "fragment reads an external CSR"
    | .chi .. | .clo .. | .sfs _ (.direct _) => pure ()
    | _ => throw "unsupported register dependency in fragment"
    for r in uses do
      unless r.toNat < 2 || regs.clobbers.contains r do throw "unbound fragment register"
    regs := {regs with reads := uses ++ regs.reads}
  return ⟨regs.reads.eraseDups, regs.clobbers.eraseDups⟩

/-- Unlike an idle contract, a serial cut may retain static nonzero outputs.
    Staged rows must already be captured and no derivative may be evolving. -/
def settled : (k : BoardKind) → IslandChecker.State k → Bool
  | .master, _ => true
  | .rwg caps, s =>
    let b := s.ext.board
    (List.finRange 4).all (fun p => max b.strobeReady[p] b.portReady[p] ≤ s.wallClock) &&
    (List.finRange 128).all fun i =>
      if i.val % 32 ≥ caps.tonesPerPort then true else
      let active := b.captured[i].getD (.replicate 11 0)
      active == Vector.ofFn (fun j => b.tones[j][i]) &&
        ((active[1] ||| active[6]) &&& 0x0e000000) == 0
  | _, _ => false

private def supported : (k : BoardKind) → IslandOp k → Bool
  | .master, .peripheral (.ttlWrite ..) => true
  | .rwg _, .peripheral (.rwgStage ..) | .rwg _, .peripheral (.rwgCommit ..)
  | .rwg _, .peripheral (.ttlWrite ..) | .rwg _, .peripheral (.pdmWrite ..) => true
  | _, _ => false

structure Resources where
  stk : Word
  rsm : Word
  registers : Registers
  ports : IslandBoundary
  touchesOutputs : Bool

/-- Read and write the whole output snapshot conservatively on touched
    boards. Idle participants retain all incoming output facts. -/
def Resources.compatible (prev next : Resources) (duration : Nat) : Bool :=
  prev.stk == next.stk && prev.rsm == next.rsm &&
    next.ports.fitsAfter prev.ports 0 (.fixed duration)

def Resources.summarize {k : BoardKind} (sites : List (Site k))
    (entry exit : IslandChecker.State k) (ports : IslandBoundary) (body : List Instr) :
    Except String Resources := do
  unless sites.all (fun s => supported k s.op) do throw "unsupported fragment device or CALL"
  for s in [entry,exit] do
    unless settled k s && s.ext.deadline.isNone && s.holdAt.isNone && !s.pendingResume &&
        !s.resumeMisaligned && s.chiStaged.isNone && s.gloStaged.isNone && s.fetchAt == s.wallClock do
      throw "unsettled fragment boundary"
  unless entry.stk == exit.stk && entry.rsm == exit.rsm && entry.rsm == 4 do
    throw "fragment changed stack or timer ABI"
  if sites.isEmpty && outputs k entry.ext.board != outputs k exit.ext.board then
    throw "idle participant changed outputs"
  return ⟨entry.stk,entry.rsm,← RTMQ.Fragment.registers body,ports,!sites.isEmpty⟩

/-- One checked board per physical participant. Only the total indexed
    representation crosses into the linker. -/
def participants (r : Rig) (rows : Array α) : Except String (BoardId r → α) := do
  if h : rows.size = r.boards.size then return fun i => rows[i.val]'(h.symm ▸ i.isLt)
  throw "missing or extra fragment participant"

end RTMQ.Fragment
