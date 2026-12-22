import RTMQ.Analysis.CallSummary
import RTMQ.Linking.Linker

namespace RTMQ.Lowering
open RTMQ.Spec RTMQ.IR

def diamondBoundary (t f : BodySummary) : Option CallBoundary := do
  guard (t.finalPdm == f.finalPdm && t.servoWrites == f.servoWrites)
  return {servoWrites := t.servoWrites
          phaseArmed := t.phaseArmed ++ f.phaseArmed
          phaseCleared := t.phaseCleared.filter (· ∈ f.phaseCleared)
          strobe := Vector.ofFn fun p => Scheduling.ResourceWindow.join t.strobe[p] f.strobe[p]
          tone := Vector.ofFn fun p => Scheduling.ResourceWindow.join t.tone[p] f.tone[p]
          finalPdm := t.finalPdm
          preservesOpen := Vector.ofFn fun p => t.preservesOpen[p] && f.preservesOpen[p]}

theorem diamond_phase {t f : BodySummary} (ok : diamondBoundary t f = some c) (i : Fin 128) :
    i ∈ c.phaseArmed ↔ i ∈ t.phaseArmed ∨ i ∈ f.phaseArmed := by
  unfold diamondBoundary at ok
  simp [guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,rfl⟩ := ok
  simp

theorem diamond_clear {t f : BodySummary} (ok : diamondBoundary t f = some c) (i : Fin 128) :
    i ∈ c.phaseCleared ↔ i ∈ t.phaseCleared ∧ i ∈ f.phaseCleared := by
  unfold diamondBoundary at ok
  simp [guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,rfl⟩ := ok
  simp

theorem diamond_protected_sound {t f : BodySummary} (joinOK : diamondBoundary t f = some c)
    (p : Fin 4) (keep : c.preservesOpen[p]) :
    ∀ w ∈ t.pdmWrites ++ f.pdmWrites, w.value.extractLsb' (4*p.val) 3 = 0 := by
  unfold diamondBoundary at joinOK
  simp [guard,Option.bind_eq_some_iff] at joinOK
  obtain ⟨_,rfl⟩ := joinOK
  simp at keep
  intro w hw
  rcases List.mem_append.mp hw with ht | hf
  · exact t.protected_sound p keep.1 ht
  · exact f.protected_sound p keep.2 hf

theorem diamond_window_sound {t f : BodySummary} (h : diamondBoundary t f = some c) (p : Fin 4) :
    (Scheduling.ResourceWindow.Covers c.strobe[p.val] t.strobe[p.val] ∧ Scheduling.ResourceWindow.Covers c.strobe[p.val] f.strobe[p.val]) ∧
    (Scheduling.ResourceWindow.Covers c.tone[p.val] t.tone[p.val] ∧ Scheduling.ResourceWindow.Covers c.tone[p.val] f.tone[p.val]) := by
  unfold diamondBoundary at h
  simp [guard,Option.bind_eq_some_iff] at h
  obtain ⟨_,rfl⟩ := h
  simp only [Vector.getElem_ofFn]
  exact ⟨Scheduling.ResourceWindow.join_covers ..,Scheduling.ResourceWindow.join_covers ..⟩

structure DiamondArm (k : BoardKind) where
  fetches : Nat
  timingWords : List Instr
  summary : BodySummary
  audited : auditCallWords k false timingWords = some summary

def LinkBlock.elapsed (b : LinkBlock) (taken : Bool) :=
  codeCycles b.body + termCycles b.term taken

def DiamondArm.cycles (a : DiamondArm k) := ptrJumpCycles + codeCycles a.timingWords

private def armPath (k : BoardKind) (bs : Array LinkBlock) (taken : Bool) : Option (DiamondArm k) := do
  let mut timing := []
  let mut fetches := 1 -- caller CLO PTR
  for i in [0,1,if taken then 3 else 2,if taken then 4 else 5,6] do
    let b ← bs[i]?
    timing := timing ++ b.body ++ linearWait (termCycles b.term taken)
    fetches := fetches + b.body.length + termFetchCount b.term taken
  match h : auditCallWords k false timing with
  | some summary => return ⟨fetches,timing,summary,h⟩
  | none => none

private def diamondTerms (entry : Nat) : List RelocTerm :=
  [.fallthrough (entry+1),.branchRel 19 (entry+3) (entry+2),.jumpAbs (entry+5),
   .jumpAbs (entry+4),.jumpAbs (entry+6),.jumpAbs (entry+6),.retReg CallABI.savedReturn]

structure DiamondCode (k : BoardKind) where
  entry : BlockId
  blocks : Array LinkBlock
  shape : blocks.toList.map LinkBlock.term = diamondTerms entry
  (yes no : DiamondArm k)
  yesPath : armPath k blocks true = some yes
  noPath : armPath k blocks false = some no
  balanced : yes.cycles = no.cycles
  boundary : CallBoundary
  merged : diamondBoundary yes.summary no.summary = some boundary

def DiamondCode.headFetches (d : DiamondCode k) :=
  1 + ((d.blocks.toList.take 2).map LinkBlock.wordCount).sum

/-- Layout consists of window entry, predicate, two argument-transfer trampolines,
    the two arms and one return. Validate every relocated edge in the balanced code. -/
def balanceDiamond (k : BoardKind) (entry : Nat) (bs : Array LinkBlock) :
    Option (DiamondCode k) := do
  guard (bs.size == 7)
  let head ← bs[1]?
  let falseEdge ← bs[2]?
  let trueEdge ← bs[3]?
  let yes ← bs[4]?
  let no ← bs[5]?
  let armCost (jump : Bool) (edge arm : LinkBlock) := termCycles head.term jump +
    edge.elapsed true + arm.elapsed true
  let t := armCost true trueEdge yes
  let f := armCost false falseEdge no
  let pad (b : LinkBlock) (n : Nat) : Option LinkBlock := do
    let whole := n / 2^32
    guard (3*whole ≤ ichCapacity)
    let rest := n % 2^32
    let waits := (List.replicate whole (timWait (2^32))).flatten ++
      (Gap.emit (if rest ≤ 21 then .interlock else .fixed) rest)
    return {b with body := b.body ++ waits}
  let blocks := (bs.set! 4 (← pad yes (f-t))).set! 5 (← pad no (t-f))
  if shape : blocks.toList.map LinkBlock.term = diamondTerms entry then
    match ha : armPath k blocks true, hb : armPath k blocks false with
    | some a,some b =>
      if equal : a.cycles = b.cycles then
        match h : diamondBoundary a.summary b.summary with
        | none => none
        | some c => return ⟨entry,blocks,shape,a,b,ha,hb,equal,c,h⟩
      else none
    | _,_ => none
  else none

/-- Resolve the same relative block identifiers at the final physical entry PC,
    including when a library is relocated into a shot. -/
def DiamondCode.imageAt (d : DiamondCode k) (pc : Nat) : Option (List Instr × Nat × Nat) := do
  let (offsets,limit) := layout pc d.blocks.toList
  let sym := SymTab.mk (Array.replicate d.entry 0 ++ offsets.toArray) limit
  let mut words := []
  for (b,start) in d.blocks.toList.zip offsets do
    words := words ++ b.body ++ (← resolveTerm sym (start + b.body.length) b.term)
  return (words,← offsets[3]?,← offsets[2]?)

end RTMQ.Lowering
