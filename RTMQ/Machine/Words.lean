import RTMQ.Spec.ISA

/-! Machine constructors shared by scheduled and resident writes. -/
open RTMQ.Spec

namespace RTMQ.IR

def loadWord (r : Reg) (v : Word) : List Instr :=
  [.glo r (v.extractLsb' 0 20), .ghi r (v.extractLsb' 20 12)]

/-- RTLink transports both instructions, even for a sign-extendible value. -/
def loadPair (r : Reg) (v : Word) : Instr × Instr :=
  let ws := loadWord r v
  (ws[0]'(by simp [ws,loadWord]),ws[1]'(by simp [ws,loadWord]))

theorem loadPair_words (r : Reg) (v : Word) :
    [(loadPair r v).1,(loadPair r v).2] = loadWord r v := rfl

/- Machine ABI for a linked RTFunc. The window setup has three one-tick
issues. Return restores the link and stack before the final PTR transfer. -/
namespace CallABI
abbrev maskPairs : List Reg := [6,8,10,16]
abbrev temp : Reg := 18
abbrev flag : Reg := 19
abbrev leafBase : Nat := 20
abbrev leafSlots : Nat := 8
abbrev savedReturn : Reg := 5
abbrev maxWindowResults : Nat := 3

def entry (leaf : Bool) := ptrJumpCycles + if leaf then 0 else 3
def leave (leaf : Bool) := (if leaf then 0 else 2) + ptrJumpCycles
def overhead (leaf : Bool) := entry leaf + leave leaf

/-- Each relocatable literal occupies a complete register load. -/
def literalWidth := (loadWord 2 0).length
def literalCycles (arity : Nat) := literalWidth * arity

end CallABI

def shortImm (v : Word) := (v.extractLsb' 0 20).signExtend 32 == v

/-- For fixed, non-relocated inputs. ABI and patch slots use loadWord. -/
def loadImm (r : Reg) (v : Word) : List Instr :=
  if shortImm v then [.glo r (v.extractLsb' 0 20)] else loadWord r v

def immWidth (v : Word) := if shortImm v then 1 else 2

@[simp] theorem loadImm_length (r : Reg) (v : Word) :
    (loadImm r v).length = immWidth v := by unfold loadImm immWidth; split <;> rfl

theorem immWidth_pos (v : Word) : immWidth v ≠ 0 := by unfold immWidth; split <;> decide

theorem loadImm_inj {r j : Reg} {v w : Word} (eq : loadImm r v = loadImm j w) :
    r = j ∧ v = w := by
  have join (x : Word) : x.extractLsb' 20 12 ++ x.extractLsb' 0 20 = x :=
    BitVec.extractLsb'_append_extractLsb' (w := 12) (len := 20) (x := x)
  unfold loadImm at eq
  split at eq <;> split at eq <;> simp [loadWord] at eq
  · rename_i h g
    exact ⟨eq.1, (eq_of_beq h).symm.trans (by rw [eq.2]; exact eq_of_beq g)⟩
  · refine ⟨eq.1.1,?_⟩
    rw [← join v,← join w]; simp [eq]

def bitFields (pin : Nat) : BitVec 4 × BitVec 4 :=
  (if pin % 2 == 1 then 2 else 1, BitVec.ofNat 4 (pin / 2))

@[simp] def wordHigh (a : CsrAddr) (v : Word) := Instr.chi a (v.extractLsb' 20 12)
@[simp] def wordLow (a : CsrAddr) (v : Word) := Instr.clo a (v.extractLsb' 0 20) .next

def writeWord (a : CsrAddr) (v : Word) : List Instr :=
  [wordHigh a v, wordLow a v]

/-- Low-field transition only. Requires RSM[31:20] = 0 and no pending CHI
    for RSM. Does not establish clean entry or discharge a pending wake. -/
abbrev lowRsm (mask : BitVec 20) : Instr := .clo rsmAddr mask .next

/-- Ordinary execution owns just TIM (StdCohNode channel 2). ISA §RSM
requests a clear without guaranteeing that the next HOLD is safe.
Issue only at clean entry or after a successful wake,
never between arming a monitor and its HOLD. -/
def runningRsm : Instr := lowRsm 4

def tagMonitorWords (tag : BitVec 20) : List Instr :=
  [.sfs scpAddr (.direct 1),.chi scpAddr 0x800,.clo scpAddr tag .next]

def monitorWords (tag : BitVec 20) : List Instr :=
  tagMonitorWords tag ++ [lowRsm 2]

end RTMQ.IR

namespace RTMQ.Lowering

def amkWriteSubfile (a : CsrAddr) (src : RegOrImm8) (f : Flow := .next) : Instr :=
  .amk a (.reg 1) (match src with | .reg r => .reg r | .imm n => .imm n) f

end RTMQ.Lowering
