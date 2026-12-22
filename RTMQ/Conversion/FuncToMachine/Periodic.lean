import RTMQ.Analysis.CallSummary
import RTMQ.Linking.Linker

namespace RTMQ.Lowering
open RTMQ.Spec RTMQ.IR

/-- Distance is measured from the branch instruction itself, after the
    decrement, comparison and their two interlocks. -/
inductive LoopFooter where
  | direct
  | viaJump
  deriving DecidableEq

namespace LoopFooter

def fits (bodyWords : Nat) : Bool := bodyWords + 4 ≤ 128

def cycles : LoopFooter → Nat
  | .direct => 14
  | .viaJump => 21

def update (form : LoopFooter) (count flag : Reg) : List Instr :=
  [.alu .sub count (.reg count) (.imm 1),.nop .next,
   .alu (if form == .direct then .neq else .equ) flag (.reg count) (.imm 0),.nop .next]

def test (form : LoopFooter) (flag : Reg) (head site : Nat) : RelocTerm :=
  match form with
  | .direct => .constBranch flag head (site+1)
  | .viaJump => .branchRel flag (site+2) (site+1)

def back (form : LoopFooter) (head site : Nat) : RelocTerm :=
  match form with
  | .direct => .fallthrough (site+2)
  | .viaJump => .jumpAbs head

def exitPad : LoopFooter → List Instr
  | .direct => []
  | .viaJump => linearWait 7

def cost (form : LoopFooter) (again : Bool) (count flag : Reg) (head site : Nat) :=
  codeCycles (form.update count flag) +
    termCycles (form.test flag head site) (if form == .direct then again else !again) +
    (if again then termCycles (form.back head site) true else codeCycles form.exitPad)

theorem counted_control_time (form : LoopFooter) (again : Bool) (count flag : Reg) (head site : Nat) :
    form.cost again count flag head site = form.cycles := by
  cases form <;> cases again <;> rfl

end LoopFooter

/-- Only the footer and prologue may access the loop counter, branch scratch
    and saved return PC. The period consists of scheduled static output words. -/
def periodicOutputWord : Instr → Bool
  | .glo r _ | .ghi r _ => CallABI.maskPairs.any fun a => r == a || r == a + 1
  | .sfs _ (.direct _) | .chi .. | .clo .. => true
  | .amk _ mask src _ =>
    (match mask with | .reg r => r < CallABI.temp | _ => true) &&
    (match src with | .reg r => r < CallABI.temp | _ => true)
  | _ => false

structure PeriodicCode (k : BoardKind) where
  entry : Nat
  count : Nat
  period : Nat
  entryWords : List Instr
  steady : List Instr
  exitWords : List Instr
  positive : 0 < count ∧ count < 2^32
  form : LoopFooter
  reachable : form = .direct → LoopFooter.fits steady.length
  periodCost : codeCycles steady + form.cycles = period
  auditTwo : (auditCallWords k false (entryWords ++ steady ++ linearWait form.cycles ++
    steady ++ linearWait form.cycles ++ exitWords)).isSome

namespace PeriodicCode

def setupWords (count : Nat) : List Instr :=
  .csr 20 lnkAddr :: loadWord CallABI.temp (BitVec.ofNat 32 count)

def setup (c : PeriodicCode k) := setupWords c.count

def firstIssue := ptrJumpCycles + codeCycles (setupWords 0)

theorem firstIssue_eq (n : Nat) :
    firstIssue = ptrJumpCycles + codeCycles (setupWords n) := rfl

def blocks (c : PeriodicCode k) : Array LinkBlock :=
  #[⟨c.setup ++ c.entryWords,.fallthrough (c.entry+1)⟩,
    ⟨c.steady ++ c.form.update CallABI.temp CallABI.flag,c.form.test CallABI.flag (c.entry+1) (c.entry+1)⟩,
    ⟨[],c.form.back (c.entry+1) (c.entry+1)⟩,
    ⟨c.form.exitPad ++ c.exitWords,.retReg 20⟩]

def fetches (c : PeriodicCode k) :=
  1 + c.setup.length + c.entryWords.length + c.count*(c.steady.length+5) +
    (match c.form with
    | .direct => 3 -- the last untaken branch executes its three padding words
    | .viaJump => c.count-1 + c.form.exitPad.length) + c.exitWords.length + 1

def bodyCycles (c : PeriodicCode k) :=
  codeCycles c.setup + codeCycles c.entryWords + c.count*c.period + codeCycles c.exitWords

theorem iteration_epoch (c : PeriodicCode k) (origin j t : Nat) :
    origin + j*c.period + (codeCycles c.steady + c.form.cycles) + t =
      origin + (j+1)*c.period + t := by rw [c.periodCost,Nat.add_mul,Nat.one_mul]; omega

def imageAt (c : PeriodicCode k) (pc : Nat) : Option (List Instr) := do
  let (offsets,limit) := layout pc c.blocks.toList
  let sym := SymTab.mk (Array.replicate c.entry 0 ++ offsets.toArray) limit
  let mut words := #[]
  for (b,start) in c.blocks.toList.zip offsets do
    words := words ++ b.body.toArray ++ (← resolveTerm sym (start+b.body.length) b.term).toArray
  return words.toList

/-- Expand only for an individual fetched-path certificate. Linking and port
    reservation need just the first two traversals, independent of the count. -/
def summary (c : PeriodicCode k) (n : Nat) :=
  auditCallWords k false (c.setup ++ c.entryWords ++
    (List.replicate n (c.steady ++ linearWait c.form.cycles)).flatten ++ c.exitWords)

def boundary (c : PeriodicCode k) : Option CallBoundary := do
  let one ← c.summary 1
  if c.count == 1 then return one.toCallBoundary
  let two ← c.summary 2
  let project (a b : Scheduling.ResourceWindow) : Option Scheduling.ResourceWindow := do
    guard (a.firstNeed == b.firstNeed)
    if a.lastRelease == b.lastRelease then return a
    let x ← a.lastRelease
    let y ← b.lastRelease
    guard (y == x+c.period)
    return {a with lastRelease := some (x+(c.count-1)*c.period)}
  let strobe ← (Vector.ofFn fun i : Fin 4 => i).mapM fun p => project one.strobe[p] two.strobe[p]
  let tone ← (Vector.ofFn fun i : Fin 4 => i).mapM fun p => project one.tone[p] two.tone[p]
  guard (one.finalPdm == two.finalPdm && one.preservesOpen == two.preservesOpen)
  guard (one.phaseArmed == two.phaseArmed && one.phaseCleared == two.phaseCleared)
  let servoWrites ← if two.servoWrites.isEmpty || c.count == 2 then pure two.servoWrites
    else do pure (← c.summary c.count).servoWrites
  return {two.toCallBoundary with strobe,tone,servoWrites}

end PeriodicCode
end RTMQ.Lowering
