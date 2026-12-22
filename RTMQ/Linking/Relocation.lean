import RTMQ.Linking.Linker

namespace RTMQ.Lowering.RelocTerm

/-- Shift symbolic block IDs before linking into an enclosing program. -/
def relocate (base : Nat) : RelocTerm → RelocTerm
  | .fallthrough b => .fallthrough (base+b)
  | .jumpRel b => .jumpRel (base+b)
  | .jumpAbs b => .jumpAbs (base+b)
  | .indexedAbs idx b n => .indexedAbs idx (base+b) n
  | .branchRel cond t f => .branchRel cond (base+t) (base+f)
  | .constBranch cond t f => .constBranch cond (base+t) (base+f)
  | .wideBranch cond t f bal => .wideBranch cond (base+t) (base+f) bal
  | .call f ret => .call (base+f) (base+ret)
  | .retLnk => .retLnk
  | .retReg tmp => .retReg tmp
  | .preparedWait r b => .preparedWait r (base+b)
  | .barrierHold b => .barrierHold (base+b)
  | .haltHold => .haltHold

theorem relocate_zero (t : RelocTerm) : relocate 0 t = t := by
  cases t <;> simp [relocate]

theorem relocate_add (a b : Nat) (t : RelocTerm) :
    relocate a (relocate b t) = relocate (a+b) t := by
  cases t <;> simp [relocate, Nat.add_assoc]

theorem relocate_cycles (base : Nat) (term : RelocTerm) (taken : Bool) :
    termCycles (relocate base term) taken = termCycles term taken := by
  cases term <;> cases taken <;> rfl

theorem relocate_wordCount (a : Nat) (t : RelocTerm) :
    (relocate a t).wordCount = t.wordCount := by
  cases t <;> rfl

end RTMQ.Lowering.RelocTerm
