import Conversion.CatSeqToRTMQ.Host.Setup

/-! Sparse relocation of a fixed instruction layout. Word indices are assigned
once, before filtering out constants. The typed image API excludes caller-supplied
edits, addresses or images. -/
open CatSeq
namespace Pipeline.RTMQ.Host
open RTMQ.Spec Template Source Conversion.CatSeqToRTMQ.Host

variable {s : Schema}

def keys : Setup s → List s.Index
  | .fixed _ => []
  | .chi _ x => x.keys
  | .clo _ x _ => x.keys

private theorem stable (x : Setup s) (a b : Binding s) (h : Agree (keys x) a b) :
    x.eval a = x.eval b := by
  cases x with
  | fixed => rfl
  | chi _ v | clo _ v _ => simp only [Setup.eval, v.stable a b h]

def mask : Setup s → Word
  | .fixed _ => 0
  | .chi .. => 0xfff
  | .clo .. => 0xfffff

theorem outside_field (x : Setup s) (a b : Binding s) :
    encode (x.eval a) &&& ~~~(mask x) = encode (x.eval b) &&& ~~~(mask x) := by
  cases x with
  | fixed => rfl
  | chi =>
    simp only [Setup.eval, encode, mask]
    rw [show ~~~(0xfff : Word) = BitVec.allOnes 20 ++ 0#12 from rfl]
    rw [BitVec.and_append, BitVec.and_append, BitVec.and_zero, BitVec.and_zero]
  | clo =>
    simp only [Setup.eval, encode, mask]
    rw [show ~~~(0xfffff : Word) = BitVec.allOnes 12 ++ 0#20 from rfl]
    rw [BitVec.and_append, BitVec.and_append, BitVec.and_zero, BitVec.and_zero]

abbrev Relocation (s : Schema) := Setup s × Nat
abbrev Edit := Nat × Word

def table (xs : List (Setup s)) (pc := 0) : List (Relocation s) :=
  (xs.zipIdx pc).filter fun p => !(keys p.1).isEmpty

def full (xs : List (Setup s)) (b : Binding s) : List Word :=
  xs.map fun x => encode (x.eval b)

/-- Skip the codec when its dependencies are unchanged. Then suppress
unchanged halves of paired words, including after quantization. -/
def changes (rs : List (Relocation s)) (a b : Binding s) (im : Array Word) : List Edit :=
  rs.filterMap fun (x,i) =>
    if Agree (keys x) a b then none else
      let w := encode (x.eval b)
      if im[i]? = some w then none else some (i,w)

def applyEdits (edits : List Edit) (im : Array Word) : Array Word :=
  edits.foldr (fun e arr => arr.setIfInBounds e.1 e.2) im

private theorem apply_tail (xs : List (Setup s)) (a b : Binding s) (pre : List Word)
    (im : Array Word) (h : im.toList = pre ++ full xs a) :
    (applyEdits (changes (table xs pre.length) a b im) im).toList = pre ++ full xs b := by
  induction xs generalizing pre with
  | nil => exact h
  | cons x xs ih =>
    let u := encode (x.eval a)
    let v := encode (x.eval b)
    change im.toList = pre ++ u :: full xs a at h
    change _ = pre ++ v :: full xs b
    have tail := ih (pre ++ [u]) (by simpa using h)
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at tail
    have pc : im[pre.length]? = some u := by
      rw [← Array.getElem?_toList, h, List.getElem?_append_right (Nat.le_refl _)]
      simp
    simp only [table, List.zipIdx_cons, List.filter_cons, changes,
      applyEdits] at tail ⊢
    by_cases agree : Agree (keys x) a b
    · have eq : u = v := congrArg encode (stable x a b agree)
      split <;> simpa only [List.filterMap_cons, agree, ↓reduceIte, eq] using tail
    · have has : (keys x).isEmpty = false := by
        cases hk : keys x with
        | nil => exact False.elim (agree (by simp [Agree, hk]))
        | cons => rfl
      simp only [has, Bool.not_false, ↓reduceIte, List.filterMap_cons, agree, pc,
        Option.some.injEq]
      by_cases same : u = v
      · simpa only [same, show encode (x.eval b) = v from rfl, ↓reduceIte] using tail
      · simp only [show encode (x.eval b) = v from rfl, same, ↓reduceIte, List.foldr_cons,
          Array.toList_setIfInBounds, tail, List.set_append_right _ _ (Nat.le_refl _),
          Nat.sub_self, List.set_cons_zero]

theorem relink (xs : List (Setup s)) (a b : Binding s) :
    applyEdits (changes (table xs) a b (full xs a).toArray) (full xs a).toArray =
      (full xs b).toArray := by
  apply Array.toList_inj.mp
  simpa using apply_tail xs a b [] (full xs a).toArray (by simp)

end Pipeline.RTMQ.Host
