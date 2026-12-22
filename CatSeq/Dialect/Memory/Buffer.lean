import CatSeq.Dialect.Param.Expr
import RTMQ.Profile.Rig

namespace CatSeq.Source
open RTMQ.IR

namespace Memory

inductive Lifetime where
  | constant | input | mutable
  deriving DecidableEq, Repr

inductive Element where
  | word | index | dac
  deriving DecidableEq, Repr

abbrev Element.ty : Element → Ty
  | .word => .word
  | .index => .index
  | .dac => .dac

/-- The identity is local to the owner. Linking checks every use
against one declaration, including lifetime, shape and element type. -/
structure Object (r : Rig) where
  owner : BoardId r
  id : Nat
  life : Lifetime
  size : Nat
  element : Element
  deriving DecidableEq

structure Counter (r : Rig) where
  owner : BoardId r
  serial : Nat
  count : Nat
  deriving DecidableEq

inductive Index (r : Rig) where
  | fixed (i : Nat)
  | current (counter : Counter r)
  deriving DecidableEq

def Index.fits (obj : Object r) : Index r → Bool
  | .fixed i => i < obj.size
  | .current c => c.owner == obj.owner && 0 < c.count && c.count ≤ obj.size && c.count < 2^32

/-- Hardware counts down from n to 1. Convert back to the zero-based
iteration before scaling by the element width. -/
theorem counter_bound {n remaining : Nat} (pos : 0 < remaining) (le : remaining ≤ n) :
    n - remaining < n := by omega

theorem address_bound {base n capacity : Nat} (fits : base + 4*n ≤ capacity)
    (width : capacity ≤ 2^32) (i : Fin n) :
    base + 4*i.val + 4 ≤ capacity ∧
    (BitVec.ofNat 32 (base + 4*i.val)).toNat = base + 4*i.val := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

inductive Op (r : Rig) (Γ : Scope) where
  | load (obj : Object r) (index : Index r) (serial : Nat)
  | store (obj : Object r) (index : Index r) (value : Expr Γ obj.element.ty)
  deriving DecidableEq

def Op.check : Op r Γ → Except String Unit
  | .load obj i _ => do
    unless i.fits obj do throw "buffer load outside shape"
  | .store obj i x => do
    unless obj.life == .mutable && i.fits obj do throw "invalid buffer store"
    discard x.analyze

/-- One object in the source semantics. A read returns a value, so
reusing it after a write cannot fetch the new contents. -/
abbrev Contents (e : Element) (n : Nat) := Vector e.ty.Value n

theorem read_write (v : Contents e n) (i : Fin n) (x : e.ty.Value) :
    (v.set i x)[i] = x := by simp

theorem disjoint (v : Contents e n) (i j : Fin n) (x : e.ty.Value) (h : i ≠ j) :
    (v.set i x)[j] = v[j] := Vector.getElem_set_ne i.isLt j.isLt (Fin.val_ne_of_ne h)

end Memory

structure Buffer (r : Rig) (life : Memory.Lifetime) (n : Nat) (e : Memory.Element := .word) where
  owner : BoardId r
  id : Nat

def Buffer.object (b : Buffer r life n e) : Memory.Object r :=
  ⟨b.owner,b.id,life,n,e⟩

end CatSeq.Source
