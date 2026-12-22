import RTMQ.Contracts.Storage
import RTMQ.Profile.Rig

namespace RTMQ.Storage
open RTMQ.IR RTMQ.Spec

/-- Board manuals, Platform Options, W_SCP_ADR and W_DCH.
SCP capacity is in 64-bit frames. DCH capacity is in bytes. -/
def frames : BoardKind → Nat
  | .master | .rwg _ | .rsp => frameCount
  | .flex _ => Flex.scratchFrames

def bytes : BoardKind → Nat
  | .master | .rwg _ => masterCache.bytes
  | .rsp => rspCache.bytes
  | .flex _ => Flex.dataBytes

/-- Byte address in the supported single-word primary-port mode. -/
def wordAddress (k : BoardKind) (a : Nat) : Option (BitVec 20) := do
  guard (a % 4 == 0 && a + 4 ≤ Storage.bytes k && a < 2^20)
  return BitVec.ofNat 20 a

def scratchWord (tag : Fin n) (half : Fin 2) : Fin (2*n) :=
  ⟨2*tag.val + half.val, by omega⟩

theorem halves_distinct (tag : Fin n) : scratchWord tag 0 ≠ scratchWord tag 1 := by
  simp [scratchWord, Fin.ext_iff]

/-- Each page belongs to exactly one address space. -/
structure Page (capacity : Nat) where
  first : Nat
  limit : Nat
  nonempty : first < limit
  fits : limit ≤ capacity
  deriving DecidableEq

namespace Page

def index (page : Page n) (i : Fin (page.limit - page.first)) : Fin n :=
  ⟨page.first + i.val, by have := page.fits; omega⟩

def Disjoint (a b : Page n) := a.limit ≤ b.first ∨ b.limit ≤ a.first

theorem index_disjoint {a b : Page n} (h : Disjoint a b) (i j) :
    a.index i ≠ b.index j := by
  simp only [index, ne_eq, Fin.ext_iff]
  unfold Disjoint at h
  omega

theorem word_disjoint {a b : Page n} (h : Disjoint a b) (i j) (k l : Fin 2) :
    scratchWord (a.index i) k ≠ scratchWord (b.index j) l := by
  have ne := index_disjoint h i j
  simp only [scratchWord, ne_eq, Fin.ext_iff] at *
  omega

end Page

/-- Constructors keep mailbox tags, input frames and DCH byte offsets
distinct at the external layout boundary. DCH slots hold whole words. -/
inductive Allocation where
  | mailbox (tag : Nat)
  | input (firstFrame count : Nat)
  | data (byteOffset words : Nat)
  deriving DecidableEq

def Allocation.range (k : BoardKind) : Allocation → Except String (Page (frames k) ⊕ Page (bytes k))
  | .mailbox t => .inl <$> page (frames k) t 1
  | .input t n => .inl <$> page (frames k) t n
  | .data a n => do
    unless a % 4 == 0 do throw "unaligned DCH word"
    return .inr (← page (bytes k) a (4*n))
where
  page (cap base size : Nat) : Except String (Page cap) :=
    if h : base < base + size ∧ base + size ≤ cap then .ok ⟨base,base+size,h.1,h.2⟩
    else .error "empty or out-of-bounds storage reservation"

structure Layout (k : BoardKind) where
  scp : List (Page (frames k))
  dch : List (Page (bytes k))
  scpDisjoint : scp.Pairwise Page.Disjoint
  dchDisjoint : dch.Pairwise Page.Disjoint

instance (a b : Page n) : Decidable (a.Disjoint b) := by unfold Page.Disjoint; infer_instance

def layout (k : BoardKind) (xs : List Allocation) : Except String (Layout k) := do
  let pages ← xs.mapM (Allocation.range k)
  let scp := pages.filterMap Sum.getLeft?
  let dch := pages.filterMap Sum.getRight?
  if h : scp.Pairwise Page.Disjoint ∧ dch.Pairwise Page.Disjoint then
    return ⟨scp,dch,h.1,h.2⟩
  throw "overlapping storage reservations"

def checkLayout (xs : List (BoardId r × Allocation)) : Except String Unit := do
  for i in List.finRange r.boards.size do
    discard (layout r.boards[i].kind (xs.filterMap fun (j,x) => if i == j then some x else none))

end RTMQ.Storage
