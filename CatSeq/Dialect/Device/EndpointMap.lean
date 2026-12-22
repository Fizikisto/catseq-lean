import CatSeq.Dialect.Device.Channel

namespace CatSeq
open RTMQ.IR

/-- A persistent binary radix index. A physical key determines the path
    length, independently of how many other pads have been registered. -/
inductive EndpointIndex (α : Type) where
  | empty
  | node (value : Option α) (even odd : EndpointIndex α)

namespace EndpointIndex

def find (tree : EndpointIndex α) (key : Nat) : Option α :=
  match tree with
  | .empty => none
  | .node value even odd =>
    if key == 0 then value
    else if key % 2 == 0 then even.find (key/2) else odd.find (key/2)

private def putBits (item : α) : Nat → Nat → EndpointIndex α → EndpointIndex α
  | depth, key, tree =>
    let (value, even, odd) := match tree with
      | .empty => (none, .empty, .empty)
      | .node v l r => (v, l, r)
    match depth with
    | 0 => .node (some item) even odd
    | n+1 =>
      if key % 2 == 0 then .node value (putBits item n (key/2) even) odd
      else .node value even (putBits item n (key/2) odd)

def put (tree : EndpointIndex α) (key : Nat) (item : α) : EndpointIndex α :=
  putBits item (if key == 0 then 0 else key.log2+1) key tree

theorem find_put (tree : EndpointIndex α) (key : Nat) (item : α) :
    (tree.put key item).find key = some item := by
  induction key using Nat.strongRecOn generalizing tree with
  | ind key ih =>
    by_cases small : key < 2
    · have : key = 0 ∨ key = 1 := by omega
      rcases this with rfl | rfl <;> cases tree <;> rfl
    have pos : key ≠ 0 := by omega
    have half : key / 2 ≠ 0 := by omega
    have step := ih (key / 2) (by omega)
    simp [put, half] at step
    simp [put, pos, Nat.log2_def key, Nat.le_of_not_gt small]
    rw [putBits.eq_def]
    cases tree <;> by_cases even : key % 2 = 0 <;>
      simp [pos, find, even, step]

private theorem put_pos (key : Nat) (item : α) (v : Option α) (l r : EndpointIndex α)
    (pos : key ≠ 0) :
    (node v l r).put key item =
      if key % 2 = 0 then node v (l.put (key/2) item) r
      else node v l (r.put (key/2) item) := by
  by_cases small : key < 2
  · have : key = 1 := by omega
    subst key; rfl
  have half : key / 2 ≠ 0 := by omega
  simp [put,pos,half,Nat.log2_def key,Nat.le_of_not_gt small]
  rw [putBits.eq_def]
  simp

theorem find_put_ne (tree : EndpointIndex α) (key j : Nat) (item : α) (ne : key ≠ j) :
    (tree.put key item).find j = tree.find j := by
  induction key using Nat.strongRecOn generalizing tree j with
  | ind key ih =>
    suffices ∀ v l r, ((node v l r).put key item).find j = (node v l r).find j by
      cases tree with
      | node => apply this
      | empty =>
        have eq : (empty : EndpointIndex α).put key item = (node none empty empty).put key item := by
          unfold put; rw [putBits.eq_def,putBits.eq_def]
        rw [eq,this]; simp [find]
    intro v l r
    by_cases pos : key = 0
    · subst key; simp [put,putBits,find,show j ≠ 0 by omega]
    rw [put_pos key item v l r pos]
    by_cases zero : j = 0
    · subst j; split <;> rfl
    have step := ih (key/2) (by omega)
    split <;> simp only [find,beq_iff_eq,zero,↓reduceIte] <;> split <;>
      first | rfl | apply step; omega

def fold (tree : EndpointIndex α) (f : β → α → β) (init : β) : β :=
  match tree with
  | .empty => init
  | .node value even odd =>
    odd.fold f (even.fold f (value.elim init (f init)))

end EndpointIndex

structure EndpointMap (rig : Rig) (α : Type) where
  entries : EndpointIndex (WireEndpoint rig × α) := .empty

namespace EndpointMap

def lookup (m : EndpointMap r α) (e : WireEndpoint r) : Option α :=
  (m.entries.find e.physicalKey).map Prod.snd

def insert (m : EndpointMap r α) (e : WireEndpoint r) (value : α) : EndpointMap r α :=
  ⟨m.entries.put e.physicalKey (e, value)⟩

theorem lookup_insert (m : EndpointMap r α) (e : WireEndpoint r) (value : α) :
    (m.insert e value).lookup e = some value := by
  simp [lookup, insert, EndpointIndex.find_put]

theorem lookup_insert_ne (m : EndpointMap r α) (e j : WireEndpoint r) (value : α)
    (ne : e.physicalKey ≠ j.physicalKey) :
    (m.insert e value).lookup j = m.lookup j := by
  simp [lookup, insert, EndpointIndex.find_put_ne _ _ _ _ ne]

def contains (m : EndpointMap r α) (e : WireEndpoint r) := (m.entries.find e.physicalKey).isSome

def toList (m : EndpointMap r α) : List (WireEndpoint r × α) :=
  m.entries.fold (fun acc pair => pair :: acc) []

def ofList (xs : List (WireEndpoint r × α)) : EndpointMap r α :=
  xs.foldr (fun (e, v) acc => acc.insert e v) {}

def overlay (base delta : EndpointMap r α) : EndpointMap r α :=
  delta.entries.fold (fun acc (e, v) => acc.insert e v) base

end EndpointMap

end CatSeq
