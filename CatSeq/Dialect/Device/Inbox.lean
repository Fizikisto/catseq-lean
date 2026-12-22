import RTMQ.Profile.Rig

namespace CatSeq.Source
open RTMQ.IR

/-- Logical receive slot. The target checks placement against node capacity. -/
structure Inbox (r : Rig) where
  owner : BoardId r
  id : Nat
  deriving DecidableEq

namespace Mailbox

/-- Both the host and the realtime builder use the same payload field order. -/
class Codec (P : Type → Type) where
  pack : {α : Type} → P α → α × α
  unpack : {α : Type} → α × α → P α
  roundtrip : ∀ {α : Type} (x : P α), unpack (pack x) = x

structure Pair (α : Type) where
  hi : α
  lo : α

instance : Codec Pair where
  pack x := (x.hi,x.lo)
  unpack x := ⟨x.1,x.2⟩
  roundtrip _ := rfl

/-- Observing the second half later needs a stability premise. There is
no consumption, queue or atomic two-word read. -/
def observe [Codec P] (first last : P α) : P α :=
  Codec.unpack ((Codec.pack first).1,(Codec.pack last).2)

theorem stable [Codec P] (first last : P α) (h : last = first) :
    observe first last = first := by
  subst last
  exact Codec.roundtrip first

structure In (r : Rig) (P : Type → Type) where
  slot : Inbox r

structure Out (r : Rig) (P : Type → Type) where
  sender : BoardId r
  target : In r P

end Mailbox
end CatSeq.Source
