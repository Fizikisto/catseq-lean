import CatSeq.Dialect.Seq.Block

/-! Synchronization cuts the timeline. Never add timestamps across two
unrelated epochs or place an elastic wait inside a rigid parallel arm. -/
namespace CatSeq.Source
open RTMQ.IR

variable {r : Rig}

inductive Epochs (r : Rig) (α : Type) where
  | last (body : α)
  | sync (body : α) (cut : EventSource r) (rest : Epochs r α)

def Epochs.map (f : α → β) : Epochs r α → Epochs r β
  | .last x => .last (f x)
  | .sync x cut xs => .sync (f x) cut (xs.map f)

end CatSeq.Source
