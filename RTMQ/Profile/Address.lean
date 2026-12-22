import RTMQ.Profile.Rig

namespace RTMQ.IR

/-- A unicast address. Node 0xffff is reserved. -/
structure PhysicalAddress where
  space : Nat
  node : Fin 65535
  deriving DecidableEq, Repr

structure AddressMap (r : Rig) where
  resolve : BoardId r → PhysicalAddress
  unique : ∀ i j, resolve i = resolve j → i = j

def AddressMap.check (f : BoardId r → PhysicalAddress) : Except String (AddressMap r) :=
  if h : ∀ i j, f i = f j → i = j then .ok ⟨f,h⟩
  else .error "duplicate unicast address in transport space"

def AddressMap.sameBus (a : AddressMap r) (i j : BoardId r) : Bool :=
  (a.resolve i).space == (a.resolve j).space

/-- Broadcast reaches the entire physical bus, including excluded receivers. -/
def AddressMap.aliasesNode (a : AddressMap r) (sender : BoardId r) (dst : Fin 65536) : Bool :=
  (List.finRange r.boards.size).any fun i => a.sameBus sender i && (a.resolve i).node.val == dst.val

def AddressMap.routes (a : AddressMap r) (sender : BoardId r) (targets : List (BoardId r)) :
    Except String (List (BoardId r × Fin 65535)) := do
  unless targets.Nodup do throw "ambiguous routes"
  targets.mapM fun i => do
    unless sender != i && a.sameBus sender i do throw "unreachable mailbox"
    return (i,(a.resolve i).node)

end RTMQ.IR
