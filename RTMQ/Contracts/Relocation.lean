import RTMQ.Spec.Boards

namespace RTMQ.Lowering
open RTMQ.Spec

/-- A board callback can see the whole core. Physical board callbacks use only
    the cycle, cursor and board data. -/
class PcBlindBoard (B : Type) [BoardIO B] : Prop where
  get (c : CoreState) (p q : Nat) (e : B) (a : CsrAddr) (tr : Bool) :
    BoardIO.get {c with pc := p, lastIchPc := q} e a tr = BoardIO.get c e a tr
  put (c : CoreState) (p q : Nat) (e : B) (a : CsrAddr) (m v : Word) :
    BoardIO.put {c with pc := p, lastIchPc := q} e a m v = BoardIO.put c e a m v

instance : PcBlindBoard MasterState := ⟨by intros; rfl, by intros; rfl⟩
instance : PcBlindBoard RspState := ⟨by intros; rfl, by intros; rfl⟩
instance {caps : RwgCaps} : PcBlindBoard (RwgState caps) := ⟨by intros; rfl, by intros; rfl⟩

instance : PcBlindBoard Flex.State := ⟨by intros; rfl, by intros; rfl⟩

end RTMQ.Lowering
