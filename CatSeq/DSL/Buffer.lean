import CatSeq.DSL.Builder

namespace CatSeq.Source.Buffer

def load (b : Buffer r life n e) (i : Fin n) : Build r Γ E (Expr Γ e.ty) :=
  Build.capture b.owner fun id => .memory (.load b.object (.fixed i.val) id.serial)

def store (b : Buffer r .mutable n e) (i : Fin n) (value : Expr Γ e.ty) :
    Build r Γ E Unit :=
  Build.add (.emit (.memory (.store b.object (.fixed i.val) value)))

structure Index (r : RTMQ.IR.Rig) (n : Nat) where
  owner : RTMQ.IR.BoardId r
  serial : Nat

def Index.counter (i : Index r n) : Memory.Counter r := ⟨i.owner,i.serial,n⟩

def loadAt (b : Buffer r life n e) (i : Index r n) : Build r Γ E (Expr Γ e.ty) :=
  Build.capture b.owner fun id => .memory (.load b.object (.current i.counter) id.serial)

def storeAt (b : Buffer r .mutable n e) (i : Index r n) (value : Expr Γ e.ty) :
    Build r Γ E Unit :=
  Build.add (.emit (.memory (.store b.object (.current i.counter) value)))

def forEachIndex (b : Buffer r life n e) (body : Index r n → Build r Γ E Unit)
    (period : Option CatSeq.Duration := none) : Build r Γ E Unit := ⟨fun ctx => do
  unless 0 < n && n < 2^32 do throw "invalid table iteration count"
  let i : Index r n := ⟨b.owner,ctx.path⟩
  (Build.loop (.indexed i.counter) (body i) period).fromContext ctx.left⟩

end CatSeq.Source.Buffer
