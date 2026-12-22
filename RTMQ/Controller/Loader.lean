import RTMQ.Spec.Boards
import RTMQ.Machine.Words
import RTMQ.Profile.Rig

namespace RTMQ.Controller.Loader
open RTMQ.Spec RTMQ.IR

/-- RTLink channel zero, normal routing. FRM banks in increasing order.
The high payload instruction issues first. -/
def instructions (dst : Fin 65535) (first second : Instr) : Frame :=
  #v[encode second,encode first,0x400000,BitVec.ofNat 32 dst.val]

def assign (dst : Fin 65535) (addr : CsrAddr) (v : Word) : Frame :=
  instructions dst (wordHigh addr v) (wordLow addr v)

theorem assign_words (dst : Fin 65535) (addr : CsrAddr) (v : Word) :
    [(assign dst addr v)[1],(assign dst addr v)[0]] = (writeWord addr v).map encode := rfl

def deposit (dst : Fin 65535) (tag : Nat) (hi lo : Word) : Frame :=
  #v[lo,hi,BitVec.ofNat 32 tag,BitVec.ofNat 32 dst.val]

theorem instruction_order (dst : Fin 65535) (a b : Instr) :
    decode (instructions dst a b)[1] = some a ∧ decode (instructions dst a b)[0] = some b := by
  exact ⟨decode_encode a,decode_encode b⟩

/-- Machine snapshots supplied by an offline transport. Preserve the actual
Flex wrapper, including its FIFO, exceptions and smaller address space. -/
inductive Machine where
  | master (s : NodeState MasterExt)
  | rwg {caps : RwgCaps} (s : NodeState (RwgExt caps))
  | rsp (s : NodeState RspExt)
  | flex (s : NodeState Flex.Ext)

namespace Machine

def supports : Machine → BoardKind → Bool
  | .master _, .master | .rsp _, .rsp => true
  | @Machine.rwg a _, .rwg b => a == b
  | .flex s, .flex caps => s.ext.node.board.caps == caps
  | _, _ => false

def core : Machine → CoreState
  | .master s => s.toCoreState
  | .rwg s => s.toCoreState
  | .rsp s => s.toCoreState
  | .flex s => s.toCoreState

def cache : Machine → DataCache
  | .master s => s.ext.cache
  | .rwg s => s.ext.cache
  | .rsp s => s.ext.cache
  | .flex s => s.ext.node.cache

def scratch : Machine → Vector Word 16384
  | .master s => s.ext.scratch
  | .rwg s => s.ext.scratch
  | .rsp s => s.ext.scratch
  | .flex s => s.ext.node.scratch

def quiescent (m : Machine) : Bool :=
  let c := m.core
  c.holdAt.isSome && c.rsm == 0 && !c.pendingResume && !c.resumeMisaligned && c.excClean &&
    c.chiStaged.isNone && c.gloStaged.isNone && c.stk == 0

private def pair [Peripherals E] (s : NodeState E) (t : Nat) (a b : Word) : Option (NodeState E) := do
  let u ← injectRemoteInstr s t (← decode a)
  injectRemoteInstr u (t+1) (← decode b)

/-- Replay the ordered, already delivered frame stream at the receiving
node. Absolute network latency and routing are transport premises. -/
def deliver (m : Machine) (dst : Fin 65535) (f : Frame) : Option Machine := do
  guard (f[3].toNat == dst.val)
  let t := max m.core.wallClock m.core.fetchAt + 1
  if f[2] == 0x400000 then
    match m with
    | .master s => return .master (← pair s t f[1] f[0])
    | .rwg s => return .rwg (← pair s t f[1] f[0])
    | .rsp s => return .rsp (← pair s t f[1] f[0])
    | .flex s => return .flex (← pair s t f[1] f[0])
  guard (f[2].toNat < 2^20)
  let tag := f[2].truncate 20
  match m with
  | .master s => return .master (← receiveData s t tag f[1] f[0])
  | .rwg s => return .rwg (← receiveData s t tag f[1] f[0])
  | .rsp s => return .rsp (← receiveData s t tag f[1] f[0])
  | .flex s => return .flex (← Flex.receive s t tag f[1] f[0])

end Machine
def Machine.scp (m : Machine) : Vector Word 4 :=
  match m with
  | .master s => s.ext.scp
  | .rwg s => s.ext.scp
  | .rsp s => s.ext.scp
  | .flex s => s.ext.node.scp

/-- Copy one half from a reserved staging frame. The explicit DCA pair
and NOPs span the SCP read gap even for back-to-back injection. Use a
CSR source directly so no TCS scratch register crosses the boundary. -/
def copyHalf (dst : Fin 65535) (index address : Nat) : Array Frame :=
  #[instructions dst (.sfs scpAddr (.direct 0)) (.clo scpAddr (BitVec.ofNat 20 index) .next),
    assign dst dcaAddr (BitVec.ofNat 32 address)] ++
  Array.replicate 3 (instructions dst (.nop .next) (.nop .next)) ++
  #[instructions dst (.amk dcdAddr (.reg 1) (.csr scpAddr) .next) (.nop .next)]

/-- Between the selector in frame zero and the read in the last frame,
    every intervening frame issues two instructions. -/
theorem copy_gap (dst : Fin 65535) (index address : Nat) :
    scratchReadGap ≤ ((copyHalf dst index address).size - 2) * 2 := by
  change scratchReadGap ≤ (6 - 2) * 2
  decide

/-- The caller owns DCF/DCA/DCD and SCP selector/MEM, and reserves
the staging frame. Leave MEM at zero and restore that frame's data. -/
def staged (dst : Fin 65535) (base tag : Nat) (words : Array Word) (m : Machine) :
    Array Frame := Id.run do
  let mut frames := #[assign dst dcfAddr 0]
  for j in [:(words.size+1)/2] do
    frames := frames.push (deposit dst tag words[2*j]! (words[2*j+1]?.getD 0))
    frames := frames ++ copyHalf dst (2*tag) (base+8*j)
    if 2*j+1 < words.size then frames := frames ++ copyHalf dst (2*tag+1) (base+8*j+4)
  return frames ++ #[assign dst scpAddr 0,assign dst dcfAddr 0,
    deposit dst tag m.scratch[2*tag]! m.scratch[2*tag+1]!]

end RTMQ.Controller.Loader
