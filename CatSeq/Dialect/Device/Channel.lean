import RTMQ.Dialect.Program.Control
import CatSeq.Units

namespace CatSeq
open RTMQ.Spec RTMQ.IR

inductive RfSafetyMode where
  | muteOnStop
  | keepNominal (minAmp : Amp := .zero) (returnRamp : Option Duration := none)
  deriving DecidableEq

structure RfPath (rig : Rig) where
  board : BoardId rig
  (pdmDelay sbgDelay : Duration := 0)
  deriving DecidableEq

instance : Coe (BoardId rig) (RfPath rig) := ⟨fun i => {board := i}⟩

instance [OfNat (BoardId rig) n] : OfNat (RfPath rig) n := ⟨{board := OfNat.ofNat n}⟩

structure RfChan (rig : Rig) extends RfPath rig where
  caps : RwgCaps
  kindEq : rig.boards[board].kind = .rwg caps := by decide
  sbg : Fin 128
  toneOk : sbg.val % 32 < caps.tonesPerPort := by decide
  markPin : Option (Fin 4) := none
  passFactor : Nat := 1
  passPositive : 0 < passFactor := by decide
  idleTone : StaticTone := ⟨0, .zero, .zero, false⟩
  ampRampCapable : Bool := true
  safety : RfSafetyMode := .muteOnStop
  deriving DecidableEq

def RfChan.onPort (path : RfPath rig) (caps : RwgCaps) (port : Fin 4) (tone : Nat := 0)
    (markPin : Option (Fin 4) := none) (passFactor : Nat := 1)
    (idleTone : StaticTone := ⟨0, .zero, .zero, false⟩) (ampRampCapable := true)
    (safety : RfSafetyMode := .muteOnStop)
    (kindEq : rig.boards[path.board].kind = .rwg caps := by decide)
    (slot : tone < min 32 caps.tonesPerPort := by decide)
    (passPositive : 0 < passFactor := by decide) : RfChan rig :=
  have := port.isLt
  { toRfPath := path
    caps, kindEq, markPin, passFactor, passPositive, idleTone, ampRampCapable, safety
    sbg := ⟨port.val * 32 + tone, by omega⟩
    toneOk := by
      dsimp
      omega }

def RfChan.port (ch : RfChan rig) : Fin 4 := ⟨ch.sbg.val / 32, by omega⟩

inductive TtlPin (rig : Rig)
  | master (board : BoardId rig) (kind : rig.boards[board].kind = .master := by decide)
    (pin : Fin 32)
  | rwg (board : BoardId rig) (caps : RwgCaps)
    (kind : rig.boards[board].kind = .rwg caps := by decide) (pin : Fin 4)
  | rsp (board : BoardId rig) (kind : rig.boards[board].kind = .rsp := by decide) (pin : Fin 2)
  deriving DecidableEq

def TtlPin.board : TtlPin rig → BoardId rig
  | .master i .. | .rwg i .. | .rsp i .. => i

/-- Physical pin number shared by the endpoint, output delay and encoder. -/
def TtlPin.index : TtlPin rig → Nat
  | .master _ _ p => p.val
  | .rwg _ _ _ p => p.val
  | .rsp _ _ p => p.val

structure TtlOut (rig : Rig) where
  pin : TtlPin rig
  idleLevel : Bool := false
  lead : Duration := 0
  deriving DecidableEq

def TtlOut.master (b : BoardId r) (h : r.boards[b].kind = .master := by decide)
    (p : Fin 32) : TtlOut r :=
  ⟨.master b h p, false, 0⟩

def TtlOut.rwg (b : BoardId r) (c : RwgCaps) (h : r.boards[b].kind = .rwg c := by decide)
    (p : Fin 4) : TtlOut r :=
  ⟨.rwg b c h p, false, 0⟩

def TtlOut.rsp (b : BoardId r) (h : r.boards[b].kind = .rsp := by decide) (p : Fin 2) : TtlOut r :=
  ⟨.rsp b h p, false, 0⟩

structure DacOut (rig : Rig) where
  board : BoardId rig
  kindEq : rig.boards[board].kind = .rsp := by decide
  channel : Fin 6
  idleCode : BitVec 20 := 0
  deriving DecidableEq

structure ServoOut (rig : Rig) where
  board : BoardId rig
  kindEq : rig.boards[board].kind = .rsp := by decide
  channel : Fin 2
  idleRoute : Word := 0x80000
  deriving DecidableEq

structure RspControl (rig : Rig) where
  board : BoardId rig
  kindEq : rig.boards[board].kind = .rsp := by decide

def gpioPinCount : BoardKind → Nat
  | .master => 32
  | .rwg _ => 4
  | .rsp => 2
  | .flex caps => min 32 caps.nDio

/-- OASM `oasm/dev/main.py` maps TRG1 to bit 8 (0x100) and TRG0 to bit 9
    (0x200). The Resume Request Channels table in `05_Master.md:414` lists
    them in the opposite order. GPIO pins share the aggregate wake bit 7. -/
inductive TriggerPin (kind : BoardKind) where
  | gpio (pin : Nat) (valid : pin < gpioPinCount kind := by decide)
  | trg0 (master : kind = .master := by decide)
  | trg1 (master : kind = .master := by decide)
  deriving DecidableEq

def TriggerPin.source : TriggerPin k → TriggerSource
  | .gpio .. => .gpio
  | .trg0 _ => .trg0
  | .trg1 _ => .trg1

structure TrigIn (rig : Rig) where
  board : BoardId rig
  source : TriggerPin rig.boards[board].kind
  preload : Option (BitVec 31) := none
  flush : Bool := false
  readTag : Bool := false
  /-- Sampled input to resumed fetch in the model. Use none for unknown latency. -/
  release : Option Nat := some 0
  deriving DecidableEq

def TrigIn.config (ch : TrigIn rig) : TriggerConfig :=
  ⟨ch.source.source, ch.preload, ch.flush, ch.readTag, none⟩

inductive WireEndpoint (rig : Rig)
  | input (board : BoardId rig) (source : TriggerPin rig.boards[board].kind)
  | servo (board : BoardId rig) (channel : Fin 2)
  | rwgPdm (board : BoardId rig) (port : Fin 4)
  | generator (board : BoardId rig) (sbg : Fin 128)
  | output (board : BoardId rig) (pin : Nat)
  deriving DecidableEq

def DacOut.wire (i : BoardId r) (ch : Fin 6) : WireEndpoint r := .output i (32 + ch.val)

def DacOut.endpoint (c : DacOut r) := DacOut.wire c.board c.channel

def RspControl.pin (adc : Bool) : Nat := if adc then 38 else 39

def Source.portMask (p : Fin 4) : Word := 7 <<< (4 * p.val)

def ServoOut.endpoint (c : ServoOut r) : WireEndpoint r := .servo c.board c.channel

def RfChan.endpoints (ch : RfChan rig) : List (WireEndpoint rig) :=
  .generator ch.board ch.sbg :: ch.markPin.toList.map (fun p => .output ch.board p.val)

def TtlOut.endpoint (ch : TtlOut rig) : WireEndpoint rig :=
  .output ch.pin.board ch.pin.index

abbrev PairwiseDisjoint (xs : List (WireEndpoint rig)) : Prop := xs.Pairwise (· ≠ ·)

structure RfBank (rig : Rig) (n : Nat) extends RfPath rig where
  caps : RwgCaps
  kindEq : rig.boards[board].kind = .rwg caps := by decide
  port : Fin 4
  baseTone : Nat := 0
  valid : baseTone + n ≤ min 32 caps.tonesPerPort := by decide
  idleGrid : Array StaticTone := #[]
  idleGridFits : idleGrid.size ≤ n := by decide
  safety : RfSafetyMode := .muteOnStop
  ampRampCapable : Bool := true

def RfBank.onPort (path : RfPath rig) (caps : RwgCaps) (port : Fin 4) (baseTone : Nat := 0)
    (idleGrid : Array StaticTone := #[]) (safety : RfSafetyMode := .muteOnStop)
    (ampRampCapable := true) (kindEq : rig.boards[path.board].kind = .rwg caps := by decide)
    (valid : baseTone + n ≤ min 32 caps.tonesPerPort := by decide)
    (idleGridFits : idleGrid.size ≤ n := by decide) : RfBank rig n :=
  { toRfPath := path
    caps, kindEq, port, baseTone, valid, idleGrid, idleGridFits, safety, ampRampCapable }

def RfBank.lane (b : RfBank rig n) (k : Fin n) : RfChan rig :=
  have := b.valid
  have := b.port.isLt
  { board := b.board
    caps := b.caps
    kindEq := b.kindEq
    pdmDelay := b.pdmDelay
    sbgDelay := b.sbgDelay
    idleTone := b.idleGrid[k.val]?.getD ⟨0, .zero, .zero, false⟩
    safety := b.safety
    ampRampCapable := b.ampRampCapable
    sbg := ⟨b.port.val * 32 + b.baseTone + k.val, by omega⟩
    toneOk := by
      dsimp
      omega }

def RfBank.endpoints (b : RfBank rig n) : List (WireEndpoint rig) :=
  (List.finRange n).map fun k => .generator b.board (b.lane k).sbg

theorem RfBank.pairwiseDisjoint (b : RfBank rig n) : PairwiseDisjoint b.endpoints := by
  apply (List.nodup_finRange n).map
  intro i j h eq
  apply h
  exact Fin.ext (by simpa [RfBank.lane] using congrArg Fin.val (WireEndpoint.generator.inj eq).2)

private def endpointIndex (b : Fin n) (pin : Nat) := n * pin + b.val

private theorem endpointIndex_inj {b c : Fin n} {p q : Nat}
    (h : endpointIndex b p = endpointIndex c q) : b = c ∧ p = q := by
  have h₁ := congrArg (· % n) h
  have h₂ := congrArg (· / n) h
  have hn : 0 < n := Nat.zero_lt_of_lt b.isLt
  simp [endpointIndex, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt c.isLt] at h₁
  simp [endpointIndex, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, Nat.div_eq_of_lt c.isLt] at h₂
  exact ⟨Fin.ext h₁, h₂⟩

private def TriggerPin.index : TriggerPin k → Nat
  | .gpio pin _ => 2 * pin + 1
  | .trg0 _ => 0x200
  | .trg1 _ => 0x100

private theorem TriggerPin.index_injective {x y : TriggerPin k}
    (h : x.index = y.index) : x = y := by
  cases x <;> cases y <;> simp_all [index] <;> omega

def WireEndpoint.key : WireEndpoint r → Nat
  | .servo b ch => 5 * endpointIndex b ch.val + 4
  | .input b s => 5 * endpointIndex b s.index
  | .rwgPdm b p => 5 * endpointIndex b p.val + 1
  | .generator b p => 5 * endpointIndex b p.val + 2
  | .output b p => 5 * endpointIndex b p + 3

theorem WireEndpoint.key_injective {x y : WireEndpoint r} (h : x.key = y.key) : x = y := by
  cases x <;> cases y <;> simp only [key] at h <;> try omega
  all_goals
    simp only [Nat.add_right_cancel_iff, Nat.mul_left_cancel_iff (by decide : 0 < 5)] at h
    obtain ⟨rfl, hp⟩ := endpointIndex_inj h
  case servo.servo => exact congrArg _ (Fin.ext hp)
  case input.input => exact congrArg _ (TriggerPin.index_injective hp)
  case rwgPdm.rwgPdm => exact congrArg _ (Fin.ext hp)
  case generator.generator => exact congrArg _ (Fin.ext hp)
  case output.output => exact congrArg _ hp

/-- GPIO input and output share one physical pad. Keep the direction in the
    logical endpoint for the Master byte-direction check. -/
def WireEndpoint.physicalKey : WireEndpoint r → Nat
  | .input board (.gpio pin _) => (WireEndpoint.output board pin).key
  | ep => ep.key

private def increasingFrom (k : Nat) : List (WireEndpoint r) → Bool
  | [] => true
  | x :: xs => k < x.physicalKey && increasingFrom x.physicalKey xs

def sortedKeys : List (WireEndpoint r) → Bool
  | [] => true
  | x :: xs => increasingFrom x.physicalKey xs

private theorem increasing_spec {xs : List (WireEndpoint r)} (h : increasingFrom k xs = true) :
    (∀ x ∈ xs, k < x.physicalKey) ∧ PairwiseDisjoint xs := by
  induction xs generalizing k with
  | nil => simp [PairwiseDisjoint]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := Bool.and_eq_true_iff.mp h
    have lt := of_decide_eq_true hx
    obtain ⟨greater, disj⟩ := ih ht
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, disj⟩⟩
    · intro y hy
      cases List.mem_cons.mp hy with
      | inl eq => simpa [eq] using lt
      | inr mem => exact Nat.lt_trans lt (greater y mem)
    · intro y hy eq
      exact (Nat.ne_of_lt (greater y hy)) (congrArg WireEndpoint.physicalKey eq)

theorem pairwiseDisjoint_of_sortedKeys {xs : List (WireEndpoint r)} (h : sortedKeys xs = true) :
    PairwiseDisjoint xs := by
  cases xs with
  | nil => exact .nil
  | cons x xs =>
    obtain ⟨lt, tail⟩ := increasing_spec h
    exact .cons (fun y hy eq => (Nat.ne_of_lt (lt y hy)) (congrArg WireEndpoint.physicalKey eq)) tail

inductive BundleAtom (rig : Rig) where
  | ttlOut (ch : TtlOut rig)
  | rfChan (ch : RfChan rig)
  | servoOut (ch : ServoOut rig)
  | dacOut (ch : DacOut rig)
  | readOnly (ep : WireEndpoint rig)
  deriving BEq

def BundleAtom.endpoint : BundleAtom r → WireEndpoint r
  | .ttlOut ch => ch.endpoint
  | .rfChan ch => .generator ch.board ch.sbg
  | .servoOut ch => ch.endpoint
  | .dacOut ch => ch.endpoint
  | .readOnly ep => ep

def BundleAtom.endpointKey (atom : BundleAtom r) := atom.endpoint.key

def BundleAtom.endpoints : BundleAtom r → List (WireEndpoint r)
  | .rfChan ch => ch.endpoints
  | atom => [atom.endpoint]

structure RigSafetyMasks where
  pdmMuteMask : Word := 0x7777
  pdmMuteValue : Word := 0x1111
  ddsTxDisableMask : Word := 0x000F0000
  deriving DecidableEq

def RigSafetyMasks.forBoard (board : BoardId r)
    (atoms : List (BundleAtom r)) : RigSafetyMasks := Id.run do
  let mut masks : RigSafetyMasks := {}
  for atom in atoms do
    let .rfChan ch := atom | continue
    let p := ch.port
    if ch.board == board && ch.safety != .muteOnStop then
      masks := {
        pdmMuteMask := masks.pdmMuteMask &&& ~~~(Source.portMask p)
        pdmMuteValue := masks.pdmMuteValue &&& ~~~((1 : Word) <<< (4 * p.val))
        ddsTxDisableMask := masks.ddsTxDisableMask &&& ~~~((1 : Word) <<< (16 + p.val)) }
  return masks

def RigSafetyMasks.fromLeaves (atoms : List (BundleAtom r)) : List (BoardId r × RigSafetyMasks) :=
  (List.finRange r.boards.size).filterMap fun i => match r.boards[i].kind with
    | .rwg _ => some (i, forBoard i atoms)
    | _ => none

end CatSeq

namespace CatSeq
open RTMQ.IR RTMQ.Spec

structure DA8Out (r : Rig) where
  board : BoardId r
  lane : Fin 16
  installed : r.boards[board].kind = .flex Flex.installed
  deriving DecidableEq

end CatSeq
