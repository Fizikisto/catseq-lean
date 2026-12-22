import RTMQ.Spec.Boards.Rwg
import RTMQ.Profile.Units

namespace RTMQ.IR
open RTMQ.Spec

namespace RwgControl

abbrev freqBits := 32
abbrev ampBits := 20
abbrev clockUHz := Grid.perSecond * 1_000_000
def freqMultiplier (passFactor : Nat) := 2 ^ freqBits * passFactor

def scaleShift (s : Fin 8) := 2 * s.val + 5
def scaleFactor (s : Fin 8) := 2 ^ scaleShift s
abbrev scaleOffset := 20
abbrev scaleMax := 7
def scaleMask : Word := BitVec.ofNat 32 scaleMax <<< scaleOffset
def scaleBits (s : Fin 8) : Word := BitVec.ofNat 32 s.val <<< scaleOffset

/-- FTE / APE. Reload the base and all derivatives through the selected
    order, install the one-hot order, and ignore scale for static tones. -/
def control (order : Fin 4) (scale : Fin 8 := 0) : Word :=
  let reload := BitVec.ofNat 32 (2 ^ (order.val + 1) - 1) <<< 28
  let mode := (1 : Word) <<< 24 ||| ((1 : Word) <<< (24 + order.val))
  reload ||| mode ||| (if order == 0 then 0 else scaleBits scale)

theorem control_encoding : ∀ (order : Fin 4) (scale : Fin 8),
    control order scale = BitVec.ofNat 32
      (#[0x11000000, 0x33000000, 0x75000000, 0xf9000000][order.val] +
        if order == 0 then 0 else scale.val * 2^20) := by decide +kernel

end RwgControl

/-- FTE/APE [31:29] load derivatives 3..1. Bit 24 installs static order. -/
def stopDerivatives (ctrl : Word) (order : Nat) : Word :=
  if order == 0 then ctrl
  else ctrl ||| 0x01000000 ||| (BitVec.ofNat 32 (2^order - 1) <<< 29)

def derivativeOrder (ctrl : Word) : Nat :=
  if ctrl.getLsbD 27 then 3 else if ctrl.getLsbD 26 then 2 else if ctrl.getLsbD 25 then 1 else 0

def validControl (limit : Nat) (w : Word) :=
  let order := (w.extractLsb' 25 3).toNat
  [0,1,2,4].contains order && (if order == 4 then 3 else order) ≤ limit &&
    (w >>> (29 + limit)) == 0

end RTMQ.IR
