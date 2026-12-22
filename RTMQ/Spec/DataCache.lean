import RTMQ.Spec.HwProfile
import Std.Data.TreeMap.Basic

namespace RTMQ.Spec

/-- StdCohNode §§DCF, DCA, DCD. Capacity and counter width are independent. -/
structure CacheProfile where
  bytes : Nat
  countBits : Nat

def masterCache : CacheProfile := ⟨2^20,20⟩
def rspCache : CacheProfile := ⟨2^19,20⟩
def flexCache : CacheProfile := ⟨2^17,17⟩

structure DataCache where
  words : Std.TreeMap Nat Word := {}
  flags : Word := 0
  base : Nat := 0
  armed : Option Nat := none

namespace DataCache

def word (d : DataCache) (index : Nat) := d.words.getD index 0

def width (d : DataCache) : Nat :=
  match d.flags.toNat / 2^30 with
  | 0 => 4
  | 1 => 1
  | _ => 2

def count (d : DataCache) := d.flags.toNat % 2^29

/-- The model excludes stream and reserved modes. Selecting a mode
requires a fresh address before accessing DCD. -/
def configure (d : DataCache) (p : CacheProfile) (value : Word) : Option DataCache := do
  guard (0 < p.bytes && !value.getLsbD 29 && value.toNat / 2^30 < 3 &&
    value.toNat % 2^29 < 2^p.countBits)
  return {d with flags := value, armed := none}

def select (d : DataCache) (p : CacheProfile) (tick : Nat) (addr : Word) : Option DataCache := do
  guard (addr.toNat + max 1 d.count * d.width ≤ p.bytes)
  return {d with base := addr.toNat, armed := some tick}

/-- The examples specify N consecutive transfers. Expose the address
after N increments only after that interval. No wrapping is modeled. -/
def finalAddress (d : DataCache) (tick : Nat) : Option Word := do
  let start ← d.armed
  guard (start + d.count ≤ tick)
  return BitVec.ofNat 32 (d.base + d.count * d.width)

/-- The issue clock selects the address. A skipped cycle skips an element.
The supported auto mode ends after the documented transfer count. -/
def address (d : DataCache) (tick gap : Nat) : Option Nat := do
  let start ← d.armed
  let first := start + 1 + gap
  guard (first ≤ tick && d.base % d.width == 0)
  if d.count == 0 then return d.base
  guard (tick - first < d.count)
  return d.base + (tick - first) * d.width

def mask (d : DataCache) := BitVec.ofNat 32 (2^(8*d.width)-1)

def read (d : DataCache) (tick : Nat) : Option Word := do
  let a ← d.address tick dcaReadGap
  return (d.word (a/4) >>> (8*(a%4))) &&& d.mask

def write (d : DataCache) (tick : Nat) (value : Word) : Option DataCache := do
  let a ← d.address tick 0
  let shift := 8*(a%4)
  let old := d.word (a/4)
  let next := (old &&& ~~~(d.mask <<< shift)) ||| ((value &&& d.mask) <<< shift)
  return {d with words := d.words.insert (a/4) next}

end DataCache
end RTMQ.Spec
