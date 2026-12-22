import RTMQ.Machine.Words
import RTMQ.Spec.Boards.Rwg

/-! Raw word serialization and integrity checks shared by the calibrated
probe fixtures and the RTMQ exporter. This belongs to the pipeline library. -/
namespace CatSeq.Artifact
open RTMQ.Spec

def wordsBE (words : Array Word) : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity (words.size * 4)
  for w in words do
    for shift in [24, 16, 8, 0] do
      bytes := bytes.push ((w >>> shift).toNat.toUInt8)
  return bytes

-- FIPS 180-4, sections 4.1.2, 4.2.2, 5.1.1 and 6.2.
private def roundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def ror (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def sha256Hex (words : Array Word) : String := Id.run do
  let length := 32 * words.size
  let padded := (words.map (·.toNat.toUInt32)).push 0x80000000 ++
    Array.replicate ((29 - words.size % 16) % 16) 0 ++
    #[(length / 2 ^ 32).toUInt32, length.toUInt32]
  let mut hash : Array UInt32 :=
    #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
      0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for block in [:padded.size / 16] do
    let mut schedule := padded.extract (block * 16) (block * 16 + 16)
    for i in [16:64] do
      let x := schedule[i - 15]!
      let y := schedule[i - 2]!
      let s0 := ror x 7 ^^^ ror x 18 ^^^ (x >>> 3)
      let s1 := ror y 17 ^^^ ror y 19 ^^^ (y >>> 10)
      schedule := schedule.push (schedule[i - 16]! + s0 + schedule[i - 7]! + s1)
    let mut work := hash
    for i in [:64] do
      let a := work[0]!
      let b := work[1]!
      let c := work[2]!
      let e := work[4]!
      let f := work[5]!
      let g := work[6]!
      let big1 := ror e 6 ^^^ ror e 11 ^^^ ror e 25
      let choose := (e &&& f) ^^^ (~~~e &&& g)
      let t1 := work[7]! + big1 + choose + roundConstants[i]! + schedule[i]!
      let big0 := ror a 2 ^^^ ror a 13 ^^^ ror a 22
      let majority := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      work := #[t1 + big0 + majority, a, b, c, work[3]! + t1, e, f, g]
    hash := hash.mapIdx fun i w => w + work[i]!
  let digits := "0123456789abcdef".toList.toArray
  return String.ofList <| hash.toList.flatMap fun w =>
    [28, 24, 20, 16, 12, 8, 4, 0].map fun n => digits[((w >>> n.toUInt32) &&& 15).toNat]!

/-- Check immediate tone writes after placement and linking, on the words being exported. -/
def checkRwgToneWords (image : Array Word) : Except String Unit := do
  let mut prev := none
  for pc in [:image.size] do
    let instr := decode image[pc]!
    if let some (.clo addr _ _) := instr then
      if pofAddr ≤ addr && addr ≤ ap3Addr then
        let paired := match prev with
          | some (.chi hiAddr _) => hiAddr == addr
          | some (.sfs selector (.direct _)) =>
            selector == fteAddr && (addr == pofAddr || addr == ap0Addr)
          | _ => false
        unless paired do throw s!"unpaired RWG tone CLO at PC {pc}, CSR {addr.toNat}"
    prev := instr

end CatSeq.Artifact
