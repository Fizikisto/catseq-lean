import RTMQ.Dialect.Board.RwgControl
import Std.Data.TreeMap

namespace RTMQ.IR
open RTMQ.Spec

structure ToneSpec where
  pof : BitVec 20 := 0
  (fte ape : Word := RwgControl.control 0)
  (ft0 ft1 ft2 ft3 : Word := 0)
  (ap0 ap1 ap2 ap3 : BitVec RwgControl.ampBits := 0)
  deriving DecidableEq

def ToneSpec.loadedSubfiles (s : ToneSpec) : Nat :=
  (s.fte.extractLsb' 28 4).cpop.toNat + (s.ape.extractLsb' 28 4).cpop.toNat + (s.fte.getLsbD 4).toNat

def ToneSpec.rows (s : ToneSpec) : Vector Word 11 :=
  #v[s.pof.zeroExtend 32,s.fte,s.ft0,s.ft1,s.ft2,s.ft3,s.ape,
     s.ap0.zeroExtend 32,s.ap1.zeroExtend 32,s.ap2.zeroExtend 32,s.ap3.zeroExtend 32]

/-- Knowledge is about the staging bank before capture. Unknown initial
    contents cannot be inferred from the logical output mode. -/
abbrev KnownRows := Vector (Option Word) 11

def dirtyRow (known : KnownRows) (target : Vector Word 11) (i : Fin 11) :=
  known[i] != some target[i]

/-- Every skipped row already has exactly the value sampled by PAR_UPD. -/
theorem sparse_capture (known : KnownRows) (actual target : Vector Word 11)
    (valid : ∀ i : Fin 11, ∀ v, known[i] = some v → actual[i] = v) :
    Vector.ofFn (fun i : Fin 11 => if dirtyRow known target i then target[i] else actual[i]) = target := by
  apply Vector.ext
  intro n hn
  let i : Fin 11 := ⟨n, hn⟩
  simp only [Vector.getElem_ofFn]
  split
  · rfl
  · rename_i clean
    exact valid i target[i] (by simpa [dirtyRow, i] using clean)

def ToneSpec.rowWritable (caps : RwgCaps) (i : Fin 11) :=
  i.val ≤ 1 || i.val == 6 || (2 ≤ i.val && i.val ≤ 2+caps.maxRampOrder.val) ||
    (7 ≤ i.val && i.val ≤ 7+caps.maxRampOrder.val)

/-- Project the exact 11-word slice that L0 samples, including rows outside
    the ramp-order cap (these retain their physical input value). -/
def captureTarget (caps : RwgCaps) (actual target : Vector Word 11) : Vector Word 11 :=
  Vector.ofFn fun i => if ToneSpec.rowWritable caps i then target[i] else actual[i]

theorem sparse_port_capture (caps : RwgCaps) (banks : Fin 128 → KnownRows)
    (physical target : Fin 128 → Vector Word 11)
    (valid : ∀ (lane : Fin 128) (i : Fin 11) (v : Word), (banks lane)[i] = some v → (physical lane)[i] = v) :
    ∀ lane, Vector.ofFn (fun i : Fin 11 =>
      if ToneSpec.rowWritable caps i && dirtyRow (banks lane) (target lane) i then
        (target lane)[i] else (physical lane)[i]) =
        captureTarget caps (physical lane) (target lane) := by
  intro lane
  apply Vector.ext
  intro i hi
  simp only [captureTarget,Vector.getElem_ofFn]
  by_cases enabled : ToneSpec.rowWritable caps ⟨i,hi⟩
  · simp only [enabled, Bool.true_and,ite_true]
    split
    · rfl
    · rename_i clean
      exact valid lane ⟨i,hi⟩ _ (by simpa [dirtyRow] using clean)
  · simp [enabled]

theorem capture_on_commit (s : CoreState) (e out : RwgState caps) (mask value : Word)
    (lane : Fin 128) (enabled : lane.val % 32 < caps.tonesPerPort)
    (port : value.getLsbD (4*(lane.val/32)) = true) (upd : value &&& 0x1111 ≠ 0)
    (run : BoardIO.put s e sbgAddr mask value = some out) :
    out.captured[lane] = some (Vector.ofFn fun row => e.tones[row][lane]) := by
  simp [BoardIO.put,Option.bind_eq_some_iff,guard] at run
  obtain ⟨_,_,_,_,tr,_,rfl⟩ := run
  change value &&& 4369#32 ≠ 0#32 at upd
  simp [upd,enabled,port]

/-- Composing the sparse row invariant with the frozen port sampler covers every
    implemented lane, including inactive high-order coefficients. -/
theorem sparse_capture_sound (s : CoreState) (staged out : RwgState caps)
    (mask value : Word) (known : Fin 128 → KnownRows) (prior target : Fin 128 → Vector Word 11)
    (valid : ∀ (lane : Fin 128) (i : Fin 11) v, (known lane)[i] = some v → (prior lane)[i] = v)
    (writes : ∀ (lane : Fin 128) (i : Fin 11), staged.tones[i][lane] =
      if ToneSpec.rowWritable caps i && dirtyRow (known lane) (target lane) i then
        (target lane)[i] else (prior lane)[i])
    (run : BoardIO.put s staged sbgAddr mask value = some out)
    (upd : value &&& 0x1111 ≠ 0) (lane : Fin 128)
    (enabled : lane.val % 32 < caps.tonesPerPort) (port : value.getLsbD (4*(lane.val/32))) :
    out.captured[lane] = some (captureTarget caps (prior lane) (target lane)) := by
  rw [capture_on_commit s staged out mask value lane enabled port upd run]
  apply congrArg some
  simp only [writes]
  exact sparse_port_capture caps known prior target valid lane

abbrev StagingBank := Std.TreeMap Nat KnownRows

def StagingBank.known (bank : StagingBank) (idx : Fin 128) :=
  bank[idx.val]?.getD (.replicate 11 none)

def StagingBank.record (bank : StagingBank) (idx : Fin 128) (caps : RwgCaps) (t : ToneSpec) :=
  bank.insert idx.val (Vector.ofFn fun i =>
    if ToneSpec.rowWritable caps i then some t.rows[i] else (bank.known idx)[i])

/-- After a dynamic write the modified physical rows lose their known value.
    Preserve unaffected rows on the same generator. -/
def StagingBank.forget (bank : StagingBank) (idx : Fin 128) (addrs : List CsrAddr) : StagingBank :=
  bank.insert idx.val (addrs.foldl (fun rows a => rows.set! (a.toNat-pofAddr.toNat) none) (bank.known idx))

def constTone (freq : Word) (amp phase : BitVec 20) : ToneSpec :=
  { ft0 := freq, ap0 := amp, pof := phase }

def linearRamp (f0 f1 : Word) (a0 a1 phase : BitVec 20) : ToneSpec :=
  { (constTone f0 a0 phase) with ft1 := f1, ap1 := a1, fte := RwgControl.control 1, ape := RwgControl.control 1 }

def cubicRamp (f0 f1 f2 f3 : Word) (a0 a1 a2 a3 phase : BitVec 20) : ToneSpec :=
  { (linearRamp f0 f1 a0 a1 phase) with
    ft2 := f2, ft3 := f3, ap2 := a2, ap3 := a3,
    fte := RwgControl.control 3, ape := RwgControl.control 3 }

def ToneSpec.fitsCaps (s : ToneSpec) (caps : RwgCaps) : Bool :=
  let n := caps.maxRampOrder.val
  validControl n s.fte && validControl n s.ape &&
    (n ≥ 1 || (s.ft1 == 0 && s.ap1 == 0)) && (n ≥ 2 || (s.ft2 == 0 && s.ap2 == 0)) &&
    (n ≥ 3 || (s.ft3 == 0 && s.ap3 == 0))

inductive RwgOp
  | rwgStage (sbg : Fin 128) (spec : ToneSpec)
  | rwgCommit (ports rst markMask markVal : BitVec 4)
  | pdmWrite (value : Word) | ttlWrite (mask value : BitVec 4) | ttlRead

end RTMQ.IR
