import RTMQ.Conversion.BoardToSchedule.RwgCommit
import RTMQ.Conversion.BoardToSchedule.RspProgress
import RTMQ.Analysis.FetchTrace

namespace RTMQ.Lowering.ImageReplay
open RTMQ.Spec RTMQ.IR

variable {caps : RwgCaps}

theorem dac (x : RspState) (t : Nat) (i : Fin 6) (v : BitVec 20) (pre op) :
    outputs t pre op .rsp (Rsp.dac x t i v) = .ok #[⟨t,.dac i.val (v.zeroExtend 32)⟩] := by
  unfold Rsp.dac; split <;> simp [outputs] <;> rfl

theorem latch (x : RspState) (t : Nat) (i : Fin 2) (a : ServoAnchor) (pre op) :
    let out := Rsp.latch x t i a
    outputs t pre op .rsp out = .ok #[⟨t,match a with
      | .route _ => .route i.val a.value out.lanes
      | _ => .gate i.val a.value out.lanes⟩] := by
  cases a <;> simp [outputs,Rsp.latch,ServoAnchor.addr] <;> rfl

theorem flags (x : RspState) (t : Nat) (adc : Bool) (v : Word) (pre op) :
    outputs t pre op .rsp (Rsp.flags x t adc v) = .ok #[⟨t,if adc then
      .extAdc (v &&& 0xfff00003) else .extDds (v &&& 0x3fffffff)⟩] := by
  cases adc <;> simp [outputs,Rsp.flags] <;> rfl

theorem pdm (x : RwgState caps) (t : Nat) (pre : CoreState) (op : Instr)
    (write : writesPdm pre op) :
    outputs t pre op (.rwg caps) x = .ok #[⟨t,.pdm x.pdm⟩] := by
  simp [outputs,write]; rfl

private theorem traverse {α β : Type} (xs : List α) (acc : Array β)
    (f : α → Array β → Except String (ForInStep (Array β))) (want : α → Option β)
    (step : ∀ x ∈ xs, ∀ a, f x a = .ok (.yield (match want x with
      | some y => a.push y
      | none => a))) :
    forIn xs acc f = .ok (acc ++ (xs.filterMap want).toArray) := by
  induction xs generalizing acc with
  | nil => simp; rfl
  | cons x xs ih =>
    have h := step x (by simp) acc
    have t := ih (step := fun y hy => step y (List.mem_cons_of_mem _ hy))
    rw [List.forIn_cons,h]
    cases e : want x with
    | none => simpa [e,bind,Except.bind] using t acc
    | some y => simpa [e,bind,Except.bind] using t (acc.push y)

def lanes (caps : RwgCaps) (tones : ToneTable) (p : Fin 4) : Array (Vector Word 11) :=
  ((List.range (min caps.tonesPerPort 32)).map fun n =>
    Rwg.slice tones ⟨32*p.val+n % 32,by omega⟩).toArray

private theorem lanes_run (x : RwgState caps) (t : Nat) (ports rst m v : BitVec 4) (p : Fin 4)
    (marked : ports.getLsbD p.val) :
    (forIn (m := Except String) [:min caps.tonesPerPort 32] #[] fun n a =>
      match (Rwg.sample x t ports rst m v).captured[32*p.val+n]? with
      | some (some words) => pure (ForInStep.yield (a.push words))
      | _ => do throw "missing captured bank"; pure (ForInStep.yield a)) =
      Except.ok (lanes caps x.tones p) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  simp only [Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,← List.range_eq_range']
  let lane := fun n : Nat => Rwg.slice x.tones ⟨32*p.val+n % 32,by omega⟩
  have hit (n : Nat) (hn : n ∈ List.range (min caps.tonesPerPort 32)) :
      (Rwg.sample x t ports rst m v).captured[32*p.val+n]? = some (some (lane n)) := by
    have lt := List.mem_range.mp hn
    have bound : 32*p.val+n < 128 := by omega
    have en : n < caps.tonesPerPort := by omega
    have band : (32*p.val+n)/32 = p.val := by omega
    simp [Rwg.sample,Vector.getElem?_eq_getElem bound,en,band,marked,lane,
      Nat.mod_eq_of_lt (show n < 32 by omega)]
  rw [traverse (want := fun n => some (lane n))]
  · simp [lanes,lane]
  · intro n hn a
    rw [hit n hn]
    rfl

def capture (caps : RwgCaps) (tones : ToneTable) (t : Nat) (ports : BitVec 4) (p : Fin 4) :
    Option Event :=
  if ports.getLsbD p.val then some ⟨t,.capture p (lanes caps tones p)⟩ else none

def captures (caps : RwgCaps) (tones : ToneTable) (t : Nat) (ports : BitVec 4) (ctrl : Word) :=
  (⟨t,.strobe ctrl⟩ : Event) :: (List.finRange 4).filterMap (capture caps tones t ports)

/-- Every strobe yields its control word followed by all and only its updated
ports in physical order, with every implemented lane sampled at commit. -/
theorem strobe (x : RwgState caps) (t : Nat) (pre : CoreState) (op : Instr)
    (skip : writesPdm pre op = false) (ports rst m v : BitVec 4) (small : x.marks &&& 15 = x.marks) :
    let ctrl := masked (x.marks <<< 16) (sbgBits ports rst m) (sbgBits ports rst v)
    outputs t pre op (.rwg caps) (Rwg.sample x t ports rst m v) =
      .ok (captures caps x.tones t ports ctrl).toArray := by
  intro ctrl
  have head : (Rwg.sample x t ports rst m v).trace =
      ⟨t,sbgAddr,sbgBits ports rst m,ctrl,none⟩ :: x.trace := rfl
  have ne : (sbgAddr == ttlAddr) = false := by decide
  simp only [outputs,skip,Bool.false_eq_true,↓reduceIte,head,bne_self_eq_false,ne]
  rw [traverse (want := capture caps x.tones t ports)]
  · simp [captures,bind,Except.bind]; rfl
  intro p _ a
  have bit : ctrl.getLsbD (4*p.val) = ports.getLsbD p.val :=
    ((Rwg.strobe_bits x.marks small ports rst m v).2.2.2 p).1
  rw [bit,capture]
  cases on : ports.getLsbD p.val with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    erw [lanes_run x t ports rst m v p on]
    rfl

end RTMQ.Lowering.ImageReplay
