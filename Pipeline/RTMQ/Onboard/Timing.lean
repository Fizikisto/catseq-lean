import Conversion.CatSeqToScheduling.Bounds
import RTMQ.Conversion.ScheduleToMachine.Wait

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template RTMQ.Spec RTMQ.Lowering

variable {s : Schema}

/-- False selects ADD, true selects SUB. Normalize before expanding, so
    cancelled columns cost neither a register nor an instruction. -/
abbrev Term (s : Schema) := s.Index × Bool

def terms (d : Time s) : List (Term s) :=
  (List.finRange s.fields.length).flatMap fun i =>
    List.replicate d.ticks.coeff[i].natAbs (i,decide (d.ticks.coeff[i] < 0))

def op (neg : Bool) : AluOp := if neg then .sub else .add

def calculate (b : Binding s) (word : Word) (xs : List (Term s)) : Word :=
  xs.foldl (fun v (i,neg) => aluValue (op neg) v (BitVec.ofInt 32 b.values[i].scalar)) word

private def value (b : Binding s) (t : Term s) :=
  if t.2 then -b.values[t.1].scalar else b.values[t.1].scalar

private theorem sum_terms (d : Time s) (b : Binding s) :
    d.ticks.bias + ((terms d).map (value b)).sum = (d.eval b).cycles := by
  unfold terms
  rw [show (d.eval b).cycles = d.ticks.eval (fun i => b.values[i].scalar) from rfl,
    Affine.eval_list]
  congr 1
  induction List.finRange s.fields.length with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,
      List.sum_replicate_int,List.map_cons,List.sum_cons,ih,value,decide_eq_true_eq]
    split
    · rw [show (d.ticks.coeff[i].natAbs : Int) = -d.ticks.coeff[i] by omega,
        Int.neg_mul_neg]
    · rw [show (d.ticks.coeff[i].natAbs : Int) = d.ticks.coeff[i] by omega]

private theorem calculate_sum (b : Binding s) (xs : List (Term s)) (acc : Int) :
    calculate b (BitVec.ofInt 32 acc) xs = BitVec.ofInt 32 (acc + (xs.map (value b)).sum) := by
  induction xs generalizing acc with
  | nil => simp [calculate]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,← Int.add_assoc,← ih]
    obtain ⟨i,neg⟩ := x
    cases neg <;> simp [calculate,op,aluValue,value,BitVec.ofInt_add,BitVec.ofInt_neg,
      BitVec.sub_eq_add_neg]

structure Timer (s : Schema) where
  delay : Time s
  fits : delay.bounds.fits ⟨Gap.Load.prepared.minDelay,Gap.Load.prepared.maxDelay⟩

def timer (d : Time s) : Except String (Timer s) := do
  if h : d.bounds.fits ⟨Gap.Load.prepared.minDelay,Gap.Load.prepared.maxDelay⟩ then
    unless d.ticks.coeff.toList.all (fun c => c.natAbs ≤ 16) do
      throw "timer scale exceeds 16 additions per column"
    return ⟨d,h⟩
  else throw s!"TIM residual [{d.lower.cycles},{d.upper.cycles}] outside [10,4294967295]"

def Timer.result (t : Timer s) (b : Binding s) :=
  BitVec.ofInt 32 (t.delay.eval b).cycles

theorem Timer.arithmetic_agrees (t : Timer s) (b : Binding s) :
    calculate b (BitVec.ofInt 32 t.delay.ticks.bias) (terms t.delay) = t.result b := by
  rw [calculate_sum,sum_terms]
  rfl

/-- Modular intermediate values are allowed. The final word is exact. -/
theorem Timer.exact (t : Timer s) (b : Binding s) :
    (t.result b).toNat ≥ timMinLoad ∧ ((t.result b).toNat : Int) = (t.delay.eval b).cycles := by
  have ⟨lo,hi⟩ := Scheduling.Bounds.fits_sound t.fits b
  change (timMinLoad : Int) ≤ (t.delay.eval b).cycles at lo
  change (t.delay.eval b).cycles ≤ ((2^32-1 : Nat) : Int) at hi
  unfold result
  rw [BitVec.toNat_ofInt,show ((2^32 : Nat) : Int) = 2^32 from rfl,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem resume_at_fetch [BoardIO B] (a f : Time s) (b : Binding s) (t : Timer s)
    (residual : t.delay = f - a) (u : NodeState (CohExt B)) (r : Reg)
    (origin : Int) (atArm : (u.wallClock : Int) = origin + (a.eval b).cycles)
    (ready : IssueReady u) (room : u.pc+1 < ichCapacity) (idle : u.ext.deadline = none)
    (clear : u.pendingResume = false)
    (read : readTcs u.toCoreState r = some (t.result b)) :
    ∃ v, waitView v = waitView u ∧ v.resumeMisaligned = false ∧ v.pendingResume = false ∧
      v.rsm = 4 ∧ v.chiStaged = none ∧ runBody u [timerLoadReg r,timerHold] = some v ∧
      v.pc = u.pc+2 ∧ v.holdAt = none ∧ (v.wallClock : Int) = origin + (f.eval b).cycles ∧
      v.fetchAt = v.wallClock ∧ v.ext.deadline = none := by
  obtain ⟨bound,eq⟩ := t.exact b
  obtain ⟨v,view,run,pc,hold,clock,fetch,idle',h⟩ := register_timer_sound u r _ ready room idle clear read bound
  rw [residual,Time.eval_sub] at eq
  change _ = (f.eval b).cycles - (a.eval b).cycles at eq
  exact ⟨v,view,h.1,h.2.1,h.2.2.1,h.2.2.2,run,pc,hold,by omega,fetch,idle'⟩

end Pipeline.RTMQ.Onboard
