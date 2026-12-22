import RTMQ.Machine.CommitLog
import RTMQ.Replay.ImageReplay

namespace RTMQ.Lowering.ImageReplay
open RTMQ.Spec RTMQ.IR CommitLog Logged

def Earlier (xs : List ObsEvent) (t : Nat) : Prop :=
  ∀ e ∈ xs.head?, e.cycle < t

theorem Earlier.later {xs t u} (h : Earlier xs t) (le : t ≤ u) : Earlier xs u :=
  fun e he => Nat.lt_of_lt_of_le (h e he) le

class Observer (B : Type) [BoardIO B] [Logged B] where
  observe : Nat → CoreState → Instr → B → Except String (Array Event)
  quiet (t pre op x) : Earlier (log x) t → writesPdm pre op = false →
    observe t pre op x = .ok #[]

instance : Observer MasterState where
  observe t pre op := outputs t pre op .master
  quiet t pre op x past _ := by
    change Earlier x.trace t at past
    cases h : x.trace with
    | nil => simp [outputs,h]; rfl
    | cons e es =>
      have early := past e (by simp [h])
      simp [outputs,h,Nat.ne_of_lt early]; rfl

instance : Observer RspState where
  observe t pre op := outputs t pre op .rsp
  quiet t pre op x past _ := by
    change Earlier x.trace t at past
    cases h : x.trace with
    | nil => simp [outputs,h]; rfl
    | cons e es =>
      have early := past e (by simp [h])
      simp [outputs,h,Nat.ne_of_lt early]; rfl

instance {caps : RwgCaps} : Observer (RwgState caps) where
  observe t pre op := outputs t pre op (.rwg caps)
  quiet t pre op x past noPdm := by
    change Earlier x.trace t at past
    cases h : x.trace with
    | nil => simp [outputs,h,noPdm]; rfl
    | cons e es =>
      have early := past e (by simp [h])
      simp [outputs,h,noPdm,Nat.ne_of_lt early]; rfl

variable {B : Type} [BoardIO B] [Logged B] [Observer B]

abbrev Node (B : Type) := NodeState (CohExt B)

def bodyTrace : List Instr → Node B → Option (Node B × List Event)
  | [],s => some (s,[])
  | i::xs,s => do
    let t ← stepInstr s i
    let es ← (Observer.observe s.wallClock s.toCoreState i t.ext.board).toOption
    let (u,rest) ← bodyTrace xs t
    return (u,es.toList ++ rest)

/-- Observe exactly n successive hardware fetches. A held node cannot
advance until an explicit environment transition supplies the next state. -/
def fetchTrace (im : Array Word) : Nat → Node B → Option (Node B × List Event)
  | 0,s => some (s,[])
  | n+1,s => do
    let i ← im[s.pc]?.bind decode
    let t ← fetchStep im s
    let es ← (Observer.observe s.wallClock s.toCoreState i t.ext.board).toOption
    let (u,rest) ← fetchTrace im n t
    return (u,es.toList ++ rest)

variable {s t u : Node B} {i : Instr} {xs ys : List Instr} {es fs : List Event} {im : Array Word}

theorem body_cons {out : Array Event} (h : stepInstr s i = some t)
    (obs : Observer.observe s.wallClock s.toCoreState i t.ext.board = .ok out)
    (rest : bodyTrace xs t = some (u,es)) :
    bodyTrace (i::xs) s = some (u,out.toList ++ es) := by
  simp [bodyTrace,h,obs,Except.toOption,rest]

theorem body_inv (h : bodyTrace (i::xs) s = some (u,es)) :
    ∃ t out fs, stepInstr s i = some t ∧
      Observer.observe s.wallClock s.toCoreState i t.ext.board = .ok out ∧
      bodyTrace xs t = some (u,fs) ∧ es = out.toList ++ fs := by
  rw [bodyTrace] at h
  obtain ⟨t,step,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨out,obs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨z,fs⟩,rest,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine ⟨t,out,fs,step,?_,rest,rfl⟩
  cases he : Observer.observe s.wallClock s.toCoreState i t.ext.board <;>
    simp [he,Except.toOption] at obs
  rw [obs]

theorem body_append (a : bodyTrace xs s = some (t,es)) (b : bodyTrace ys t = some (u,fs)) :
    bodyTrace (xs++ys) s = some (u,es++fs) := by
  induction xs generalizing s es with
  | nil => cases a; exact b
  | cons i xs ih =>
    obtain ⟨v,out,ds,step,obs,rest,rfl⟩ := body_inv a
    rw [List.cons_append,List.append_assoc]
    exact body_cons step obs (ih rest)

theorem body_run (h : bodyTrace xs s = some (u,es)) : runBody s xs = some u := by
  induction xs generalizing s es with
  | nil => cases h; rfl
  | cons i xs ih =>
    obtain ⟨v,_,_,step,_,rest,_⟩ := body_inv h
    change ((stepInstr s i).bind (fun w => runBody w xs)) = _
    rw [step,Option.bind_some]
    exact ih rest

theorem body_fetch (code : EncodedAt im s.pc xs)
    (ok : ∀ j ∈ xs, j.pcIndependent = true) (bound : s.pc + xs.length ≤ ichCapacity)
    (h : bodyTrace xs s = some (u,es)) : fetchTrace im xs.length s = some (u,es) := by
  induction xs generalizing s es with
  | nil => exact h
  | cons i xs ih =>
    obtain ⟨v,out,ds,step,obs,rest,rfl⟩ := body_inv h
    have hp := (body_step_pc s v i (ok i (by simp)) step).1
    have word := code 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at word
    simp only [List.length_cons] at bound ⊢
    have fetch : fetchStep im s = some v := by
      simpa [fetchStep, show s.pc < ichCapacity by omega, guard, word, decode_encode] using step
    have more : EncodedAt im v.pc xs := by
      intro j hj
      have hc := code (j+1) (by simp [hj])
      change im[s.pc+(j+1)]? = some (encode xs[j]) at hc
      simpa [hp,Nat.add_assoc,Nat.add_comm 1 j] using hc
    have next := ih more (fun j hj => ok j (by simp [hj])) (by omega) rest
    simp [fetchTrace,word,decode_encode,fetch,obs,next,Except.toOption]

def NoPdm (xs : List Instr) := ∀ i ∈ xs, ∀ pre, writesPdm pre i = false

/-- No omitted intermediate observations. The log cannot shrink, and
the sole unlogged output (PDM) is excluded syntactically for this block. -/
theorem body_quiet (run : runBody s xs = some u) (logEq : entries u = entries s)
    (early : Earlier (entries s) s.wallClock) (clean : NoPdm xs) :
    bodyTrace xs s = some (u,[]) := by
  induction xs generalizing s with
  | nil => cases run; rfl
  | cons i xs ih =>
    change ((stepInstr s i).bind (fun w => runBody w xs)) = _ at run
    obtain ⟨v,step,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨lt,one⟩ := step_log step
    have tail := (body_log rest).2
    have eq : entries s = entries v := by
      rw [logEq] at tail
      rcases one with one|one
      · exact one
      rcases tail with tail|tail
      · exact tail.symm
      exact False.elim (Nat.lt_asymm one tail)
    rw [eq] at early logEq
    have obs := Observer.quiet _ s.toCoreState i v.ext.board early (clean i (by simp) _)
    exact body_cons step obs (ih rest logEq (early.later (Nat.le_of_lt lt))
      (fun j hj => clean j (by simp [hj])))

theorem fetch_append {m n : Nat} (a : fetchTrace im m s = some (t,es))
    (b : fetchTrace im n t = some (u,fs)) :
    fetchTrace im (m+n) s = some (u,es++fs) := by
  induction m generalizing s es with
  | zero => cases a; simpa using b
  | succ m ih =>
    rw [fetchTrace] at a
    obtain ⟨i,op,a⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨v,step,a⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨out,obs,a⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨⟨z,ds⟩,rest,a⟩ := Option.bind_eq_some_iff.mp a
    cases a
    rw [Nat.succ_add,fetchTrace]
    simp [op,step,obs,ih rest]

end RTMQ.Lowering.ImageReplay
