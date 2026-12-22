import RTMQ.Dialect.Schedule.RigidIsland

namespace RTMQ.Fragment
open RTMQ.Spec RTMQ.IR

/-- Device facts at a cut. Event histories are observations of an interval.
    This first representation tracks the entire output of a touched board. -/
structure Outputs where
  latch : Word
  marks : Word
  dac : Vector Word 2
  rf : Option ToneObservation
  deriving DecidableEq

def outputs (k : BoardKind) (b : k.State) : Outputs :=
  let s := (observeIsland k b).snapshot
  ⟨s.latch,s.marks,s.dac,s.rf⟩

/-- None carries no information. An unknown predecessor can only satisfy
    an unconstrained requirement. -/
abbrev Facts (r : Rig) := BoardId r → Option Outputs

variable {r : Rig}

def Entails (have_ need : Facts r) : Prop :=
  ∀ i, need i = none ∨ have_ i = need i

instance (a b : Facts r) : Decidable (Entails a b) := by unfold Entails; infer_instance

theorem Entails.refl (a : Facts r) : Entails a a := fun _ => .inr rfl

theorem Entails.trans {a b c : Facts r} (ab : Entails a b) (bc : Entails b c) :
    Entails a c := by
  intro i
  rcases bc i with h | h
  · exact .inl h
  · rw [← h]
    exact ab i

theorem unknown_insufficient {a b : Facts r} (i : BoardId r) (h : a i = none)
    (need : b i = some v) : ¬ Entails a b := by
  intro good
  have := good i
  simp [h,need] at this

inductive Effect where
  | preserve
  | write (value : Outputs)
  | forget

def Effect.apply (e : Effect) (prior : Option Outputs) : Option Outputs :=
  match e with
  | .preserve => prior
  | .write v => some v
  | .forget => none

structure StateContract (r : Rig) where
  requires : Facts r
  effect : BoardId r → Effect

namespace StateContract

def post (c : StateContract r) (s : Facts r) : Facts r :=
  fun i => (c.effect i).apply (s i)

def apply (c : StateContract r) (s : Facts r) : Except String (Facts r) := do
  if Entails s c.requires then return c.post s
  throw "fragment entry facts are missing or conflicting"

theorem accepted {c : StateContract r} {s t : Facts r} (h : c.apply s = .ok t) :
    Entails s c.requires ∧ t = c.post s := by
  unfold apply at h
  split at h <;> simp_all
  exact (Except.ok.inj h).symm

theorem frame {c : StateContract r} {s t : Facts r} (h : c.apply s = .ok t)
    (i : BoardId r) (unchanged : c.effect i = .preserve) : t i = s i := by
  rw [(accepted h).2]
  simp [post,unchanged,Effect.apply]

theorem monotone {s t : Facts r} (c : StateContract r) (more : Entails s t) :
    Entails (c.post s) (c.post t) := by
  intro i
  unfold post
  cases c.effect i <;> first | exact more i | exact .inr rfl

end StateContract
end RTMQ.Fragment
