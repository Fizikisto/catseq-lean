import Tests.ServiceImport
import Pipeline.RTMQ.Observation.Flex
import RTMQ.Peripheral.Flex.Selection

namespace Tests.ServiceLink
open CatSeq DeploymentPlan RTMQ RTMQ.IR RTMQ.Spec RTMQ.Lowering Deployment

open Observation Assembly.ClockData Assembly.FlexSelect

def rx := library.channel.receiver
def fw := rx.entry.image.words
def cold : NodeState Spec.Flex.Ext := Tests.Flex.entry

def bundle := obj.bind []
def images := bundle.toOption.get (by decide +kernel)

/-- Exact images after binding, not just an identifier match. -/
theorem installed : images.primary = [(0,obj.primary.primary)] ∧
    images.channels.map (fun c => (c.receiver.entry.board,c.receiver.entry.image.words,c.receiver.armedPc)) =
      [(2,fw,20)] := by decide +kernel

structure Slot where
  board : Nat
  start : Nat
  target : Nat
  release : Nat
  origin : Nat
  rearm : Nat
  opcode : Nat
  duration : Nat
  calibration : Calibration
  deriving DecidableEq

def slot (x : Transmission rack) : Slot :=
  ⟨x.channel.receiver.entry.board.val,x.start,x.target,x.release,x.window.origin,
    x.service.ready,x.code.val,x.service.call.duration,x.channel.calibration⟩

def schedule : List Slot :=
  [⟨2,3637,5000,5832,1363,2159,0,750,Placement.bounds⟩,
   ⟨2,9387,10750,11582,1363,2159,0,750,Placement.bounds⟩]

theorem slots : obj.finalEpoch.map (fun e => e.frames.map slot) = some schedule := by decide +kernel

variable {S : Type}

/-- A proposition over one fixed execution, including intermediate observations.
No enumeration of inputs and no production acceptance procedure. -/
def During (step : S → Option S) (p q : S → Prop) : Nat → S → Prop
  | 0,s => p s ∧ q s
  | n+1,s => p s ∧ ((step s).elim False (During step p q n))

instance decDuring (f : S → Option S) (p q : S → Prop)
    [∀ s, Decidable (p s)] [∀ s, Decidable (q s)] (n : Nat) (s : S) :
    Decidable (During f p q n s) :=
  match n with
  | 0 => inferInstanceAs (Decidable (p s ∧ q s))
  | n+1 => @instDecidableAnd (p s) _ _ (match f s with
    | none => isFalse id
    | some u => decDuring f p q n u)

theorem During.atStep {f : S → Option S} {p q : S → Prop} {n : Nat} {s : S} (h : During f p q n s)
    (j : Nat) (hj : j ≤ n) : ∃ u, Iter f j s = some u ∧ p u ∧ (j = n → q u) := by
  induction n generalizing s j with
  | zero =>
    have : j = 0 := by omega
    subst j
    rw [During] at h
    exact ⟨s,rfl,h.1,fun _ => h.2⟩
  | succ n ih =>
    rw [During] at h
    cases j with
    | zero => exact ⟨s,rfl,h.1,by simp⟩
    | succ j =>
      cases e : f s with
      | none => simp [e] at h
      | some u =>
        simp [e] at h
        rw [Iter,e,Option.bind_some,Nat.succ.injEq]
        exact ih h.2 j (by omega)
def base := Iter (Spec.Flex.fetch fw) 20 cold
def armed := base.get (by decide +kernel)
def data (b : Nat) (j : Nat) : Nat := if b.testBit (9-j) then 512 else 0
def pulse (start : Nat) (b : Nat) (j : Nat) : List (Nat × Nat × Nat) :=
  let t := start+128*j
  let x := data b j
  [(t,512,x),(t+32,256,x+256),(t+96,256,x)]
def signal (start : Nat) (b : Nat) := (List.range 10).flatMap (pulse start b)
/-- Machine cycles have a two-tick launch offset. Each frame emits
ten MSB-first data/clock triplets at the two scheduled starts. -/
def wireTrace := signal 3639 (encodeFrame 0) ++ signal 9389 (encodeFrame 0)
def caller := obj.primary.primary
def pins (s : NodeState MasterExt) :=
  s.ext.board.trace.reverse.map fun e => (e.cycle,e.mask.toNat,e.value.toNat)

def reset : NodeState MasterExt := {ext.board := {}}
abbrev safe (s : NodeState MasterExt) := (pins s).isPrefixOf wireTrace = true
abbrev endMaster (s : NodeState MasterExt) :=
  s.pc = 247 ∧ s.wallClock = 16504 ∧ s.holdAt = some 16505 ∧ s.rsm = 0 ∧ pins s = wireTrace

theorem master : During (fetchStep caller) safe endMaster 247 reset := by decide +kernel

def levels (xs : List (Nat × Nat × Nat)) (t : Nat) : Word := xs.foldl
  (fun w (a,_,v) => if a ≤ t then BitVec.ofNat 32 (v / 256) else w) 0

def connect (inputs : Nat → Word) := {armed with ext.node.board.gpio.extTtlIn := inputs}

def shown (s : Receiver.State) := dacProjection (r := rack) 2 s.ext.node.board.trace.toList
def a : DacWrite rack := ⟨2,0,5000+2+2+750,123⟩
def b : DacWrite rack := ⟨2,0,10750+2+2+750,123⟩
abbrev good (x : Receiver.State) := shown x = some [] ∨ shown x = some [a]
abbrev later (x : Receiver.State) := shown x = some [a] ∨ shown x = some [a,b]

abbrev ready (s : Receiver.State) (t : Nat) (xs : List (DacWrite rack)) :=
  s.pc = 20 ∧ s.lastIchPc < Spec.Flex.ichLimit ∧ s.wallClock = t ∧ s.holdAt = some (t+1) ∧
  s.rsm = 128 ∧ s.resumeMisaligned = false ∧ s.pendingResume = false ∧ s.stk = 0 ∧
  s.ext.node.deadline = none ∧ s.ext.node.board.tags = #[] ∧ drained s.ext.node.board = true ∧
  shown s = some xs

instance readyDec (s : Receiver.State) (t : Nat) (xs : List (DacWrite rack)) : Decidable (ready s t xs) := by unfold ready; infer_instance

def Has (x : Option S) (p : S → Prop) := x.elim False p
instance decHas (x : Option S) (p : S → Prop) [d : ∀ s, Decidable (p s)] : Decidable (Has x p) :=
  match x with
  | none => isFalse id
  | some y => d y
theorem Has.get {x : Option S} {p : S → Prop} (h : Has x p) : ∃ s, x = some s ∧ p s := by
  cases x with
  | none => contradiction
  | some y => exact ⟨y,rfl,h⟩

abbrev post (s : Receiver.State) :=
  ready s 5832 [a] ∧ Has (Spec.Flex.gpioArrival s 9421 2)
    (During (Spec.Flex.fetch fw) later (fun u => ready u 11582 [a,b]) 614)

instance postDec (s : Receiver.State) : Decidable (post s) := by unfold post; infer_instance

theorem dispatch : Has (Spec.Flex.gpioArrival (connect (levels wireTrace)) 3671 2)
    (During (Spec.Flex.fetch fw) good post 614) := by decide +kernel

theorem boot : During (Spec.Flex.fetch fw) (fun s => shown s = some [])
    (fun s => ready s 26 []) 20 cold := by decide +kernel
end Tests.ServiceLink
