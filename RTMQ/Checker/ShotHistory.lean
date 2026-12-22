import RTMQ.Checker.History
import RTMQ.Conversion.ProgramToMachine.ProgramCFG

namespace RTMQ.Lowering.ShotHistory
open RTMQ.IR RTMQ.Spec

/-- Board-local history with the shared synchronization cuts left in order. -/
inductive Item where
  | effect (event : ImageReplay.Event)
  | broadcast
  | gpio (t : Nat) (aux : BitVec 2) (release : Nat)
  | scp (t : Nat) (tag : BitVec 20) (hi lo : Word) (release : Nat)
  deriving DecidableEq, Repr

/-- A dense certificate records the synchronization relation even for
    an empty receiver list. Project that history only with evidence
    that the source has no receivers. Never erase physical IO or inputs. -/
def onSingle (fab : BroadcastPlan r) (_ : ∀ i, i = fab.master)
    (xs : List Item) : List Item := xs.filter (· != .broadcast)

theorem onSingle_effects (fab : BroadcastPlan r) (only : ∀ i, i = fab.master)
    (xs : List Item) :
    let effects := List.filterMap (fun x => match x with
      | Item.effect e => some e
      | _ => none)
    effects (onSingle fab only xs) = effects xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [onSingle] at ih ⊢ <;> exact ih

theorem onSingle_history (fab : BroadcastPlan r) (only : ∀ i, i = fab.master)
    (xs : List ImageReplay.Event) :
    onSingle fab only (xs.map Item.effect ++ [.broadcast]) = xs.map Item.effect := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [onSingle] at ih ⊢

section
variable {r : Rig} {fab : BroadcastPlan r} {im : BoardId r → Array Word}
  {s u : BoardStates r}

/-- Each uninterrupted segment has exactly the fetch count, entry and
    exit of the certificate. No guessed PC difference or fuel bound. -/
def Records (i : BoardId r) : {s u : BoardStates r} →
    MachinePath fab im s u → List Item → Prop
  | s,u,.localRun n _,xs => ∃ events,
      ImageReplay.Observed _ (im i) (n i) (s i) (u i) events ∧ xs = events.map Item.effect
  | _,_,.broadcast _,xs => xs = [.broadcast]
  | _,_,.external t a d _ _,xs => xs = [.gpio t a d]
  | _,_,.scpExternal t tag hi lo d _ _,xs => xs = [.scp t tag hi lo d]
  | _,_,.trans a b,xs => ∃ ys zs, Records i a ys ∧ Records i b zs ∧ xs = ys ++ zs

theorem Records.unique {i : BoardId r} {path : MachinePath fab im s u}
    (x : Records i path xs) (y : Records i path ys) : xs = ys := by
  induction path generalizing xs ys with
  | localRun =>
    obtain ⟨_,a,rfl⟩ := x
    obtain ⟨_,b,rfl⟩ := y
    rw [(a.unique b).2]
  | trans _ _ ha hb =>
    obtain ⟨_,_,a,b,rfl⟩ := x
    obtain ⟨_,_,c,d,rfl⟩ := y
    rw [ha a c,hb b d]
  | _ => simp only [Records] at x y; exact x.trans y.symm

def record (i : BoardId r) : {s u : BoardStates r} → (path : MachinePath fab im s u) →
    Option {xs : List Item // Records i path xs}
  | s,_,.localRun n h => do
    let tr ← ImageReplay.history _ (im i) (n i) (s i)
    return ⟨tr.events.map Item.effect,by
      refine ⟨tr.events,?_,rfl⟩
      have eq := Option.some.inj (tr.observed.run.symm.trans (h i))
      exact eq ▸ tr.observed⟩
  | _,_,.broadcast _ => some ⟨[.broadcast],rfl⟩
  | _,_,.external t a d _ _ => some ⟨[.gpio t a d],rfl⟩
  | _,_,.scpExternal t tag hi lo d _ _ => some ⟨[.scp t tag hi lo d],rfl⟩
  | _,_,.trans a b => do
    let x ← record i a
    let y ← record i b
    return ⟨x.val ++ y.val,⟨_,_,x.property,y.property,rfl⟩⟩

end

end RTMQ.Lowering.ShotHistory
