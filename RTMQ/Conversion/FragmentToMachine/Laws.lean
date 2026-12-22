import RTMQ.Conversion.FragmentToMachine.Link

namespace RTMQ.Fragment
open RTMQ.IR RTMQ.Lowering

variable {r : Rig} {a b c d : Boundary r} {xs ys zs : List (Compiled r)}

/-- A proof-only relation on the exact cut checker used by link. -/
def Serial (a : Boundary r) (xs : List (Compiled r)) (b : Boundary r) : Prop :=
  xs.foldlM advance a = .ok b

theorem advance_sound {x : Compiled r} (h : advance a x = .ok b) :
    Entails a.facts x.payload.contract.requires ∧
    b.facts = x.payload.contract.post a.facts ∧
    b.elapsed = a.elapsed + x.payload.time.duration ∧ checkResources a x = .ok () := by
  unfold advance at h
  cases h₁ : x.payload.contract.apply a.facts with
  | error e => rw [h₁] at h; cases h
  | ok next =>
    obtain ⟨ok,rfl⟩ := StateContract.accepted h₁
    rw [h₁] at h
    cases h₂ : checkResources a x with
    | error e => simp [h₂, bind, Except.bind] at h
    | ok u =>
      cases u
      simp only [h₂, bind, Except.bind] at h
      cases h
      exact ⟨ok,rfl,rfl,rfl⟩

theorem Serial.identity (s : Boundary r) : Serial s [] s := rfl

theorem Serial.cut : Serial a (xs ++ ys) c ↔ ∃ mid, Serial a xs mid ∧ Serial mid ys c := by
  unfold Serial
  rw [List.foldlM_append]
  cases xs.foldlM advance a <;> simp [bind,Except.bind]

theorem Serial.seq (h : Serial a xs b) (g : Serial b ys c) : Serial a (xs ++ ys) c :=
  cut.mpr ⟨b,h,g⟩

theorem Serial.assoc (x : Serial a xs b) (y : Serial b ys c) (z : Serial c zs d) :
    Serial a ((xs ++ ys) ++ zs) d ∧ Serial a (xs ++ (ys ++ zs)) d :=
  ⟨(x.seq y).seq z,x.seq (y.seq z)⟩

theorem Serial.elapsed (h : Serial a xs b) :
    b.elapsed = a.elapsed + (xs.map (fun x => x.payload.time.duration)).sum := by
  induction xs generalizing a with
  | nil =>
    have : a = b := Except.ok.inj h
    simp [this]
  | cons x xs ih =>
    unfold Serial at h
    rw [List.foldlM_cons] at h
    cases hx : advance a x with
    | error e => rw [hx] at h; cases h
    | ok mid =>
      rw [hx] at h
      rw [ih (a := mid) h,(advance_sound hx).2.2.1]
      simp [Nat.add_assoc]

/-- Shift fetched event times without changing values, order or multiplicity. -/
def translate (origin : Nat) (events : List ImageReplay.Event) :=
  events.map fun e => {e with cycle := origin + e.cycle}

theorem translate_zero (events) : translate 0 events = events := by
  simp [translate]

theorem translate_append (a b : Nat) (xs ys : List ImageReplay.Event) :
    translate a (xs ++ translate b ys) = translate a xs ++ translate (a+b) ys := by
  simp [translate, List.map_map, Function.comp_def, Nat.add_assoc]

/-- Regrouping a plan with the same ordered leaves even yields identical
    link inputs. No claim of address equality across different plans. -/
theorem link_observe (entry : Entry r) (observe : Except String (Linked r) → α) :
    observe (link entry ((xs ++ ys) ++ zs)) = observe (link entry (xs ++ (ys ++ zs))) ∧
    observe (link entry ([] ++ xs)) = observe (link entry xs) ∧
    observe (link entry (xs ++ [])) = observe (link entry xs) := by simp

end RTMQ.Fragment
