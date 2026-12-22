import Pipeline.RTMQ.Host.Relocation
import RTMQ.Conversion.ProgramToMachine.ProgramCFG

/-! Each block is checked before resolving control transfers. The certificate
covers every binding, including assignments different from the base image. -/
open CatSeq
namespace Pipeline.RTMQ.Host
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source Conversion.CatSeqToRTMQ.Host

variable {s : Schema}

structure Part (s : Schema) where
  slots : List (Setup s)
  term : RelocTerm
  allowed : ∀ b, bodyAllowed (slots.map (Setup.eval b))
  independent : ∀ b, (slots.map (Setup.eval b)).all Instr.pcIndependent

def Part.atBinding (b : Binding s) (p : Part s) : LinkBlock :=
  ⟨p.slots.map (Setup.eval b), p.term⟩

private def blocks (ps : List (Part s)) (b : Binding s) :=
  (ps.map (Part.atBinding b)).toArray

private theorem invariant (ps : List (Part s)) (a b : Binding s) :
    buildSymTab (blocks ps a) = buildSymTab (blocks ps b) := by
  apply buildSymTab_congr
  simp [blocks, Function.comp_def, LinkBlock.wordCount, Part.atBinding]

/-- Resolve exits exactly once and freeze the resulting words. -/
private def resolve (sym : SymTab) (pc : Nat) : List (Part s) → Option (List (Setup s))
  | [] => some []
  | p :: ps => do
    let tail ← resolveTerm sym (pc + p.slots.length) p.term
    let rest ← resolve sym (pc + p.slots.length + p.term.wordCount) ps
    return p.slots ++ tail.map Setup.fixed ++ rest

private theorem resolve_sound (ps : List (Part s)) (b : Binding s)
    (ok : resolve sym pc ps = some xs) :
    linkerEmit sym pc (ps.map (Part.atBinding b)) = some (full xs b) := by
  induction ps generalizing pc xs with
  | nil => cases ok; rfl
  | cons p ps ih =>
    rw [resolve] at ok
    obtain ⟨tail, ht, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest, hr, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    have emitted := ih hr
    simp only [Nat.add_assoc] at emitted
    simp [linkerEmit, Part.atBinding, p.allowed, guard, ht,
      LinkBlock.wordCount, emitted, full, Function.comp_def, Setup.eval]

structure Board (s : Schema) where
  private mk ::
  parts : List (Part s)
  sym : SymTab
  body : List (Setup s)
  sites : List (Relocation s)
  indexed : sites = table body
  linked : ∀ b, linkProgram (blocks parts b) = some (sym, (full body b).toArray)

theorem Board.sites_disjoint (p : Board s) : (p.sites.map Prod.snd).Nodup := by
  rw [p.indexed, table]
  apply (List.filter_sublist.map Prod.snd).nodup
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

def Board.reference (p : Board s) (b : Binding s) :=
  linkProgram (blocks p.parts b)

/-- A snapshot is indexed by the original layout and the checked binding.
There is no route to apply a delta to an arbitrary or stale array. -/
structure Image (p : Board s) (a : Binding s) where
  private mk ::
  data : Array Word
  exactWords : data = (full p.body a).toArray

def prepare (a : Binding s) (ps : List (Part s)) :
    Except String ((p : Board s) × Image p a) := do
  let sym := buildSymTab (blocks ps a)
  if cap : 0 < sym.totalWords && sym.totalWords ≤ ichCapacity then
    match h : resolve sym 0 ps with
    | none => throw "invalid Host control transfer"
    | some xs =>
      let p : Board s := ⟨ps, sym, xs, table xs, rfl, by
        intro b
        unfold linkProgram
        rw [invariant ps b a]
        change (do
          guard (0 < sym.totalWords && sym.totalWords ≤ ichCapacity)
          return (sym, (← linkerEmit sym 0 (blocks ps b).toList).toArray)) = _
        simp [guard, cap, blocks, resolve_sound ps b h]⟩
      return ⟨p, (full xs a).toArray, rfl⟩
  else throw "invalid Host image or ICH capacity exceeded"

/-- Legal exits here are zero-word fallthrough, barrier HOLD and terminal HOLD.
    Keep this as proof evidence, with no second emitter. -/
def Straight (b : Binding s) (ps : List (Part s)) (xs : List Instr) : Prop :=
  ∀ sym pc rest body, resolve sym pc (ps ++ rest) = some body →
    ∃ pc' tail, resolve sym pc' rest = some tail ∧
      body.map (Setup.eval b) = xs ++ tail.map (Setup.eval b)

theorem Straight.append {b : Binding s} {ps qs : List (Part s)} {xs ys}
    (p : Straight b ps xs) (q : Straight b qs ys) :
    Straight b (ps ++ qs) (xs ++ ys) := by
  intro sym pc rest body h
  rw [List.append_assoc] at h
  obtain ⟨pc',tail,r,eq⟩ := p _ _ _ _ h
  obtain ⟨pc'',last,ok,eq'⟩ := q _ _ _ _ r
  exact ⟨_,_,ok,by rw [eq,eq',List.append_assoc]⟩

theorem Straight.fall (b : Binding s) (p : Part s) (ht : p.term = .fallthrough n) :
    Straight b [p] (p.slots.map (Setup.eval b)) := by
  intro sym pc rest body h
  rw [List.singleton_append,resolve] at h
  obtain ⟨xs,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hr,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have empty := resolveTerm_length hx
  rw [ht] at empty
  have : xs = [] := List.eq_nil_of_length_eq_zero empty
  exact ⟨_,_,hr,by simp [this]⟩

theorem Straight.halt (b : Binding s) (p : Part s) (ht : p.term = .haltHold) :
    Straight b [p] (p.slots.map (Setup.eval b) ++ [.nop .hold]) := by
  intro sym pc rest body h
  rw [List.singleton_append,resolve] at h
  obtain ⟨xs,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hr,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [ht] at hx
  cases hx
  exact ⟨_,_,hr,by simp [Setup.eval]⟩

theorem Straight.barrier (b : Binding s) (p : Part s) (ht : p.term = .barrierHold n) :
    Straight b [p] (p.slots.map (Setup.eval b) ++ [.nop .hold]) := by
  intro sym pc rest body h
  rw [List.singleton_append,resolve] at h
  obtain ⟨xs,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hr,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [ht] at hx
  simp only [resolveTerm,resolveSized,Option.map_eq_some_iff] at hx
  obtain ⟨_,ha,rfl⟩ := hx
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ha
  cases h
  exact ⟨_,_,hr,by simp [Setup.eval]⟩

private theorem resolve_count (b : Binding s) (ps : List (Part s))
    (ok : resolve sym pc ps = some body) :
    pc + body.length = (RTMQ.Lowering.layout pc (ps.map (Part.atBinding b))).2 := by
  induction ps generalizing pc body with
  | nil => cases ok; rfl
  | cons p ps ih =>
    rw [resolve] at ok
    obtain ⟨xs,hx,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simpa [RTMQ.Lowering.layout,Part.atBinding,LinkBlock.wordCount,
      resolveTerm_length hx,Nat.add_assoc] using ih hr

theorem Straight.prepared {a b : Binding s} {ps : List (Part s)} {xs image}
    (code : Straight b ps xs) (ok : prepare a ps = .ok image) :
    full image.1.body b = xs.map encode ∧ xs.length ≤ ichCapacity := by
  unfold prepare at ok
  simp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i cap body h
  cases ok
  obtain ⟨_,tail,done,eq⟩ := code _ _ [] body (by simpa using h)
  cases done
  rw [List.map_nil,List.append_nil] at eq
  have size : body.length = xs.length := by simpa using congrArg List.length eq
  have fits := of_decide_eq_true (Bool.and_eq_true_iff.mp cap).2
  have counted := resolve_count a _ h
  simp [buildSymTab,blocks] at fits
  constructor
  · exact (List.map_map ..).symm.trans (congrArg (List.map encode) eq)
  · simpa [size,← counted] using fits
variable {p : Board s} {a b : Binding s}

structure Delta (old : Image p a) (b : Binding s) where
  edits : List Edit
  valid : edits = changes p.sites a b old.data

def Image.bind (old : Image p a) (b : Binding s) : Delta old b :=
  ⟨changes p.sites a b old.data, rfl⟩

def Delta.materialize {old : Image p a} (d : Delta old b) : Image p b :=
  ⟨applyEdits d.edits old.data, by
    rw [d.valid, p.indexed, old.exactWords]
    exact relink _ a b⟩

theorem Delta.matches_link {old : Image p a} (d : Delta old b) :
    p.reference b = some (p.sym, d.materialize.data) := by
  rw [d.materialize.exactWords]
  exact p.linked b

end Pipeline.RTMQ.Host
