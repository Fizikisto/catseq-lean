import RTMQ.Checker.Call

namespace RTMQ.Lowering.Call.Pulse
open RTMQ.Spec RTMQ.IR CoreDefs

/-- A board-local event records the offset from CALL and the bits driven
under the (common) mask, independent of pre-existing output levels. -/
abbrev Change := Nat × Word

inductive Atom (m : Word) (atTick : Nat) : TimedWord → List Change → Prop
  | pad (f : Flow) (normal : f = .next ∨ f = .pause) :
      Atom m atTick (.issue (.nop f)) []
  | timer (hi lo) (valid : timMinLoad ≤ (hi ++ lo).toNat) :
      Atom m atTick (.timer hi lo) []
  | edge (a b) (v : Word) (ne : m ≠ 0)
      (mask : ∀ s : Master.State, Straight.maskValue s a = some m)
      (data : ∀ s : Master.State, Straight.sourceValue s b = some v)
      (blind : (Instr.amk ttlAddr a b .next).pcIndependent) :
      Atom m atTick (.issue (.amk ttlAddr a b .next)) [(atTick,v &&& m)]

private def inspect (m : Word) (t : Nat) (x : TimedWord) :
    Option {es // Atom m t x es} :=
  match x with
  | .timer hi lo =>
    if h : timMinLoad ≤ (hi ++ lo).toNat then some ⟨[],.timer hi lo h⟩ else none
  | .issue i =>
    if h : i = .nop .next then some ⟨[],h.symm ▸ Atom.pad .next (.inl rfl)⟩
    else if h : i = .nop .pause then some ⟨[],h.symm ▸ Atom.pad .pause (.inr rfl)⟩
    else match i with
    | .amk addr (.xp x y) src .next =>
      if hm : addr = ttlAddr ∧ m ≠ 0 ∧
          Straight.maskValue ({ext.board := {}} : Master.State) (.xp x y) = some m then
        match src with
        | .xp a b => some ⟨_,hm.1.symm ▸ Atom.edge (.xp x y) (.xp a b)
            ((Straight.sourceValue ({ext.board := {}} : Master.State) (.xp a b)).getD 0)
            hm.2.1 (fun _ => hm.2.2) (fun _ => rfl) rfl⟩
        | .imm a => some ⟨_,hm.1.symm ▸ Atom.edge (.xp x y) (.imm a)
            ((Straight.sourceValue ({ext.board := {}} : Master.State) (.imm a)).getD 0)
            hm.2.1 (fun _ => hm.2.2) (fun _ => rfl) rfl⟩
        | _ => none
      else none
    | _ => none

inductive Trace (m : Word) : Nat → List TimedWord → List Change → Prop
  | nil {t} : Trace m t [] []
  | cons {t x xs es rest} (a : Atom m t x es)
      (b : Trace m (t+x.cycles) xs rest) : Trace m t (x::xs) (es++rest)

/-- Classify an imported leaf once, retaining the parametric instruction
constraints. This consumes the decoded instructions, never a machine trace. -/
def inspectTrace (m : Word) (t : Nat) (xs : List TimedWord) :
    Option {es // Trace m t xs es} :=
  match xs with
  | [] => some ⟨[],.nil⟩
  | x::tail => do
    let a ← inspect m t x
    let b ← inspectTrace m (t+x.cycles) tail
    return ⟨_,.cons a.property b.property⟩

variable {m : Word} {t : Nat} {es : List Change} {x : TimedWord} {xs : List TimedWord}

theorem Atom.independent (a : Atom m t x es) :
    ∀ i ∈ x.words, i.pcIndependent = true := by
  cases a with
  | pad f normal =>
    rcases normal with rfl | rfl <;> simp [TimedWord.words] <;> rfl
  | timer => simp [TimedWord.words,timerWords];exact ⟨rfl,rfl,rfl⟩
  | edge _ _ _ _ _ _ h => simpa [TimedWord.words]

theorem Trace.independent (h : Trace m t xs es) :
    ∀ i ∈ xs.flatMap TimedWord.words, i.pcIndependent = true := by
  induction h with
  | nil => simp
  | cons a _ ih => simpa only [List.flatMap_cons,List.forall_mem_append] using And.intro a.independent ih

def drive (m : Word) (base : Nat) (b : MasterState) (e : Change) : MasterState :=
  let v := masked b.ttl m e.2
  {b with ttl := v, trace := ⟨base+e.1,ttlAddr,m,v,none⟩ :: b.trace}

/-- Allows an arbitrary earlier history, including repeated levels. -/
structure Input (m : Word) (s : Master.State) : Prop extends core : Ready s where
  direction : s.ext.board.dio.getD 0 0 &&& m = 0
  past : ∀ e ∈ s.ext.board.trace.head?, e.cycle < s.wallClock

variable {base : Nat} {s u : Master.State}

theorem Input.delay {n code} (q : Input m s) (d : Delay s u code n) : Input m u :=
  ⟨d.next, by rw [d.board];exact q.direction, by
    rw [d.time,d.board]; exact fun e he => Nat.lt_of_lt_of_le (q.past e he) (Nat.le_add_right ..)⟩

theorem Atom.exec (a : Atom m t x es) (q : Input m s) (clock : s.wallClock = base+t)
    (room : s.pc+x.words.length < ichCapacity) :
    ∃ u, Body s u x.words x.cycles ∧ Input m u ∧
      u.ext.board = es.foldl (drive m base) s.ext.board := by
  cases a with
  | pad f normal =>
    rcases normal with rfl | rfl
    · obtain ⟨u,d⟩ := q.core.linear 1 room
      exact ⟨u,d.body,q.delay d,d.board⟩
    · obtain ⟨u,d⟩ := q.core.linear 7 room
      exact ⟨u,d.body,q.delay d,d.board⟩
  | timer hi lo valid =>
    obtain ⟨u,d⟩ := q.core.timer valid room
    exact ⟨u,d.body,q.delay d,d.board⟩
  | edge a b v ne mask data blind =>
    obtain ⟨u,d,out⟩ := Body.edge q.core q.direction q.past room ne (mask s) (data s)
    refine ⟨u,d,⟨d.next,by rw [out];exact q.direction,?_⟩,?_⟩
    · rw [d.clock,out]
      simp [Master.write]
    · rw [out]
      have drop : masked s.ext.board.ttl m (v &&& m) = masked s.ext.board.ttl m v := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [masked,hi]
      simp [Master.write,drive,drop,clock]

theorem Trace.exec (h : Trace m t xs es) (q : Input m s) (clock : s.wallClock = base+t)
    (room : s.pc+(xs.flatMap TimedWord.words).length < ichCapacity) :
    ∃ u, Body s u (xs.flatMap TimedWord.words) (xs.map TimedWord.cycles).sum ∧ Input m u ∧
      u.ext.board = es.foldl (drive m base) s.ext.board := by
  induction h generalizing s with
  | nil => exact ⟨s,Body.nil q.core,q,rfl⟩
  | cons a _ ih =>
    simp only [List.flatMap_cons,List.length_append] at room
    obtain ⟨u,d,i,h1⟩ := a.exec q clock (by omega)
    obtain ⟨v,d',i',h2⟩ := ih i (by rw [d.clock,clock,Nat.add_assoc]) (by rw [d.pc];omega)
    exact ⟨v,d.thenDo d',i',by rw [List.foldl_append,h2,h1]⟩

def edges (m : Word) (first width : Nat) : List Change := [(first,m),(first+width,0)]

theorem levels (b : MasterState) (first width : Nat) :
    (edges m first width).foldl (drive m base) b =
      {b with ttl := b.ttl &&& ~~~m,trace :=
        ⟨base+first+width,ttlAddr,m,b.ttl &&& ~~~m,none⟩ ::
        ⟨base+first,ttlAddr,m,b.ttl ||| m,none⟩ :: b.trace} := by
  have up : masked b.ttl m m = b.ttl ||| m := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases h : m[i] <;> simp [masked,hi,h]
  have down : masked (b.ttl ||| m) m 0 = b.ttl &&& ~~~m := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases h : m[i] <;> simp [masked,hi,h]
  simp only [edges,List.foldl_cons,List.foldl_nil,drive,up,down,Nat.add_assoc]


theorem Atom.range (h : Atom m t x es) :
    ∀ e ∈ es, t ≤ e.1 ∧ e.1 < t+x.cycles := by
  cases h <;> simp [TimedWord.cycles,Instr.flow]

theorem Trace.range (h : Trace m t xs es) :
    ∀ e ∈ es, t ≤ e.1 ∧ e.1 < t+(xs.map TimedWord.cycles).sum := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    intro e he
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_append.mp he with head | tail
    · have := a.range e head; omega
    · have := ih e tail; omega

end RTMQ.Lowering.Call.Pulse
