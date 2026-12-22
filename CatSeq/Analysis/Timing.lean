import CatSeq.Analysis.Parallel

namespace CatSeq.Source
open RTMQ.IR Template

variable {Γ : Scope} {r : Rig} {E : Type}

section
variable {s : Schema}

/-- A physical tie must persist for the entire declared parameter box. -/
def sameDeadline (x y : Time s) : Bool := x.before y && y.before x

theorem sameDeadline_sound {x y : Time s} (h : sameDeadline x y) (b : Binding s) :
    (x.eval b).cycles = (y.eval b).cycles := by
  obtain ⟨xy,yx⟩ := Bool.and_eq_true_iff.mp h
  exact Int.le_antisymm (Time.before_sound xy b) (Time.before_sound yx b)

end

namespace Block

/-- Only an enclosing counted region on the owner supplies a bounded
runtime index. Ordinary words and unrelated counters cannot substitute. -/
def checkIndices (active : List (Memory.Counter r)) : Block r Γ E → Except String Unit
  | .select _ a b c => checkIndices active a *> checkIndices active b *> checkIndices active c
  | .seq a b | .par a b | .choice _ _ a b => checkIndices active a *> checkIndices active b
  | .stage _ b | .atTime _ b | .located _ b | .offset _ _ b => checkIndices active b
  | .loop kind _ prepare body => do
    checkIndices active prepare
    if let .indexed c := kind then
      unless 0 < c.count && c.count < 2^32 && !active.contains c do throw "invalid counter"
      checkIndices (c :: active) body
    else checkIndices active body
  | .emit (.memory op) => do
    op.check
    let idx := match op with | .load _ i _ | .store _ i _ => i
    if let .current c := idx then
      unless active.contains c do throw "index outside its loop"
  | _ => pure ()

/-- The same symbolic cursor denotes an exact time or an upper bound.
For a dynamic path its value is unavailable to callers. -/
inductive Precision where
  | exact | bounded | dynamic
  deriving DecidableEq

structure Flow where
  precision : Precision := .exact
  canReturn : Bool := true
  mayBlock : Bool := false
  deriving DecidableEq

def Flow.fixed (f : Flow) :=
  f.precision == .exact && f.canReturn && !f.mayBlock

private def Flow.thenDo (a b : Flow) : Flow :=
  if !a.canReturn then a else
  { canReturn := b.canReturn
    mayBlock := a.mayBlock || b.mayBlock
    precision := match a.precision, b.precision with
      | .dynamic, _ | _, .dynamic => .dynamic
      | .exact, .exact => .exact
      | _, _ => .bounded }

private def Flow.paths (a b : Flow) : Flow :=
  { canReturn := a.canReturn || b.canReturn
    mayBlock := a.mayBlock || b.mayBlock
    precision := if a.precision == .dynamic || b.precision == .dynamic then .dynamic else .bounded }

abbrev ClockRow (r : Rig) (Γ : Scope) (E : Type) := Event r Γ E × Time Γ.schema

/-- The order of leaves is the exact lexical event list. Forks retain
their two entry states even when one side has no visible events. -/
inductive Occurrences : List (ClockRow r Γ E) → Type where
  | empty : Occurrences []
  | one (row : ClockRow r Γ E) : Occurrences [row]
  | stage (name : String) (body : Occurrences xs) : Occurrences xs
  | located (span : Span) (body : Occurrences xs) : Occurrences xs
  | seq (left : Occurrences xs) (right : Occurrences ys) : Occurrences (xs ++ ys)
  | fork (left : Occurrences xs) (right : Occurrences ys) : Occurrences (xs ++ ys)
  | choice (test : Condition r Γ) (start finish : Time Γ.schema) (yes : Occurrences xs) (no : Occurrences ys) :
      Occurrences ([(.branch test,start)] ++ xs ++ [(.alternate,start)] ++ ys ++ [(.join,finish)])

/-- Relabeling preserves the two sides of every fork, even if the
resulting event list would also admit a sequential interpretation. -/
inductive Occurrences.SameScopes :
    {xs ys : List (ClockRow r Γ E)} → Occurrences xs → Occurrences ys → Prop where
  | empty : SameScopes .empty .empty
  | one : SameScopes (.one x) (.one y)
  | stage : SameScopes a b → SameScopes (.stage n a) (.stage n b)
  | located : SameScopes a b → SameScopes (.located p a) (.located p b)
  | seq : SameScopes a x → SameScopes b y → SameScopes (.seq a b) (.seq x y)
  | fork : SameScopes a x → SameScopes b y → SameScopes (.fork a b) (.fork x y)
  | choice : SameScopes a x → SameScopes b y →
      SameScopes (.choice t m j a b) (.choice t m j x y)

theorem Occurrences.SameScopes.length {xs ys : List (ClockRow r Γ E)} {x : Occurrences xs} {y : Occurrences ys}
    (scopes : x.SameScopes y) : xs.length = ys.length := by
  induction scopes <;> simp_all

/-- Once all leaf values are known, the scopes determine the exact tree.
The equal left lengths recover the split even with duplicate or empty arms. -/
theorem Occurrences.SameScopes.unique {xs ys : List (ClockRow r Γ E)} {x : Occurrences xs} {y : Occurrences ys}
    (scopes : x.SameScopes y) (rows : xs = ys) : HEq x y := by
  induction scopes with
  | empty => rfl
  | one => cases List.cons.inj rows |>.1; rfl
  | stage _ ih | located _ ih =>
    cases rows
    cases eq_of_heq (ih rfl)
    rfl
  | seq l _ il ih | fork l _ il ih =>
    obtain ⟨rfl,rfl⟩ := List.append_inj rows l.length
    cases eq_of_heq (il rfl)
    cases eq_of_heq (ih rfl)
    rfl
  | choice l h il ih =>
    obtain ⟨body,_⟩ := List.append_inj rows (by simp [l.length,h.length])
    obtain ⟨head,he⟩ := List.append_inj body (by simp [l.length])
    obtain ⟨prefixRows,_⟩ := List.append_inj head (by simp [l.length])
    cases he
    obtain ⟨_,rfl⟩ := List.append_inj prefixRows rfl
    cases eq_of_heq (il rfl)
    cases eq_of_heq (ih rfl)
    rfl

/-- Relocations may change a leaf, never the decision or its deadlines. -/
structure PreservesChoice (f : ClockRow r Γ E × Nat → ClockRow r Γ E) : Prop where
  test : ∀ x t i, f ((.branch x,t),i) = (.branch x,t)
  alt : ∀ t i, f ((.alternate,t),i) = (.alternate,t)
  join : ∀ t i, f ((.join,t),i) = (.join,t)

/-- Row numbers are the lexical zipIdx ordinals used for placement,
including zero-width stamps and both edges of a pulse. -/
def Occurrences.relabel {xs : List (ClockRow r Γ E)} (order : Occurrences xs)
    (f : ClockRow r Γ E × Nat → ClockRow r Γ E) (keep : PreservesChoice f) (start : Nat := 0) :
    {out : Occurrences ((xs.zipIdx start).map f) // order.SameScopes out} :=
  match order with
  | .empty => ⟨.empty,.empty⟩
  | .one x => ⟨.one (f (x,start)),.one⟩
  | .stage n x =>
    let y := x.relabel f keep start
    ⟨.stage n y.val,.stage y.property⟩
  | .located p x =>
    let y := x.relabel f keep start
    ⟨.located p y.val,.located y.property⟩
  | .seq (xs := xs) l h => by
    rw [List.zipIdx_append, List.map_append]
    let a := l.relabel f keep start
    let b := h.relabel f keep (start + xs.length)
    exact ⟨.seq a.val b.val,.seq a.property b.property⟩
  | .fork (xs := xs) l h => by
    rw [List.zipIdx_append, List.map_append]
    let a := l.relabel f keep start
    let b := h.relabel f keep (start + xs.length)
    exact ⟨.fork a.val b.val,.fork a.property b.property⟩
  | .choice (xs := xs) (ys := ys) t m j l h => by
    rw [List.zipIdx_append,List.map_append,List.zipIdx_append,List.map_append,
      List.zipIdx_append,List.map_append,List.zipIdx_append,List.map_append]
    rw [List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,keep.test,
      List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,keep.alt,
      List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,keep.join]
    let a := l.relabel f keep (start + 1)
    let prefixRows : List (ClockRow r Γ E) := [(.branch t,m)] ++ xs ++ [(.alternate,m)]
    let b := h.relabel f keep (start + prefixRows.length)
    exact ⟨.choice _ _ _ a.val b.val,.choice a.property b.property⟩

/-- Only rigid projection exports a trace to code generation. Structured
queries visit a counted body once, retaining the counter in the original IR. -/
structure Clock (r : Rig) (Γ : Scope) (E : Type) where
  cursor : Time Γ.schema
  events : List (Event r Γ E × Time Γ.schema)
  order : Occurrences events
  flow : Flow := {}
  /-- A free anchor refers to the enclosing stage, so repetition cannot
  multiply the first iteration's span. A nested stage binds it. -/
  anchored : Bool := false

inductive Query (E : Type) where
  | rigid
  | structured (check : E → Except String Unit) (returning : Bool)

private def eventClock (q : Query E) (now : Time Γ.schema) (e : Event r Γ E) :
    Except String (Clock r Γ E) := do
  let cursor := match e with
    | .external _ d _ => now + Time.fixed d
    | .widthCall _ _ w _ => now + w
    | _ => now
  let out : Clock r Γ E := {cursor, events := [(e,now)], order := .one _}
  match q with
  | .rigid => return out
  | .structured check returning =>
    match e with
    | .external op _ _ => check op
    | .arm _ | .sync _ =>
      if returning then throw "synchronization inside a fixed CALL"
      if e matches .sync _ then
        return {out with flow := {precision := .dynamic, mayBlock := true}}
    | _ => pure ()
    return out

private def fixedScope (c : Clock r Γ E) : Except String Unit :=
  if !c.flow.fixed || c.events.any (fun row => row.1 matches .loopEnd) then
    throw "structured control in rigid scope"
  else pure ()

private def repeatClock (now : Time Γ.schema) (kind : Iteration r Γ)
    (period : Option Duration) (header body : Clock r Γ E) :
    Except String (Clock r Γ E) := do
  -- A loop marker prevents a position query inside a loop from escaping
  -- as a single stamp. Structured markers never enter the rigid emitter.
  let finish (cursor : Time Γ.schema) (flow : Flow) : Clock r Γ E :=
    {cursor, events := [(.loopEnd,cursor)], order := .one _, flow}
  if body.anchored then throw "loop anchor requires an iteration-local stage"
  if let some dt := period then
    let some n := kind.count? | throw "period requires a counted loop"
    unless dt.cycles > 0 && body.flow.fixed && body.cursor.before (.fixed dt) do
      throw "invalid periodic body or duration"
    return finish (now + (n : Int) * Time.fixed dt) {}
  match kind with
  | .forever => return finish now ⟨.dynamic,false,true⟩
  | .whileTrue _ => return finish now ⟨.dynamic,header.flow.canReturn,true⟩
  | .counted 0 => return finish now {}
  | .counted n | .indexed ⟨_,_,n⟩ =>
    return finish (now + (n : Int) * body.cursor) body.flow

/-- One stage-relative clock for trace projection, entry contracts, fixed
calls and position queries. The query determines which control is legal. -/
def analyze (q : Query E) (origin now : Time Γ.schema) :
    Block r Γ E → Except String (Clock r Γ E)
  | .wait d =>
    if d.lower < 0 then .error "negative wait duration" else .ok {cursor := now + d, events := [], order := .empty}
  | .select _ a b c => do
    let .structured .. := q | throw "dynamic control requires entry lowering"
    let l ← analyze q (.fixed 0) (.fixed 0) a
    let m ← analyze q (.fixed 0) (.fixed 0) b
    let h ← analyze q (.fixed 0) (.fixed 0) c
    return {cursor := now, events := [], order := .empty, flow := ⟨.dynamic,l.flow.canReturn ||
      m.flow.canReturn || h.flow.canReturn,true⟩}
  | .emit .halt =>
    match q with
    | .rigid => throw "dynamic control requires entry lowering"
    | .structured .. => pure {cursor := now, events := [], order := .empty, flow := ⟨.dynamic,false,true⟩}
  | .emit (.branch _) | .emit .alternate | .emit .join =>
    throw "control marker outside a choice"
  | .emit (.selectStart _) | .emit (.dynamicBranch _) | .emit (.loopStart _) | .emit .loopEnd =>
    throw "dynamic control requires entry lowering"
  | .emit e => eventClock q now e
  | .pulse ch d =>
    if 0 < d.lower then
      let rise : Event r Γ E × _ := (.edge ch true, now)
      let fall : Event r Γ E × _ := (.edge ch false, now + d)
      .ok {cursor := now + d, events := [rise,fall], order := .seq (.one rise) (.one fall)}
    else .error "pulse width must be positive"
  | .seq a b => do
    let l ← analyze q origin now a
    let h ← analyze q origin l.cursor b
    return {h with
      events := l.events ++ h.events
      order := .seq l.order h.order
      flow := l.flow.thenDo h.flow
      anchored := l.anchored || h.anchored}
  | .located span body => do
    let t ← (analyze q origin now body).mapError span.context
    return {t with order := .located span t.order}
  | .stage name body => do
    let t ← (analyze q now now body).mapError (fun e => s!"[{name}] {e}")
    return {t with order := .stage name t.order, anchored := false}
  | .atTime d body => do
    if 0 ≤ d.lower && now.before (origin + d) then
      return { (← analyze q origin (origin + d) body) with anchored := true }
    else throw "stage timeline overrun: cursor is past target anchor"
  | .offset early d body => do
    if d.lower < 0 then throw (if early then "negative lead" else "negative lag")
    let result ← analyze q origin (if early then now - d else now + d) body
    fixedScope result
    return {result with cursor := now}
  | .loop kind period prepare body => do
    let .structured .. := q | throw "runtime loop requires entry lowering"
    unless kind matches .whileTrue _ do
      let .wait t := prepare | throw "unexpected loop header"
      unless t.lower == 0 && t.upper == 0 do throw "unexpected loop header"
    let header ← analyze q (.fixed 0) (.fixed 0) prepare
    let inner ← analyze q (.fixed 0) (.fixed 0) body
    repeatClock now kind period header inner
  | .choice policy test a b => do
    if policy == .path && (q matches .rigid) then throw "path-dependent join requires entry lowering"
    let l ← analyze q origin now a
    let h ← analyze q origin now b
    let cursor ← l.cursor.join h.cursor
    let anchored := l.anchored || h.anchored
    if policy == .path then
      return {cursor, anchored, events := [], order := .empty, flow := l.flow.paths h.flow}
    if !(l.flow.fixed && h.flow.fixed) then throw "non-returning path at fixed join"
    let branch : Event r Γ E × _ := (.branch test, now)
    let alternate : Event r Γ E × _ := (.alternate, now)
    let join : Event r Γ E × _ := (.join, cursor)
    return {
      cursor, anchored, events := [branch] ++ l.events ++ [alternate] ++ h.events ++ [join]
      order := .choice test now cursor l.order h.order}
  | .par a b => do
    let l ← analyze q origin now a
    let h ← analyze q origin now b
    fixedScope l
    fixedScope h
    checkEffects (ExecutionUse.region a).effects (ExecutionUse.region b).effects
    let cursor ← l.cursor.join h.cursor
    return {
      cursor, events := l.events ++ h.events, order := .fork l.order h.order,
      anchored := l.anchored || h.anchored}

def Clock.trace (c : Clock r Γ E) : Trace r Γ (Time Γ.schema) E :=
  ⟨c.cursor,c.events⟩

def schedule (origin now : Time Γ.schema) (p : Block r Γ E) :
    Except String (Trace r Γ (Time Γ.schema) E) :=
  (p.analyze .rigid origin now).map Clock.trace

/-- Pointwise reference semantics. The parallel maximum is taken at the
actual binding. This lexical observation lists both arms and one copy of a
loop body. Only successful rigid schedules imply timed execution. Dynamic
control markers describe source structure and have no rigid schedule. -/
def reference (b : Binding Γ.schema) (origin now : Duration) : Block r Γ E → Trace r Γ Duration E
  | .wait d => ⟨now + d.eval b, []⟩
  | .emit e => ⟨(match e with | .external _ dt _ => now + dt | .widthCall _ _ w _ => now + w.eval b | _ => now), [(e, now)]⟩
  | .pulse ch d => ⟨now + d.eval b, [(.edge ch true, now), (.edge ch false, now + d.eval b)]⟩
  | .seq x y =>
    let l := reference b origin now x
    let h := reference b origin l.cursor y
    ⟨h.cursor, l.events ++ h.events⟩
  | .located _ body => reference b origin now body
  | .stage _ body => reference b now now body
  | .atTime d body => reference b origin (origin + d.eval b) body
  | .offset early d body =>
    let t := if early then now - d.eval b else now + d.eval b
    {reference b origin t body with cursor := now}
  | .loop kind _ prepare body =>
    let p := reference b origin now prepare
    let t := reference b origin p.cursor body
    ⟨t.cursor, [(.loopStart kind, now)] ++ p.events ++ t.events ++ [(.loopEnd, t.cursor)]⟩
  | .select sources x y z =>
    let l := reference b 0 0 x
    let m := reference b 0 0 y
    let h := reference b 0 0 z
    let cursor : Duration := ⟨max l.cursor.cycles (max m.cursor.cycles h.cursor.cycles)⟩
    ⟨cursor, [(.selectStart sources, now)] ++ l.events ++ [(.alternate, 0)] ++
      m.events ++ [(.alternate, 0)] ++ h.events ++ [(.join, cursor)]⟩
  | .choice policy test x y =>
    let l := reference b origin now x
    let h := reference b origin now y
    let cursor : Duration := ⟨max l.cursor.cycles h.cursor.cycles⟩
    let tag := match policy with
      | .fixed => Event.branch test
      | .path => Event.dynamicBranch test
    ⟨cursor, [(tag, now)] ++ l.events ++ [(.alternate, now)] ++
      h.events ++ [(.join, cursor)]⟩
  | .par x y =>
    let l := reference b origin now x
    let h := reference b origin now y
    ⟨⟨max l.cursor.cycles h.cursor.cycles⟩, l.events ++ h.events⟩

theorem bind_ok {a : Except String α} {f : α → Except String β} {y : β}
    (h : (a >>= f) = .ok y) : ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a with
  | error => contradiction
  | ok x => exact ⟨x,rfl,h⟩

/-- Every lexical fork is compatible on the declared effects. This is
separate from interference in the physical state after projection. -/
def ForksCompatible : Block r Γ E → Prop
  | .wait _ | .pulse .. | .emit _ => True
  | .located _ p | .stage _ p | .offset _ _ p | .atTime _ p => p.ForksCompatible
  | .seq x y | .loop _ _ x y | .choice _ _ x y => x.ForksCompatible ∧ y.ForksCompatible
  | .select _ x y z => x.ForksCompatible ∧ y.ForksCompatible ∧ z.ForksCompatible
  | .par x y => Compatible (ExecutionUse.region x).effects (ExecutionUse.region y).effects ∧
      x.ForksCompatible ∧ y.ForksCompatible

/-- Successful fork analysis starts both arms at the same origin and
entry cursor, retains the effect check, and joins the two exact clocks.
The joined artifact keeps a fork even for an empty arm. -/
theorem analyze_fork {x y : Block r Γ E} {q : Query E} {origin now : Time Γ.schema}
    {out : Clock r Γ E} (ok : (x.par y).analyze q origin now = .ok out) :
    ∃ l h t, x.analyze q origin now = .ok l ∧ y.analyze q origin now = .ok h ∧
      checkEffects (ExecutionUse.region x).effects (ExecutionUse.region y).effects = .ok () ∧
      l.cursor.join h.cursor = .ok t ∧
      out = {cursor := t, events := l.events ++ h.events, order := .fork l.order h.order,
             anchored := l.anchored || h.anchored} := by
  rw [analyze] at ok
  obtain ⟨l,hl,next⟩ := bind_ok ok
  obtain ⟨h,hh,next⟩ := bind_ok next
  obtain ⟨_,_,next⟩ := bind_ok next
  obtain ⟨_,_,next⟩ := bind_ok next
  obtain ⟨_,checked,next⟩ := bind_ok next
  obtain ⟨t,join,next⟩ := bind_ok next
  cases next
  exact ⟨l,h,t,hl,hh,checked,join,rfl⟩

/-- The clock owns both arms of a fixed decision. The exact trace keeps
the markers for observation but projections can consume the node directly. -/
theorem analyze_choice {x y : Block r Γ E} {origin now : Time Γ.schema}
    {out : Clock r Γ E} (ok : (x.choice .fixed test y).analyze .rigid origin now = .ok out) :
    ∃ l h t, x.analyze .rigid origin now = .ok l ∧ y.analyze .rigid origin now = .ok h ∧
      l.cursor.join h.cursor = .ok t ∧ (l.flow.fixed && h.flow.fixed) = true ∧
      out = {
        cursor := t, events := [(.branch test,now)] ++ l.events ++
          [(.alternate,now)] ++ h.events ++ [(.join,t)],
        order := .choice test now t l.order h.order,
        anchored := l.anchored || h.anchored} := by
  rw [analyze] at ok
  obtain ⟨l,hl,next⟩ := bind_ok ok
  obtain ⟨h,hh,next⟩ := bind_ok next
  obtain ⟨t,join,next⟩ := bind_ok next
  cases fixed : l.flow.fixed && h.flow.fixed <;> simp only [fixed] at next
  · contradiction
  · cases next
    exact ⟨l,h,t,hl,hh,join,fixed,rfl⟩

theorem analyze_forks {p : Block r Γ E} {q : Query E} {origin now : Time Γ.schema}
    {out : Clock r Γ E} (ok : p.analyze q origin now = .ok out) : p.ForksCompatible := by
  induction p generalizing origin now out with
  | wait | emit | pulse => trivial
  | located _ p ih =>
    rw [analyze] at ok
    cases h : p.analyze q origin now with
    | error => simp [h, Except.mapError, Bind.bind, Except.bind] at ok
    | ok => exact ih h
  | stage _ p ih =>
    rw [analyze] at ok
    cases h : p.analyze q now now with
    | error => simp [h, Except.mapError, Bind.bind, Except.bind] at ok
    | ok => exact ih h
  | atTime _ _ ih | offset _ _ _ ih =>
    rw [analyze] at ok
    split at ok <;> try contradiction
    obtain ⟨_,h,_⟩ := bind_ok ok
    exact ih h
  | seq _ _ ix iy | choice _ _ _ _ ix iy | loop _ _ _ _ ix iy =>
    cases q <;> simp only [analyze] at ok
    all_goals
      repeat' first | contradiction | (split at ok)
      all_goals
        obtain ⟨_,hl,h⟩ := bind_ok ok
        obtain ⟨_,hr,_⟩ := bind_ok h
        exact ⟨ix hl,iy hr⟩
  | select _ _ _ _ ix iy iz =>
    cases q <;> simp only [analyze] at ok
    · contradiction
    obtain ⟨_,hl,h⟩ := bind_ok ok
    obtain ⟨_,hm,h⟩ := bind_ok h
    obtain ⟨_,hr,_⟩ := bind_ok h
    exact ⟨ix hl,iy hm,iz hr⟩
  | par _ _ ix iy =>
    obtain ⟨_,_,_,hl,hr,checked,_⟩ := analyze_fork ok
    exact ⟨checkEffects_sound checked,ix hl,iy hr⟩

theorem schedule_forks {p : Block r Γ E} {origin now : Time Γ.schema}
    {out : Trace r Γ (Time Γ.schema) E} (ok : p.schedule origin now = .ok out) :
    p.ForksCompatible := by
  unfold schedule at ok
  cases h : p.analyze .rigid origin now with
  | error => simp [h, Except.map] at ok
  | ok => exact analyze_forks h

private theorem rigid_sound (p : Block r Γ E) (b : Binding Γ.schema) {origin now : Time Γ.schema}
    {out : Clock r Γ E} (ok : p.analyze .rigid origin now = .ok out) :
    out.trace.eval b = p.reference b (origin.eval b) (now.eval b) := by
  induction p generalizing origin now out with
  | wait d | pulse _ d =>
    rw [analyze] at ok
    split at ok <;> cases ok
    simp [Clock.trace, Trace.eval, reference]
  | emit e => cases e <;> cases ok <;> first | rfl | simp [Clock.trace, Trace.eval, reference]
  | seq x y ix iy =>
    rw [analyze] at ok
    obtain ⟨l, hl, h⟩ := bind_ok ok
    obtain ⟨u, hu, h⟩ := bind_ok h
    cases h
    simp [reference, ← ix hl, ← iy hu, Clock.trace, Trace.eval]
  | located span body ih =>
    rw [analyze] at ok
    cases h : body.analyze .rigid origin now with
    | error => simp [h, Except.mapError, Bind.bind, Except.bind] at ok
    | ok t =>
      simp [h, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
      subst out
      simpa only [Clock.trace,reference] using ih h
  | stage name body ih =>
    rw [analyze] at ok
    cases h : body.analyze .rigid now now with
    | error => simp [h, Except.mapError, Bind.bind, Except.bind] at ok
    | ok t =>
      simp [h, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
      subst out
      simpa only [Clock.trace, reference] using ih h
  | atTime d body ih =>
    rw [analyze] at ok
    split at ok
    · obtain ⟨t, ht, h⟩ := bind_ok ok
      cases h
      simpa [reference, Clock.trace] using ih ht
    · contradiction
  | offset early d body ih =>
    rw [analyze] at ok
    split at ok
    · contradiction
    · obtain ⟨t, ht, h⟩ := bind_ok ok
      obtain ⟨_, _, h⟩ := bind_ok h
      cases h
      have events := congrArg Trace.events (ih ht)
      cases early <;> simpa [reference, Trace.eval, Clock.trace] using events
  | loop | select => contradiction
  | choice policy test x y ix iy =>
    cases policy <;> try contradiction
    rw [analyze] at ok
    obtain ⟨l, hl, h⟩ := bind_ok ok
    obtain ⟨u, hu, h⟩ := bind_ok h
    obtain ⟨z, hz, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · contradiction
    split at h
    · contradiction
    cases h
    simp [reference, ← ix hl, ← iy hu, Trace.eval, Clock.trace, ← Time.join_sound hz b]
  | par x y ix iy =>
    obtain ⟨l,u,z,hl,hu,_,hz,rfl⟩ := analyze_fork ok
    simp [reference, ← ix hl, ← iy hu, Trace.eval, Clock.trace, ← Time.join_sound hz b]

theorem schedule_sound (p : Block r Γ E) (b : Binding Γ.schema) {origin now : Time Γ.schema}
    {out : Trace r Γ (Time Γ.schema) E} (ok : p.schedule origin now = .ok out) :
    out.eval b = p.reference b (origin.eval b) (now.eval b) := by
  unfold schedule at ok
  cases h : p.analyze .rigid origin now with
  | error => simp [h, Except.map] at ok
  | ok c =>
    simp [h, Except.map] at ok
    subst out
    exact rigid_sound p b h

/-- The logical advance of an admitted period is independent of body cost
and count materialization. Feasibility of actual instructions is separate. -/
private theorem counted_period (now : Time Γ.schema) (dt : Duration) (n : Nat)
    (header body out : Clock r Γ E)
    (ok : repeatClock now (.counted n) (some dt) header body = .ok out)
    (b : Binding Γ.schema) :
    (out.cursor.eval b).cycles = (now.eval b).cycles + (n : Int) * dt.cycles := by
  simp only [repeatClock, Iteration.count?, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  rw [Time.eval_add]
  change _ + (((n : Int) * Time.fixed dt : Time Γ.schema).eval b).cycles = _
  congr 1
  exact (Affine.eval_scale (n : Int) (Time.fixed (s := Γ.schema) dt).ticks _).trans
    (congrArg (fun d : Duration => (n : Int) * d.cycles) (Time.eval_fixed dt b))

theorem periodic_loop (p : Block r Γ E) (n : Nat) (dt : Duration)
    {check : E → Except String Unit} {returning : Bool} {origin now : Time Γ.schema}
    {out : Clock r Γ E} (b : Binding Γ.schema)
    (ok : (Block.loop (.counted n) (some dt) (.wait (.fixed 0)) p).analyze
      (.structured check returning) origin now = .ok out) :
    (out.cursor.eval b).cycles = (now.eval b).cycles + (n : Int) * dt.cycles := by
  rw [analyze.eq_def] at ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨header, _, h⟩ := bind_ok ok
  obtain ⟨body, _, h⟩ := bind_ok h
  exact counted_period now dt n header body out h b

/-- If a rigid projection exists, a successful structured query reaches
the same cursor. This also covers queries with stricter effect admission. -/
theorem analyze_agrees (p : Block r Γ E) (check : E → Except String Unit) (returning : Bool)
    {origin now : Time Γ.schema} {x y : Clock r Γ E}
    (hx : p.analyze .rigid origin now = .ok x)
    (hy : p.analyze (.structured check returning) origin now = .ok y) :
    x.cursor = y.cursor := by
  induction p generalizing origin now x y with
  | wait d | pulse _ d =>
    rw [analyze] at hx hy
    split at hx <;> simp_all
  | emit e =>
    cases e <;> cases hx
    all_goals
      simp only [analyze, eventClock, Bind.bind, Except.bind, Pure.pure, Except.pure] at hy
      first | (cases hy; rfl) | (split at hy <;> simp_all <;> subst y <;> rfl)
  | seq a b ia ib =>
    rw [analyze] at hx hy
    obtain ⟨l, hl, h⟩ := bind_ok hx
    obtain ⟨u, hu, h⟩ := bind_ok h
    obtain ⟨l', hl', k⟩ := bind_ok hy
    obtain ⟨u', hu', k⟩ := bind_ok k
    cases h
    cases k
    rw [← ia hl hl'] at hu'
    simpa only using ib hu hu'
  | located _ _ ih | stage _ _ ih =>
    rw [analyze] at hx hy
    obtain ⟨_, ax, h⟩ := bind_ok hx
    obtain ⟨_, ay, k⟩ := bind_ok hy
    cases h
    cases k
    simp only [Except.mapError] at ax ay
    split at ax <;> cases ax
    split at ay <;> cases ay
    simpa only using ih (by assumption) (by assumption)
  | atTime d body ih =>
    rw [analyze] at hx hy
    split at hx <;> try contradiction
    split at hy <;> try contradiction
    obtain ⟨_, ax, h⟩ := bind_ok hx
    obtain ⟨_, ay, k⟩ := bind_ok hy
    cases h
    cases k
    simpa only using ih ax ay
  | offset early d body ih =>
    rw [analyze] at hx hy
    split at hx <;> try contradiction
    split at hy <;> try contradiction
    obtain ⟨_, _, h⟩ := bind_ok hx
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, k⟩ := bind_ok hy
    obtain ⟨_, _, k⟩ := bind_ok k
    cases h
    cases k
    rfl
  | loop | select => contradiction
  | choice policy test a b ia ib =>
    cases policy <;> try contradiction
    rw [analyze.eq_def] at hx hy
    obtain ⟨l, hl, h⟩ := bind_ok hx
    obtain ⟨u, hu, h⟩ := bind_ok h
    obtain ⟨z, hz, h⟩ := bind_ok h
    obtain ⟨l', hl', k⟩ := bind_ok hy
    obtain ⟨u', hu', k⟩ := bind_ok k
    obtain ⟨z', hz', k⟩ := bind_ok k
    dsimp only at h k
    split at h <;> try contradiction
    split at k <;> try contradiction
    split at h <;> try contradiction
    split at k <;> try contradiction
    cases h
    cases k
    rw [← ia hl hl', ← ib hu hu', hz] at hz'
    cases hz'
    rfl
  | par a b ia ib =>
    obtain ⟨l,u,z,hl,hu,_,hz,rfl⟩ := analyze_fork hx
    obtain ⟨l',u',z',hl',hu',_,hz',rfl⟩ := analyze_fork hy
    rw [← ia hl hl', ← ib hu hu', hz] at hz'
    cases hz'
    rfl

/-- The common clock also relates the structured result to the independent
source semantics without assuming that every block has a rigid trace. -/
theorem structured_cursor (p : Block r Γ E) (b : Binding Γ.schema)
    {check : E → Except String Unit} {returning : Bool} {origin now : Time Γ.schema}
    {t : Trace r Γ (Time Γ.schema) E} {c : Clock r Γ E}
    (scheduled : p.schedule origin now = .ok t)
    (query : p.analyze (.structured check returning) origin now = .ok c) :
    c.cursor.eval b = (p.reference b (origin.eval b) (now.eval b)).cursor := by
  unfold schedule at scheduled
  cases h : p.analyze .rigid origin now with
  | error => simp [h, Except.map] at scheduled
  | ok x =>
    rw [← analyze_agrees p check returning h query]
    exact congrArg Trace.cursor (rigid_sound p b h)

/-! Composition within one source epoch. The observation is the exit cursor
and the ordered logical events, before board projection. Symbolic scheduling
can still reject an intermediate join on one side of an equality. -/

/-- Equality for every binding, stage origin and entry cursor. -/
def TraceEq (x y : Block r Γ E) : Prop :=
  ∀ b origin now, x.reference b origin now = y.reference b origin now

theorem TraceEq.refl (x : Block r Γ E) : x.TraceEq x := fun _ _ _ => rfl

theorem TraceEq.scheduled {x y : Block r Γ E} (h : x.TraceEq y)
    {origin now : Time Γ.schema} {l u : Trace r Γ (Time Γ.schema) E}
    (hx : x.schedule origin now = .ok l) (hy : y.schedule origin now = .ok u)
    (b : Binding Γ.schema) : l.eval b = u.eval b := by
  rw [x.schedule_sound b hx, y.schedule_sound b hy, h b]

theorem TraceEq.seq {x x' y y' : Block r Γ E} (hx : x.TraceEq x') (hy : y.TraceEq y') :
    (x.seq y).TraceEq (x'.seq y') := by
  intro b origin now
  simp only [reference, hx b, hy b]

theorem TraceEq.par {x x' y y' : Block r Γ E} (hx : x.TraceEq x') (hy : y.TraceEq y') :
    (x.par y).TraceEq (x'.par y') := by
  intro b origin now
  simp only [reference, hx b, hy b]

variable (x y z : Block r Γ E)

theorem seq_assoc : ((x.seq y).seq z).TraceEq (x.seq (y.seq z)) := by
  intro b origin now
  simp only [reference, List.append_assoc]

private theorem add_zero (d : Duration) : d + 0 = d := by
  change Duration.mk (d.cycles + 0) = d
  rw [Int.add_zero]

theorem seq_wait_zero : (x.seq (.wait (.fixed 0))).TraceEq x := by
  intro b origin now
  simp only [reference, Time.eval_fixed, List.append_nil]
  rw [add_zero]

theorem wait_zero_seq : ((wait (.fixed 0)).seq x).TraceEq x := by
  intro b origin now
  simp only [reference, Time.eval_fixed, List.nil_append]
  rw [add_zero]

theorem par_reference (b : Binding Γ.schema) (origin now : Duration) :
    (x.par y).reference b origin now =
      let l := x.reference b origin now
      let u := y.reference b origin now
      ⟨⟨max l.cursor.cycles u.cursor.cycles⟩, l.events ++ u.events⟩ := rfl

theorem fixed_join (test : Condition r Γ) (b : Binding Γ.schema)
    (origin now : Duration) :
    ((Block.choice .fixed test x y).reference b origin now).cursor.cycles =
      max (x.reference b origin now).cursor.cycles (y.reference b origin now).cursor.cycles := rfl

theorem par_assoc : ((x.par y).par z).TraceEq (x.par (y.par z)) := by
  intro b origin now
  simp only [reference, List.append_assoc, Int.max_assoc]

theorem offset_reference (early : Bool) (dt : Time Γ.schema) (b : Binding Γ.schema)
    (origin now : Duration) :
    (x.offset early dt).reference b origin now =
      ⟨now, (x.reference b origin (if early then now - dt.eval b else now + dt.eval b)).events⟩ :=
  rfl

end Block
end CatSeq.Source
