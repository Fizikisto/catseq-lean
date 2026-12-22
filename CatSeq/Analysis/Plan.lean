import CatSeq.Analysis.LocalDataflow
import CatSeq.Analysis.Transport
import CatSeq.Dialect.Seq.Program

namespace CatSeq.Source.ControlIR
open RTMQ.IR Template
variable {r : Rig} {Γ : Scope}

private def isPeriodic : UserOp r Γ → Bool
  | .invoke (.periods ..) _ => true
  | _ => false

/-- The timing and usage of an external event are determined by its
operation. In particular a detached claim cannot shorten a CALL or hide
a conflicting effect from a parallel sibling. -/
def ValidEffect (op : UserOp r Γ) (d : Duration) (u : ExecutionUse r) : Prop :=
  op.summary = .ok ⟨d,u⟩ ∧ 0 ≤ d.cycles ∧ isPeriodic op = false

private def checkEffect (op : UserOp r Γ) (d : Duration) (u : ExecutionUse r) :
    Except String (PLift (ValidEffect op d u)) := do
  if raw : isPeriodic op = false then
    match hs : op.summary with
    | .error e => throw e
    | .ok expected =>
      if h : expected.duration = d ∧ 0 ≤ d.cycles then
        if eq : expected.use = u then
          return ⟨by rw [hs,← h.1,← eq],h.2,raw⟩
        else throw "inconsistent operation usage"
      else throw "inconsistent operation duration"
  else throw "periodic CALL requires a source loop"

def repeated (q : Request r [] [] Γ) (n : Nat) (dt : Duration)
    (original : (Invocation.wired q).Checked) (pos : 0 < dt.cycles) :
    UserBlock r Γ :=
  let site := original.periods n dt pos
  .emit (.external (.invoke (.periods q.callee n dt) site) site.value.duration site.value.use)

/-- A single closed invocation may be represented by a periodic service.
The original count is retained, including zero. No continuation, local
operation or loop preparation can disappear in this relation. -/
inductive Realizes : UserBlock r Γ → UserBlock r Γ → Prop where
  | wait : Realizes (.wait t) (.wait t)
  | pulse : Realizes (.pulse c d) (.pulse c d)
  | event (valid : ∀ op d u, e = .external op d u → ValidEffect op d u) :
      Realizes (.emit e) (.emit e)
  | stage (body : Realizes a x) : Realizes (.stage n a) (.stage n x)
  | located (body : Realizes a x) : Realizes (.located pos a) (.located pos x)
  | atTime (body : Realizes a x) : Realizes (.atTime t a) (.atTime t x)
  | offset (body : Realizes a x) : Realizes (.offset e t a) (.offset e t x)
  | seq (l : Realizes a x) (h : Realizes b y) : Realizes (.seq a b) (.seq x y)
  | par (l : Realizes a x) (h : Realizes b y) : Realizes (.par a b) (.par x y)
  | choice (l : Realizes a x) (h : Realizes b y) : Realizes (.choice p t a b) (.choice p t x y)
  | select (l : Realizes a x) (m : Realizes b y) (h : Realizes c z) :
      Realizes (.select s a b c) (.select s x y z)
  | loop (header : Realizes a x) (body : Realizes b y) :
      Realizes (.loop k t a b) (.loop k t x y)
  | periodic (q : Request r [] [] Γ) (n : Nat) (dt : Duration)
      (original : (Invocation.wired q).Checked) (pos : 0 < dt.cycles)
      (valid : ValidEffect (.invoke (.wired q) original) d u)
      (fits : ∃ out, (Block.loop (Γ := Γ) (.counted n) (some dt) (.wait (.fixed 0))
        (.emit (.external (UserOp.invoke (.wired q) original) d u))).structuredClock
          (fun _ => pure ()) false (.fixed 0) (.fixed 0) = .ok out) :
      Realizes (.loop (.counted n) (some dt) (.wait (.fixed 0))
        (.emit (.external (.invoke (.wired q) original) d u))) (repeated q n dt original pos)

private def checkEvent (e : UserEvent r Γ) :
    Except String (PLift (∀ op d u, e = .external op d u → ValidEffect op d u)) :=
  match e with
  | .external op d u => do
    let valid ← checkEffect op d u
    return ⟨by intro x y z h; cases h; exact valid.down⟩
  | .memory .. | .widthCall .. | .receive .. | .publish .. | .arm .. | .sync ..
  | .loadDA8 .. | .commitDA8 .. | .device .. | .stamp .. | .branch .. | .dynamicBranch ..
  | .loopStart .. | .loopEnd | .selectStart .. | .alternate | .join | .halt =>
    pure ⟨by intro _ _ _ h; contradiction⟩

private def counted (q : Request r [] [] Γ) (n : Nat) (dt : Duration)
    (original : (Invocation.wired q).Checked) (d : Duration) (u : ExecutionUse r) (t : Time Γ.schema) :
    Except String {z // Realizes (.loop (.counted n) (some dt) (.wait t)
      (.emit (.external (.invoke (.wired q) original) d u))) z} := do
  let op := UserOp.invoke (.wired q) original
  let valid ← checkEffect op d u
  if h : t = .fixed 0 then
    let raw := Block.loop (Γ := Γ) (.counted n) (some dt) (.wait (.fixed 0)) (.emit (.external op d u))
    match hc : raw.structuredClock (fun _ => pure ()) false (.fixed 0) (.fixed 0) with
    | .error e => throw e
    | .ok out =>
      if pos : 0 < dt.cycles then
        return ⟨repeated q n dt original pos, by
          subst t
          exact .periodic q n dt original pos valid.down ⟨out,hc⟩⟩
      else throw "counted period must be positive"
  else throw "unexpected periodic CALL header"

/-- Recognize the exact syntax of a closed periodic CALL at analysis,
including when the syntax was supplied directly. No repetition is unrolled. -/
def realize (p : UserBlock r Γ) : Except String {z // Realizes p z} :=
  match p with
  | .loop (.counted n) (some dt) (.wait t)
      (.emit (.external (.invoke (.wired (ps := []) (ts := []) q) original) d u)) =>
    counted q n dt original d u t
  | .wait _ => pure ⟨_,.wait⟩
  | .pulse .. => pure ⟨_,.pulse⟩
  | .emit e => do return ⟨_,.event (← checkEvent e).down⟩
  | .stage _ x => do return ⟨_,.stage (← realize x).property⟩
  | .located _ x => do return ⟨_,.located (← realize x).property⟩
  | .atTime _ x => do return ⟨_,.atTime (← realize x).property⟩
  | .offset _ _ x => do return ⟨_,.offset (← realize x).property⟩
  | .seq x y => do return ⟨_,.seq (← realize x).property (← realize y).property⟩
  | .par x y => do return ⟨_,.par (← realize x).property (← realize y).property⟩
  | .choice _ _ x y => do return ⟨_,.choice (← realize x).property (← realize y).property⟩
  | .select _ x y z => do
    return ⟨_,.select (← realize x).property (← realize y).property (← realize z).property⟩
  | .loop _ _ x y => do return ⟨_,.loop (← realize x).property (← realize y).property⟩

theorem Realizes.usage {x y : UserBlock r Γ} (h : Realizes x y) :
    ExecutionUse.region x = ExecutionUse.region y := by
  induction h with
  | periodic q n dt original _ valid fits =>
    have h := valid.1
    simp only [UserOp.summary,Except.ok.injEq] at h
    cases n <;> simp [repeated,Invocation.Checked.periods,ExecutionUse.region,h] <;> rfl
  | loop h b ih it =>
    rename_i k _
    cases k with
    | counted n => cases n <;> simp [ExecutionUse.region,ih,it]
    | _ => simp [ExecutionUse.region,ih,it]
  | _ => simp_all only [ExecutionUse.region]

theorem repeated_cursor (q : Request r [] [] Γ) (n : Nat) (dt d : Duration)
    (original : (Invocation.wired q).Checked) (pos : 0 < dt.cycles)
    (u : ExecutionUse r) (b : Binding Γ.schema) (origin now : Time Γ.schema)
    {check : UserOp r Γ → Except String Unit} {ret out}
    (ok : (Block.loop (Γ := Γ) (.counted n) (some dt) (.wait (.fixed 0))
      (.emit (.external (UserOp.invoke (.wired q) original) d u))).structuredClock check ret origin now = .ok out) :
    (out.cursor.eval b).cycles =
      ((repeated q n dt original pos).reference b (origin.eval b) (now.eval b)).cursor.cycles := by
  rw [Block.periodic_loop _ _ _ b ok]
  rfl

end CatSeq.Source.ControlIR

namespace CatSeq.Source
open RTMQ.IR Template
variable {r : Rig} {Γ : Scope} {E : Type}

private def Block.prepend (x : Block r Γ E) : Epochs r (Block r Γ E) → Epochs r (Block r Γ E)
  | .last y => .last (.seq x y)
  | .sync y c rest => .sync (.seq x y) c rest

private def Block.wrap (scope : Block r Γ E → Block r Γ E)
    (tail : Epochs r (Block r Γ E)) : Epochs r (Block r Γ E) → Epochs r (Block r Γ E)
  | .last x => (scope x).prepend tail
  | .sync x cut rest => .sync (scope x) cut (wrap scope tail rest)

/-- Stages and source spans label both sides of a synchronization. A
stage origin restarts in each epoch. Keep cuts inside rigid scopes visible
so the target rejects them rather than splicing a fork across epochs. -/
def Block.epochs (b : Block r Γ E) : Epochs r (Block r Γ E) :=
  go b (.last (.wait (.fixed 0)))
where
  go : Block r Γ E → Epochs r (Block r Γ E) → Epochs r (Block r Γ E)
    | .seq x y, tail => go x (go y tail)
    | .emit (.sync cut), tail => .sync (.wait (.fixed 0)) cut tail
    | .stage n x, tail => wrap (.stage n) tail (go x (.last (.wait (.fixed 0))))
    | .located pos x, tail => wrap (.located pos) tail (go x (.last (.wait (.fixed 0))))
    | x, tail => x.prepend tail

/-- Only cuts exposed along a sequence split epochs. A cut under a
rigid construct remains inside that construct for rejection by timed. -/
def Block.exposedCuts : Block r Γ E → List (EventSource r)
  | .seq a b => a.exposedCuts ++ b.exposedCuts
  | .stage _ x | .located _ x => x.exposedCuts
  | .emit (.sync c) => [c]
  | _ => []

def Epochs.cuts : Epochs r α → List (EventSource r)
  | .last _ => []
  | .sync _ c rest => c :: rest.cuts

private theorem Block.wrap_cuts (f : Block r Γ E → Block r Γ E)
    (rest x : Epochs r (Block r Γ E)) : (wrap f rest x).cuts = x.cuts ++ rest.cuts := by
  induction x with
  | last => cases rest <;> rfl
  | sync _ _ _ ih => simp only [wrap,Epochs.cuts,ih,List.cons_append]

private theorem Block.go_cuts (x : Block r Γ E) (rest : Epochs r (Block r Γ E)) :
    (epochs.go x rest).cuts = x.exposedCuts ++ rest.cuts := by
  induction x generalizing rest with
  | seq a b ha hb => simp only [epochs.go,exposedCuts,ha,hb,List.append_assoc]
  | stage _ _ ih | located _ _ ih =>
    simp only [epochs.go,exposedCuts,wrap_cuts,ih,Epochs.cuts,List.append_nil]
  | emit e => cases e <;> cases rest <;> rfl
  | _ => cases rest <;> rfl

theorem Block.epochs_cuts (x : Block r Γ E) : x.epochs.cuts = x.exposedCuts := by
  rw [epochs,go_cuts,Epochs.cuts,List.append_nil]

namespace Block

private abbrev Timeline (r : Rig) (Γ : Scope) (E : Type) := Epochs r (Trace r Γ Duration E)

private def prependRows (rows : List (Event r Γ E × Duration)) : Timeline r Γ E → Timeline r Γ E
  | .last a => .last {a with events := rows ++ a.events}
  | .sync a c rest => .sync {a with events := rows ++ a.events} c rest

/-- A continuation in the same epoch inherits the outer stage origin.
After any cut, both the entry and every enclosing origin restart at zero. -/
private def resumeAt (o : Duration) (next : Duration → Duration → Timeline r Γ E) :
    Timeline r Γ E → Timeline r Γ E
  | .last a => prependRows a.events (next o a.cursor)
  | .sync a c rest => .sync a c (resumeAt 0 next rest)

/-- Evaluate the unsplit source directly. Rigid constructs use the
independent lexical reference, including offset restoration and fork joins. -/
def timeline (b : Binding Γ.schema) (o t : Duration) : Block r Γ E → Epochs r (Trace r Γ Duration E)
  | .seq x y => resumeAt o (fun origin now => timeline b origin now y) (timeline b o t x)
  | .stage _ x => timeline b t t x
  | .located _ x => timeline b o t x
  | .emit (.sync cut) => .sync ⟨t,[]⟩ cut (.last ⟨0,[]⟩)
  | x => .last (x.reference b o t)

private def splitTrace (b : Binding Γ.schema) (o t : Duration) :
    Epochs r (Block r Γ E) → Timeline r Γ E
  | .last p => .last (p.reference b o t)
  | .sync p c tail => .sync (p.reference b o t) c (tail.map (·.reference b 0 0))

private theorem split_zero (b : Binding Γ.schema) (x : Epochs r (Block r Γ E)) :
    splitTrace b 0 0 x = x.map (·.reference b 0 0) := by cases x <;> rfl

private theorem prepend_resume (rows : List (Event r Γ E × Duration)) (o : Duration)
    (f : Duration → Duration → Timeline r Γ E) (xs : Timeline r Γ E) :
    resumeAt o f (prependRows rows xs) = prependRows rows (resumeAt o f xs) := by
  cases xs with
  | sync => rfl
  | last x =>
    simp only [prependRows,resumeAt]
    cases f o x.cursor <;> simp [List.append_assoc]

private theorem resume_assoc (o : Duration) (f g : Duration → Duration → Timeline r Γ E)
    (xs : Timeline r Γ E) :
    resumeAt o g (resumeAt o f xs) =
      resumeAt o (fun i t => resumeAt i g (f i t)) xs := by
  induction xs generalizing o with
  | last x => exact prepend_resume x.events o g _
  | sync _ _ _ ih => simp only [resumeAt,ih]

private theorem resume_final (o : Duration) (xs : Timeline r Γ E) :
    resumeAt o (fun _ t => .last ⟨t,[]⟩) xs = xs := by
  induction xs generalizing o with
  | last => simp [resumeAt,prependRows]
  | sync _ _ _ ih => simp only [resumeAt,ih]

private theorem split_prepend (b : Binding Γ.schema) (o t : Duration)
    (x : Block r Γ E) (tail : Epochs r (Block r Γ E)) :
    splitTrace b o t (x.prepend tail) = prependRows (x.reference b o t).events
      (splitTrace b o (x.reference b o t).cursor tail) := by cases tail <;> rfl

private theorem split_wrap (b : Binding Γ.schema) (o t inner : Duration)
    (f : Block r Γ E → Block r Γ E) (tail xs : Epochs r (Block r Γ E))
    (enter : ∀ x, (f x).reference b o t = x.reference b inner t)
    (reset : ∀ x, (f x).reference b 0 0 = x.reference b 0 0) :
    splitTrace b o t (wrap f tail xs) =
      resumeAt o (fun i u => splitTrace b i u tail) (splitTrace b inner t xs) := by
  induction xs generalizing o t inner with
  | last => rw [wrap,split_prepend,enter,splitTrace,resumeAt]
  | sync a c rest ih =>
    rw [wrap,splitTrace,splitTrace,resumeAt,enter,← split_zero,← split_zero]
    exact congrArg (Epochs.sync _ c) (ih 0 0 0 reset)

private theorem split_empty (b : Binding Γ.schema) (i u : Duration) :
      splitTrace (E := E) (r := r) b i u (.last (.wait (.fixed 0))) = .last ⟨u,[]⟩ := by
    rw [splitTrace,reference,Time.eval_fixed]
    rw [show u + 0 = u from congrArg Duration.mk (Int.add_zero u.cycles)]

private theorem go_timeline (b : Binding Γ.schema) (o t : Duration)
    (x : Block r Γ E) (tail : Epochs r (Block r Γ E)) :
    splitTrace b o t (epochs.go x tail) =
      resumeAt o (fun i u => splitTrace b i u tail) (x.timeline b o t) := by
  induction x generalizing o t tail with
  | seq a c ia ic =>
    rw [epochs.go,ia,timeline,resume_assoc]
    simp only [ic]
  | stage name x ih =>
    rw [epochs.go,split_wrap b o t t (Block.stage name) _ _ (fun _ => rfl) (fun _ => rfl),ih,timeline]
    simp only [split_empty,resume_final]
  | located pos x ih =>
    rw [epochs.go,split_wrap b o t o (Block.located pos) _ _ (fun _ => rfl) (fun _ => rfl),ih,timeline]
    simp only [split_empty,resume_final]
  | emit e =>
    cases e <;> first | exact split_prepend b o t _ _ | skip
    rw [epochs.go,splitTrace,reference,Time.eval_fixed,timeline,resumeAt,resumeAt,← split_zero]
    rw [show t + 0 = t from congrArg Duration.mk (Int.add_zero t.cycles)]
    cases splitTrace b 0 0 tail <;> rfl
  | _ => exact split_prepend b o t _ _

theorem epochs_timeline (x : Block r Γ E) (b : Binding Γ.schema) :
    x.epochs.map (·.reference b 0 0) = x.timeline b 0 0 := by
  rw [epochs,← split_zero,go_timeline]
  simp only [split_empty,resume_final]

end Block

/-- A placement for each source epoch, connected by the actual cut and
intermediate states. Only the final placement escapes to the installer. -/
inductive Epochs.Execution (step : α → β → S → S → Prop)
    (advance : β → EventSource r → S → S → Prop) : Epochs r α → β → S → S → Prop where
  | last : step x a s t → Execution step advance (.last x) a s t
  | sync : step x a s u → advance a cut u v → Execution step advance tail z v t →
      Execution step advance (.sync x cut tail) z s t

namespace ControlIR

/-- A composable, exact epoch prefix. A neighbouring register operation
can close this prefix without asking another pass to reparse its source. -/
structure Stream (p : Block r Γ E) where
  private mk ::
  apply : Epochs r (Block r Γ E) → Epochs r (Block r Γ E)
  exactChain : ∀ tail, apply tail = Block.epochs.go p tail

namespace Stream

def atom (p : Block r Γ E) : Stream p := ⟨Block.epochs.go p,fun _ => rfl⟩

def append {x y : Block r Γ E} (a : Stream x) (b : Stream y) : Stream (.seq x y) :=
  ⟨fun tail => a.apply (b.apply tail),by intro tail; rw [a.exactChain,b.exactChain]; rfl⟩

def stage {x : Block r Γ E} (n : String) (a : Stream x) : Stream (.stage n x) :=
  ⟨fun tail => Block.wrap (.stage n) tail (a.apply (.last (.wait (.fixed 0)))),
    by intro tail; rw [a.exactChain]; rfl⟩

def located {x : Block r Γ E} (pos : Span) (a : Stream x) : Stream (.located pos x) :=
  ⟨fun tail => Block.wrap (.located pos) tail (a.apply (.last (.wait (.fixed 0)))),
    by intro tail; rw [a.exactChain]; rfl⟩

def chain {p : Block r Γ E} (a : Stream p) := a.apply (.last (.wait (.fixed 0)))

theorem source {p : Block r Γ E} (a : Stream p) : a.chain = p.epochs := a.exactChain _

theorem timeline {p : Block r Γ E} (a : Stream p) (b : Binding Γ.schema) :
    a.chain.map (·.reference b 0 0) = p.timeline b 0 0 := by
  rw [a.source,p.epochs_timeline]

end Stream

theorem Timed.admitted {p : Block r Γ E} (t : Timed p) : timed p = .ok t := by
  unfold timed
  split
  · rename_i c h
    have eq := t.analyzed.symm.trans h
    cases eq
    rw [dite_eq_left t.unbroken]
  · rename_i e h
    rw [t.analyzed] at h
    contradiction

/-- Each epoch is checked at logical zero, including the empty epochs
before, after and between cuts. Only the actual exit of its consumer can
establish the next entry. The continuation receives the original cut. -/
def runEpochs {S A Y : Type}
    (emit : ∀ {p : Block r Γ E}, Timed p → S → Except String A)
    (advance : A → EventSource r → Except String S)
    (finish : A → Y) (join : A → EventSource r → Y → Y)
    (chain : Epochs r (Block r Γ E)) (entry : S)
    (context : Block r Γ E → String → String := fun _ => id) : Except String Y :=
  match chain with
  | .last p => do
    let a ← emit (← (timed p).mapError (context p)) entry
    return finish a
  | .sync p cut tail => do
    let a ← emit (← (timed p).mapError (context p)) entry
    let next ← advance a cut
    return join a cut (← runEpochs emit advance finish join tail next context)

end ControlIR

/-- A source-only predicate for the identity case of periodic recognition. -/
def Block.Free (ok : E → Prop) : Block r Γ E → Prop
  | .emit (.external op ..) => ok op
  | .loop .. => False
  | .seq x y | .par x y | .choice _ _ x y => x.Free ok ∧ y.Free ok
  | .select _ x y z => x.Free ok ∧ y.Free ok ∧ z.Free ok
  | .stage _ x | .located _ x | .offset _ _ x | .atTime _ x => x.Free ok
  | _ => True

abbrev Block.LoopFree (x : Block r Γ E) := x.Free (fun _ => True)
abbrev Block.Direct (x : Block r Γ E) := x.Free (fun _ => False)

theorem Block.Direct.loopFree {x : Block r Γ E} (h : x.Direct) : x.LoopFree := by
  induction x <;> simp_all [Block.LoopFree,Block.Direct,Block.Free]
  case emit e => cases e <;> simp [Block.Free]

theorem ControlIR.Realizes.stable {x y : UserBlock r Γ} (h : Realizes x y)
    (p : x.LoopFree) : x = y := by
  induction h <;> simp_all [Block.LoopFree,Block.Free]

private theorem Block.wrap_last {f : Block r Γ E → Block r Γ E} {a b : Epochs r (Block r Γ E)}
    {z : Block r Γ E} (h : wrap f b a = .last z) :
    ∃ x y, a = .last x ∧ b = .last y ∧ z = .seq (f x) y := by
  cases a <;> cases b <;> simp_all [wrap,prepend]

variable {allowed : E → Prop}

private theorem Block.prepend_free {a z : Block r Γ E} {tail : Epochs r (Block r Γ E)}
    (h : a.prepend tail = .last z) (free : z.Free allowed) :
    a.Free allowed ∧ ∃ y, tail = .last y ∧ y.Free allowed := by
  cases tail with
  | sync => contradiction
  | last t => cases h; exact ⟨free.1,t,rfl,free.2⟩

private theorem Block.go_free {a z : Block r Γ E} {tail : Epochs r (Block r Γ E)}
    (h : epochs.go a tail = .last z) (free : z.Free allowed) :
    a.Free allowed ∧ ∃ y, tail = .last y ∧ y.Free allowed := by
  induction a generalizing tail z with
  | seq x y left right =>
    obtain ⟨hx,b,hb,fb⟩ := left h free
    obtain ⟨hy,h⟩ := right hb fb
    exact ⟨⟨hx,hy⟩,h⟩
  | stage n x ih | located n x ih =>
    rw [epochs.go] at h
    obtain ⟨l,t,hl,ht,rfl⟩ := wrap_last h
    exact ⟨(ih hl free.1).1,t,ht,free.2⟩
  | emit e => cases e <;> first | contradiction | exact prepend_free h free
  | _ => exact prepend_free h free

theorem Block.free_of_epoch {a z : Block r Γ E} (h : a.epochs = .last z)
    (free : z.Free allowed) : a.Free allowed := (go_free h free).1


namespace ControlIR

/-- Only a unit result can rule out an escaping handle by type alone. -/
class Result (α : Type) where
  closed : Option (PLift (α = Unit))

instance (priority := low) : Result α := ⟨none⟩
instance : Result Unit := ⟨some ⟨rfl⟩⟩

/-- A register frame sees the same clocked streams as domain placement.
The emitter cannot classify leaves, split a stream or change child exits. -/
inductive Part : Block r Γ E → ExitDemand → Type where
  | timed (span : Stream b) : Part b k
  | leaf (node : Layout b k) : Part b k
  | seq (demand : SuffixExit y k exit) (left : Part x exit) (right : Part y k) : Part (.seq x y) k
  | stage (inner : Part x k) : Part (.stage n x) k
  | located (inner : Part x k) : Part (.located pos x) k
  | monitor (node : Layout (.seq (.emit (.arm box)) (.seq b (.emit (.sync (.message box))))) k)
      (body : Part b .drain) :
      Part (.seq (.emit (.arm box)) (.seq b (.emit (.sync (.message box))))) k
  | choice (node : Layout (.choice policy test x y) k) (demand : ArmExit policy k exit)
      (yes : Part x exit) (no : Part y exit) :
      Part (.choice policy test x y) k
  | select (node : Layout (.select src a b c) k) (edge : Part a k)
      (message : Part b k) (conflict : Part c k) : Part (.select src a b c) k
  | loop (node : Layout (.loop kind period prep body) k) (req : LoopObligations)
      (demand : LoopExits prep body kind period k req) (header : Part prep .deadline) (iteration : Part body req.bodyExit) :
      Part (.loop kind period prep body) k

/-- Shell actions have no clock stream. Control and returning services
use the identical grouping pass. No group crosses an operational leaf. -/
private def Layout.group (extra : E → Needs) (clocked : Bool)
    {p : Block r Γ E} {k : ExitDemand} (tree : Layout p k) : Part p k :=
  match tree with
  | .seq _ demand x y =>
    match x.group extra clocked, y.group extra clocked with
    | .timed a, .timed b => .timed (a.append b)
    | a,b => .seq demand a b
  | .stage (n := n) x =>
    match x.group extra clocked with
    | .timed a => .timed (a.stage n)
    | a => .stage a
  | .located (span := pos) x =>
    match x.group extra clocked with
    | .timed a => .timed (a.located pos)
    | a => .located a
  | node@(.monitor _ x) => .monitor node (x.group extra clocked)
  | node@(.choice _ demand x y) => .choice node demand (x.group extra clocked) (y.group extra clocked)
  | node@(.select x y z) => .select node (x.group extra clocked) (y.group extra clocked) (z.group extra clocked)
  | node@(.loop req demand x y) => .loop node req demand (x.group extra clocked) (y.group extra clocked)
  | node@.wait | node@.pulse | node@.event | node@(.par ..) | node@(.offset ..) | node@(.atTime ..) =>
    if clocked && !(node.needs extra).localState then .timed (Stream.atom _) else .leaf node

structure FramePlan (p : Block r Γ E) (clocked : Bool := true) where
  private mk ::
  root : Part p .drain

def Region.shell {p : Block r Γ E} {extra : E → Needs} (c : Region extra p) : FramePlan p false :=
  ⟨c.structurePlan.group extra false⟩

def Region.frame {p : Block r Γ E} {extra : E → Needs} (c : Region extra p)
    (msg := "no common placement for region") : Except String (FramePlan p) := do
  c.requirements.checkFrame msg
  return ⟨c.structurePlan.group extra true⟩

/-- Only a declaration with no possible consumer can disappear. A program
containing any operational cell access retains its entire register frame.
A shot result, explicit resources or a cold ABI can also expose cells. -/
def userNeeds : UserOp r Γ → Needs
  | .word .. => {localState := true}
  | .invoke q site => Transport.needs q site
  | .compound .. => {projection := true}

/-- A provider leaf owns no caller frame, nested return or compound
entry contract. Keep the rejection reason with the entry classification. -/
def leafError (op : UserOp r Γ) : String :=
  if (userNeeds op).localState then "leaf CALL has no local register frame"
  else if op matches .compound .. then "compound requires a device entry contract"
  else "nested CALL requires an explicit continuation"

private def operational : UserOp r Γ → Needs
  | .word (.declare ..) => {}
  | e => userNeeds e

inductive Omission : UserBlock r Γ → UserBlock r Γ → Prop where
  | same : Omission x x
  | declaration : Omission (.emit (.external (.word (.declare c v)) 0 u)) (.wait (.fixed 0))
  | seq : Omission a x → Omission b y → Omission (.seq a b) (.seq x y)
  | par : Omission a x → Omission b y → Omission (.par a b) (.par x y)
  | stage : Omission a x → Omission (.stage n a) (.stage n x)
  | located : Omission a x → Omission (.located pos a) (.located pos x)
  | offset : Omission a x → Omission (.offset early d a) (.offset early d x)
  | atTime : Omission a x → Omission (.atTime d a) (.atTime d x)

theorem Omission.stable {p q : UserBlock r Γ} (h : Omission p q) (direct : p.Direct) : p = q := by
  induction h <;> simp_all [Block.Direct,Block.Free]

theorem Omission.cuts {p q : UserBlock r Γ} (h : Omission p q) :
    q.exposedCuts = p.exposedCuts := by
  induction h <;> simp_all [Block.exposedCuts]

def visible (row : Event r Γ (UserOp r Γ) × Duration) : Bool :=
  !(row.1 matches .external (.word (.declare ..)) ..)

theorem Omission.reference {p q : UserBlock r Γ} (h : Omission p q)
    (b : Binding Γ.schema) (o t : Duration) :
    (q.reference b o t).cursor = (p.reference b o t).cursor ∧
    (q.reference b o t).events.filter visible = (p.reference b o t).events.filter visible := by
  induction h generalizing o t with
  | same => exact ⟨rfl,rfl⟩
  | declaration => simp [Block.reference,visible]
  | _ => simp_all [Block.reference,List.filter_append]

def observed (t : Trace r Γ Duration (UserOp r Γ)) :=
  {t with events := t.events.filter visible}

private theorem observe_prepend (rows : List (Event r Γ (UserOp r Γ) × Duration))
    (xs : Epochs r (Trace r Γ Duration (UserOp r Γ))) :
    (Block.prependRows rows xs).map observed =
      Block.prependRows (rows.filter visible) (xs.map observed) := by
  cases xs <;> simp [Block.prependRows,Epochs.map,observed,List.filter_append]

private theorem observe_resume (o : Duration)
    (f : Duration → Duration → Epochs r (Trace r Γ Duration (UserOp r Γ)))
    (xs : Epochs r (Trace r Γ Duration (UserOp r Γ))) :
    (Block.resumeAt o f xs).map observed =
      Block.resumeAt o (fun i t => (f i t).map observed) (xs.map observed) := by
  induction xs generalizing o with
  | last x => exact observe_prepend x.events _
  | sync _ _ _ ih => simp only [Block.resumeAt,Epochs.map,ih]

theorem Omission.timeline {p q : UserBlock r Γ} (h : Omission p q)
    (b : Binding Γ.schema) (o t : Duration) :
    (q.timeline b o t).map observed = (p.timeline b o t).map observed := by
  induction h generalizing o t with
  | same => rfl
  | seq l r il ir =>
    rw [Block.timeline,Block.timeline,observe_resume,observe_resume,il]
    simp only [ir]
  | stage _ ih | located _ ih => exact ih _ _
  | declaration => simp [Block.timeline,Epochs.map,observed,Block.reference,visible]
  | par l r _ _ =>
    obtain ⟨cursor,events⟩ := (l.par r).reference b o t
    simp only [Block.timeline,Epochs.map,observed,cursor,events]
  | @offset _ _ early d l _ =>
    obtain ⟨cursor,events⟩ := (l.offset (early := early) (d := d)).reference b o t
    simp only [Block.timeline,Epochs.map,observed,cursor,events]
  | @atTime _ _ d l _ =>
    obtain ⟨cursor,events⟩ := (l.atTime (d := d)).reference b o t
    simp only [Block.timeline,Epochs.map,observed,cursor,events]

/-- Retain the validated identity of each dropped declaration. -/
private structure Projected (p : UserBlock r Γ) where
  body : UserBlock r Γ
  justified : Omission p body
  names : List (Cell r)

private def Layout.omit {p : UserBlock r Γ} {k : ExitDemand} (tree : Layout p k) :
    Projected p :=
  match tree with
  | .event (e := .external (.word (.declare c _)) d _) =>
    if h : d = 0 then ⟨_,h ▸ Omission.declaration,[c]⟩ else ⟨_,.same,[]⟩
  | .seq _ _ a b =>
    let x := a.omit
    let y := b.omit
    ⟨_,.seq x.justified y.justified,x.names ++ y.names⟩
  | .par a b =>
    let x := a.omit
    let y := b.omit
    ⟨_,.par x.justified y.justified,x.names ++ y.names⟩
  | .stage a => let x := a.omit; ⟨_,.stage x.justified,x.names⟩
  | .located a => let x := a.omit; ⟨_,.located x.justified,x.names⟩
  | .atTime a => let x := a.omit; ⟨_,.atTime x.justified,x.names⟩
  | .offset a => let x := a.omit; ⟨_,.offset x.justified,x.names⟩
  | _ => ⟨_,.same,[]⟩

/-- The output must be the actual projection of the admitted layout.
No operational cell use can coexist with an omitted declaration. -/
inductive Authorized (p : UserBlock r Γ) (retain : Bool) (active : BoardId r → Bool) :
    UserBlock r Γ → Prop where
  | unchanged : Authorized p retain active p
  | omitted (c : Region userNeeds p) (allowed : retain = false)
      (unused : (c.structurePlan.needs operational).localState = false)
      (unique : c.structurePlan.omit.names.Nodup)
      (members : c.structurePlan.omit.names.all (fun cell => active cell.board) = true) :
      Authorized p retain active c.structurePlan.omit.body

theorem Authorized.trace {p q : UserBlock r Γ} {retain active} (h : Authorized p retain active q) :
    Omission p q := by
  cases h with
  | unchanged => exact .same
  | omitted c _ _ _ _ => exact c.structurePlan.omit.justified

theorem Authorized.retained {p q : UserBlock r Γ} {active} (h : Authorized p true active q) :
    p = q := by cases h <;> first | rfl | contradiction

inductive Execution (p : UserBlock r Γ) (retain : Bool) (active : BoardId r → Bool) where
  | scheduled (body : UserBlock r Γ) (auth : Authorized p retain active body) (stream : Stream body)
  | framed (frame : FramePlan p)

def Region.execution {p : UserBlock r Γ} (c : Region userNeeds p)
    (scheduled : Bool) (retain : Bool) (active : BoardId r → Bool) : Except String (Execution p retain active) := do
  if scheduled && c.requirements.localState then
    if allowed : retain = false then
      if unused : (c.structurePlan.needs operational).localState = false then
        let out := c.structurePlan.omit
        if unique : out.names.Nodup then
          if members : out.names.all (fun cell => active cell.board) then
            return .scheduled out.body (.omitted c allowed unused unique members) (Stream.atom _)
          else throw "local outside synchronization domain"
        else throw "duplicate local declaration"
  let root := c.structurePlan.group userNeeds true
  if scheduled then
    if let .timed span := root then return .scheduled p .unchanged span
  c.requirements.checkFrame "no common placement for region"
  return .framed ⟨root⟩

end ControlIR

end CatSeq.Source

namespace CatSeq.Source
open RTMQ.IR
variable {r : Rig} {Γ : Scope}

/-- Return an operational frame only when the source needs one. A
register transfer alone does not select another fixed-body interpreter.
The plan keeps the original scope, including continuation result slots. -/
inductive ProviderPlan (body : Body r Γ ts) : Option (BoardId r) → Type where
  | timed (clock : ControlIR.Timed body.region) : ProviderPlan body owner
  | frame (group : ControlIR.FramePlan body.region) (uniform : Bool) : ProviderPlan body (some i)

private def uniformReturn {region : Block r Γ} {exit : ExitDemand}
    (tree : ControlIR.Layout region exit) : Bool :=
  match tree with
  | .seq _ _ a b | .par a b | .choice _ _ a b => uniformReturn a && uniformReturn b
  | .stage a | .located a | .offset a => uniformReturn a
  | .loop .. => false
  | .wait | .pulse | .event | .monitor .. | .select .. | .atTime .. => true

def Body.provider (body : Body r Γ ts) (name : String) (owner : Option (BoardId r)) :
    Except String (ProviderPlan body owner) :=
  (body.checkDataflow (owner.map Fin.val)).bind fun control =>
  match owner with
  | none => do return .timed (← body.fixedPlan name)
  | some _ => do
    let msg := "unsupported entry effect or timing scope"
    if control.requirements.localState then
      return .frame (← control.frame msg) (uniformReturn control.structurePlan)
    control.requirements.checkFrame msg
    return .timed (← body.fixedPlan name)

theorem Body.provider_clock {body : Body r Γ ts} {name clk}
    (ok : body.provider name none = .ok (.timed clk)) : body.fixedPlan name = .ok clk := by
  unfold provider at ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨_,fixed,ok⟩ := Block.bind_ok ok
  cases ok
  exact fixed

end CatSeq.Source
