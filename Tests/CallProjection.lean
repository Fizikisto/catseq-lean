import Conversion.CatSeqToRTMQ.Func.RTArithmetic
import RTMQ.Checker.Nested
import Pipeline.RTMQ.Parameters
import CatSeq.DSL.RTDef

namespace Tests.CallProjection
open CatSeq CatSeq.Source RTMQ.Spec RTMQ.IR RTMQ.Lowering IslandChecker

private abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩, ⟨.rwg .full,0,fun _ => 0⟩]⟩
private abbrev P := CompileM rack
private def first : TtlOut rack := .master 0 rfl 0
private def other : TtlOut rack := .rwg 1 .full rfl 1
private def rf : RfChan rack := .onPort 1 .full 0 (passFactor := 2)

rtdef pair := fun (enabled : .bit) => do
  Builder.choose (.flag enabled)
    (do par
        | first.pulse 2·us
        | other.pulse 2·us)
    (wait 1·us)

rtdef pureWait (firstWait : Duration) : Callable rack [("flag",.bit)] [] := fun (flag : .bit) => do
  wait 1·us
  Builder.choose (.flag flag) (wait firstWait) (wait 2·us)
  wait 3·us

rtdef delayedChoice := fun (flag : .bit) => do
  wait 1·us
  stage "decision" do
    Builder.choose (.flag flag) (wait 1·us) (do wait 2·us; first.high)
  wait 1·us
  first.low
  wait 1·us

rtdef twoChoices (inside : Bool) := fun (flag : .bit) => do
  let chooseOnce := Builder.choose (r := rack) (.flag flag) first.high first.low
  if inside then Builder.choose (.flag flag) chooseOnce (wait 1·us)
  else do chooseOnce; chooseOnce

rtdef forkChoice (decisionFirst crosses : Bool) := fun (flag : .bit) => do
  let decision := Builder.choose (.flag flag) (do wait 1·us; first.high) first.low
  if decisionFirst then
    par
    | decision
    | do
      if !crosses then wait 2·us
      other.high
  else
    par
    | do wait 2·us; other.high
    | do
      if !crosses then wait 3·us
      decision
  wait 3·us

rtdef offsetChoice (scenario : Nat) := fun (flag : .bit) => do
  let decision := Builder.choose (.flag flag) (do wait 1·us; first.high) first.low
  match scenario with
  | 0 =>
    lag 2·us do other.high
    decision
  | 1 =>
    wait 2·us
    decision
    lead 2·us do other.high
  | 2 =>
    wait 2·us
    Builder.choose (.flag flag) (lead 1·us do first.high) (lag 2·us do first.low)
  | 3 =>
    wait 2·us
    decision
    parAll [(lead 2·us do other.high),wait 1·us]
  | 4 =>
    let before := lag 2·us do other.high
    parAll [before *> decision,wait 1·us]
  | 5 =>
    wait 2·us
    Builder.choose (.flag flag) (wait 1·us) (lag 2·us do first.low)
  | _ =>
    lag 1·us do other.high
    wait 1·us
    Builder.choose (.flag flag) (do wait 1·us; lead 1·us do first.high) (wait 1·us)
    wait 1·us
    lead 1·us do other.low

private abbrev masters : Rig := ⟨#[⟨.master,0,fun _ => 0⟩, ⟨.master,0,fun _ => 0⟩]⟩

rtdef sampleDecision := do
  wait 1·us
  discard (Builder.readGpioInput (0 : BoardId masters))
  discard (Builder.readGpioInput (1 : BoardId masters))
  discard (Builder.readGpioInput (0 : BoardId masters))
  (TtlOut.master (0 : BoardId masters) rfl 3).high
  Builder.choose (.gpio (1 : BoardId masters)) (wait 1·us) (wait 1·us)

rtdef extraChoice (parallel : Bool) := fun (flag : .bit) => do
  let a := Builder.choose (.flag flag) first.high first.low
  let b := Builder.choose (.flag flag) other.high other.low
  if parallel then
    par
    | a
    | b
  else Builder.choose (.flag flag) (wait 1·us) b

rtdef carrier (c : RfChan r) := fun (f : .frequency, a : .amplitude) => do
  c.set f a
  wait 1·us

rtdef carrierPatch (reset : Bool) := fun (f : .frequency, a : .amplitude) => do
  rf.set f a
  wait 1·us
  rf.update {phaseReset? := some reset}
  wait 1·us

rtdef cross := fun (f : .frequency) => do
  first.high
  rf.set f 0.1·FS
  return f

rtdef localOnly := do
  Builder.choose (.gpio (0 : BoardId rack)) other.high other.low

rtdef splitTone := fun (x : .bit) => do
  Builder.choose (.flag x) (rf.set 2·MHz 0.15·FS) (rf.set 3·MHz 0.15·FS)
  rf.rampFreqTo 4·MHz 1·us

rtdef identityBit : Callable rack [("x",.bit)] [.bit] :=
  fun (x : .bit) => do return x

rtdef sumCode : Callable ⟨#[]⟩ [("n",.index)] [.dac] :=
  fun (n : .index) => do return Expr.encode .dacLow (.binary .addIndex n (.lit 3))

rtdef indexCode : Callable ⟨#[]⟩ [("n",.index)] [.dac] :=
  fun (n : .index) => do return Expr.encode .dacLow n

private def nested (out : TtlOut rack) :=
  identityBit.thenDo fun bit => out.set bit

open RTMQ.Lowering.Call

private def provider := (do
  let fs ← ((nested first).library 0).toOption
  let lib ← compileRTFunc fs 2 0 0
  let (entry,_) ← lib.callTarget? 1
  return (entry,lib.blocks) : Option (Nat × Array LinkBlock))

private def pin : Flag.Operand 1 :=
  ⟨[], .xp 1 0, fun s h _ => ⟨s,Preparation.Exec.nil h,rfl⟩⟩

private def tail : List Instr :=
  [.clo ptrAddr 5 .pause,.nop .hold,.amk ptrAddr (.xp 2 0) (.csr lnkAddr) .pause] ++
  setupCode 8 ++ [.clo ptrAddr 4 .pause,.clo ptrAddr 12 .pause] ++ Flag.prepare 1 pin.code ++
  [(Flag.commit pin.bits),.nop .next,.nop .next,.nop .next] ++ epilogWords 8

private def altTail : List Instr :=
  [.clo ptrAddr 7 .pause,.nop .hold] ++ loadWord 2 1 ++
  [Instr.amk ptrAddr (.xp 2 0) (.csr lnkAddr) .pause] ++ setupCode 8 ++
  [.clo ptrAddr 4 .pause,.clo ptrAddr 14 .pause] ++ Flag.prepare 1 pin.code ++
  [(Flag.commit pin.bits),.nop .next,.nop .next,.nop .next] ++ epilogWords 8

private def binary (x : Word) (e : Nat) (bs : Array LinkBlock) : Option (Array Word × Nat) := do
  let client : Array LinkBlock := #[⟨literalArgWords [x],.call e 1⟩,⟨[],.haltHold⟩]
  let (sym,im) ← linkProgram (client ++ bs)
  let stop ← sym.entryPc[1]?
  return (im,stop)

def resultImage (x : Bool) : Option (Array Word × Nat) := do
  let (entry,bs) ← provider
  let [arg] ← ((Source.request (nested first).callee x).words []).toOption | none
  binary arg entry bs

/-- The provider is definitionally independent of the runtime argument. -/
private def compiled := provider.get (by decide +kernel)
/-- Replace the leaf block, preserving all compiler-produced wrapper
blocks. Both the outer CALL and its continuation now require relocation. -/
private def altBlocks := compiled.2.set! 0 ⟨loadWord 2 1,.retLnk⟩

private def front (bs : Array LinkBlock) (x : Word) : Array LinkBlock :=
  #[⟨literalArgWords [x],.call compiled.1 1⟩,⟨[],.haltHold⟩] ++ bs

private theorem link_generic (x : Word) (bs : Array LinkBlock) (addr : BitVec 20) (rest : List Instr)
    (first : let t := buildSymTab (front bs 0); (0 < t.totalWords && t.totalWords ≤ ichCapacity) = true)
    (pc : (buildSymTab (front bs 0)).entryPc[1]? = some 3)
    (call : resolveTerm (buildSymTab (front bs 0)) 2 (.call compiled.1 1) = some [.clo ptrAddr addr .pause])
    (emit : linkerEmit (buildSymTab (front bs 0)) 3 (⟨[],.haltHold⟩::bs.toList) =
      some (rest.map encode)) :
    binary x compiled.1 bs = some (((literalArgWords [x] ++ (Instr.clo ptrAddr addr .pause :: rest)).map encode).toArray,3) := by
  have syms : buildSymTab (front bs x) = buildSymTab (front bs 0) := by
    apply buildSymTab_congr
    simp [front,literalArgWords,LinkBlock.wordCount,loadWord]
  unfold binary linkProgram
  change (do
    let sym := buildSymTab (front bs x)
    let (s,im) ← (do
      guard (0 < sym.totalWords && sym.totalWords ≤ ichCapacity)
      return (sym,(← linkerEmit sym 0 (front bs x).toList).toArray))
    let stop ← s.entryPc[1]?
    return (im,stop)) = _
  rw [syms]
  let tab := buildSymTab (front bs 0)
  change (0 < tab.totalWords && tab.totalWords ≤ ichCapacity) = true at first
  change tab.entryPc[1]? = some 3 at pc
  change resolveTerm tab 2 (.call compiled.1 1) = _ at call
  change linkerEmit tab 3 _ = _ at emit
  have list : (front bs x).toList =
      ⟨literalArgWords [x],.call compiled.1 1⟩ :: ⟨[],.haltHold⟩ :: bs.toList := by simp [front]
  change (do
    let (s,im) ← (do
      guard (0 < tab.totalWords && tab.totalWords ≤ ichCapacity)
      return (tab,(← linkerEmit tab 0 (front bs x).toList).toArray))
    let stop ← s.entryPc[1]?
    return (im,stop)) = _
  rw [list,linkerEmit]
  have valid : bodyAllowed (literalArgWords [x]) = true := rfl
  rw [valid]
  rw [show 0+(literalArgWords [x]).length = 2 from rfl,call,
    show 0+(LinkBlock.mk (literalArgWords [x]) (.call compiled.1 1)).wordCount = 3 from rfl,emit]
  simp [first,guard,pc]

private theorem link_eq (x : Word) :
    binary x compiled.1 compiled.2 = some (((literalArgWords [x] ++ tail).map encode).toArray,3) :=
  link_generic x compiled.2 5 tail.tail (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The opt-in shared-arithmetic lowering of the one-word identity
can fill the same library slot. No input value is used for specialization. -/
private def shared : Option (Nat × Array LinkBlock) := do
  let leaf ← (identityBit.compileShared .master).toOption
  let fs ← ((nested first).library 0).toOption
  let lib ← compileRTFunc (fs.set! 0 leaf) 2 0 0
  let (entry,_) ← lib.callTarget? 1
  return (entry,lib.blocks)

theorem shared_link (x : Word) :
    (shared.bind fun p => binary x p.1 p.2) =
      some (((literalArgWords [x] ++ tail).map encode).toArray,3) := by
  let blocks := shared.get (by decide +kernel)
  have h : shared = some blocks := (Option.some_get _).symm
  have target : blocks.1 = compiled.1 := by decide +kernel
  rw [h,Option.bind_some,target]
  exact link_generic x blocks.2 5 tail.tail (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem resultImage_eq (x : Bool) : resultImage x =
    some (((literalArgWords [if x then 1 else 0] ++ tail).map encode).toArray,3) := by
  have typed : ((Source.request (nested first).callee x).words []).toOption = some [if x then 1 else 0] := rfl
  have compiledAt : provider = some compiled := by
    exact (Option.some_get _).symm
  unfold resultImage
  rw [compiledAt,typed]
  exact link_eq _

private theorem layout (x : Word) :
    Flag.Layout (((literalArgWords [x] ++ tail).map encode).toArray) 5 4 12 8 1 pin := by
  constructor
  · intro i h; simp [Call.setupCode,prologWords] at h
    rcases i with _|_|_|_|_|i <;> first | rfl | omega
  · rfl
  · rfl
  · intro i h; simp [Flag.prepare,pin] at h
    rcases i with _|_|_|_|i <;> first | rfl | omega
  · rfl
  · intro i h;simp at h;rcases i with _|_|_|i <;> first | rfl | omega
  · intro i h;simp [epilogWords] at h;rcases i with _|_|_|i <;> first | rfl | omega
  · decide
  · decide

/-- One linked provider, arbitrary input bit and live caller frame. -/
theorem nested_contract (x : Bool) (s : Master.State) (pc : s.pc = 0)
    (input : Pulse.Input 1 s) (space : s.stk.toNat+42 < 4096) :
    ∃ im stop, resultImage x = some (im,stop) ∧
      ∃ v, (∃ n, runImage im n s = some v) ∧ v.pc = stop ∧
        v.wallClock = s.wallClock+67 ∧ v.stk = s.stk ∧
        kernelValues v = kernelValues s ∧ CallerFrame s.stk.toNat 8 s v ∧
        v.ext.board = Flag.record s.ext.board (s.wallClock+51) 1 (if x then 1 else 0) ∧
        Call.Ready v ∧ v.stkReadReadyAt ≤ v.wallClock ∧ v.stkWriteReadyAt ≤ v.wallClock ∧
        Deadlines s v v.wallClock ∧ v.gloStaged = none ∧ v.ext.sent = s.ext.sent ∧
        v.cursor = s.cursor ∧ Preserves s v (Flag.clobbers (s.stk.toNat+8)) := by
  let word : Word := if x then 1 else 0
  let im := ((literalArgWords [word] ++ tail).map encode).toArray
  have service : Identity im 4 MasterState := identity_leaf (by decide) rfl
  have arg : EncodedAt im s.pc (literalArgWords [word]) := by
    rw [pc]
    intro i hi
    simp [literalArgWords,loadWord] at hi
    rcases i with _|_|i <;> first | rfl | omega
  have image : Flag.Layout im 5 4 12 8 1 pin := layout word
  obtain ⟨v,run,clock,back,board,stack,kernel,frame,ready,rd,wr,deadline,extra⟩ :=
    Flag.client (width := 8) image (Flag.pure_of_return (d := 20) service) (by decide) (by decide)
      space (by decide) input (by rw [pc];decide) arg (by rw [pc];rfl)
  refine ⟨im,3,resultImage_eq x,v,run,?_,clock,stack,kernel,frame,board,ready,rd,wr,deadline,extra⟩
  rw [back,pc]

example : Pulse.Input 1 ({ext.board := {},rsm := 4} : Master.State) := by
  exact ⟨⟨⟨⟨⟨rfl,rfl,rfl,by decide⟩,rfl⟩,rfl,rfl,rfl⟩,
    by simp [linkReadable,Vector.getD,Peripherals.selector,BoardIO.selector]⟩,by simp [Vector.getD],
    fun _ h => by cases h⟩

private def alternative (x : Word) :=
  ((literalArgWords [x] ++ altTail).map encode).toArray

private theorem alternate_layout (x : Word) :
    Flag.Layout (alternative x) 7 4 14 8 1 pin := by
  constructor
  · intro i h; simp [Call.setupCode,prologWords] at h
    rcases i with _|_|_|_|_|i <;> first | rfl | omega
  · rfl
  · rfl
  · intro i h; simp [Flag.prepare,pin] at h
    rcases i with _|_|_|_|i <;> first | rfl | omega
  · rfl
  · intro i h;simp at h;rcases i with _|_|_|i <;> first | rfl | omega
  · intro i h;simp [epilogWords] at h;rcases i with _|_|_|i <;> first | rfl | omega
  · decide
  · decide

theorem alternate_contract (x : Word) (s : Master.State) (pc : s.pc = 0)
    (input : Pulse.Input 1 s) (space : s.stk.toNat+42 < 4096) :
    binary x compiled.1 altBlocks = some (alternative x,3) ∧
    ∃ u, (∃ n, runImage (alternative x) n s = some u) ∧ u.pc = 3 ∧
      u.wallClock = s.wallClock+69 ∧ u.stk = s.stk ∧
      kernelValues u = kernelValues s ∧ CallerFrame s.stk.toNat 8 s u ∧
      u.ext.board = Flag.record s.ext.board (s.wallClock+53) 1 1 ∧
      Call.Ready u ∧ Deadlines s u u.wallClock := by
  refine ⟨link_generic x altBlocks 7 altTail.tail (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),?_⟩
  have service : Flag.Pure (alternative x) 4 22 0 (fun _ => 1) :=
    Flag.constant_leaf (v := 1) (by decide)
      (by intro i hi;simp [loadWord] at hi;rcases i with _|_|i <;> first | rfl | omega) rfl
  have arg : EncodedAt (alternative x) s.pc (literalArgWords [x]) := by
    rw [pc]
    intro i hi
    simp [literalArgWords,loadWord] at hi
    rcases i with _|_|i <;> first | rfl | omega
  obtain ⟨u,run,clock,back,board,stack,kernel,frame,ready,_,_,deadline,_⟩ :=
    Flag.client (width := 8) (alternate_layout x) service (by decide) (by decide)
      space (by decide) input (by rw [pc];decide) arg (by rw [pc];rfl)
  exact ⟨u,run,by rw [back,pc],clock,stack,kernel,frame,board,ready,deadline⟩

example (x : Word) :
    ¬Flag.Layout ((alternative x).set! 18 (encode (.nop .next))) 7 4 14 8 1 pin := by
  intro ok
  have wrong : ((alternative x).set! 18 (encode (.nop .next)))[18]? =
      some (encode (.nop .next)) := rfl
  have at18 : ((alternative x).set! 18 (encode (.nop .next)))[18]? =
      some (encode (Flag.commit pin.bits)) := ok.write
  exact (by decide : encode (.nop .next) ≠ encode (Flag.commit pin.bits)) (Option.some.inj (wrong.symm.trans at18))

private def initial : Master.State := {ext.board := {},rsm := 4}

/-- A destination class cannot protect an overlapping window. Check
the static and execution-dependent obligations independently. -/
example :
    [0,1,28,29,30,31].all (fun r => !allocationAllowed [.glo r 1] {}) ∧
    !allocationAllowed [] ⟨4096-32,1⟩ ∧
    allocationAllowed [.glo 32 1] ⟨0,1⟩ ∧
    !Allocation.isolated [.glo 32 1] ⟨0,1⟩ 0 ∧
    Allocation.isolated [.glo 32 1] ⟨0,1⟩ 1 ∧
    !Allocation.isolated [adjust 255] ⟨0,1⟩ 1 ∧
    (checkRegAlloc [.glo 32 1] initial ⟨0,1⟩).isNone ∧
    (checkRegAlloc [.glo 32 1] {initial with stk := 1} ⟨0,1⟩).isSome := by decide +kernel

private def wrapperCall (n : Fin 9) : RTFunc .master :=
  ⟨0,0,#[⟨0,[],.call 0 [] 1⟩,⟨n,[],.ret []⟩]⟩

example :
    let leaf := fun (arity : Fin 9) => (⟨0,0,#[⟨arity,[],.ret []⟩]⟩ : RTFunc .master)
    (compileRTFunc #[leaf 0,wrapperCall 0] 2 0 0).isSome ∧
    (compileRTFunc #[leaf 1,wrapperCall 0] 2 0 0).isNone ∧
    (compileRTFunc #[leaf 0,wrapperCall 1] 2 0 0).isNone ∧
    (checkCallDag #[wrapperCall 0] 0 0).isNone ∧
    (checkCallDag #[leaf 0,wrapperCall 0] 4095 0).isNone := by decide +kernel

private def resultReplay (x : Bool) : Option Word := do
  let (im,stop) ← resultImage x
  let mut s : State .master := {ext := {board := {}}, rsm := 4}
  for _ in [:256] do
    if s.pc == stop then return s.ext.board.ttl
    s ← fetchStep im s
  none

-- IO1 must be owned by TTL with RF marker ownership released.
private def inputs (env : RTProgramCompiler.RigEnv rack) (lag : Nat) (marks : Word := 13) : RigInput rack
  | ⟨0,_⟩ => ⟨(env 0).functions,{ext := {board := {}}, rsm := 4},0⟩
  | ⟨1,_⟩ => ⟨(env 1).functions,{ext := {board := {markOwned := marks}}, rsm := 4, wallClock := lag, fetchAt := lag},0⟩

private def projectRequest (q : Request rack ps ts) : P Unit := do
  let op := Invocation.wired q
  op.issue (← liftM op.bindContract)

private def pairRun (gap : Duration) : P (Duration × Duration) := do
  projectRequest (Source.request pair true)
  let stop ← (·.time) <$> CompileM.readPosition
  CompileM.Core.wait gap
  projectRequest (Source.request pair false)
  return (stop, ← (·.time) <$> CompileM.readPosition)

private def reject (p : P α) (part : String) : Except String Unit := do
  let .error e := p.runRTProgram | throw s!"unexpected success, wanted {part}"
  unless e.contains part do throw s!"expected {part}, got {e}"

#check_failure fun (trace : Trace rack (arguments []) (Template.Time Template.Schema.empty)) =>
  projectFixed (body := Block.wait (r := rack) (Γ := arguments []) (E := Empty) (.fixed 0))
    Template.Schema.empty.lowerBinding "flat" trace

private def plannedChoices : Except String Unit := do
  let out := (← delayedChoice.project).definition.regions
  let some branch := out.branch | throw "lost decision"
  unless [branch.head.endTick,branch.yes.endTick,branch.no.endTick,out.endTick] ==
      [250,750,750,1250] && branch.head.events.isEmpty && branch.yes.events.isEmpty &&
      branch.no.events.map Prod.fst == #[750] && out.events.map Prod.fst == #[1000] do
    throw "changed conditional entry, empty arm, join or continuation"
  for inside in [true,false] do
    let .error "multiple conditional regions in one call" := (twoChoices inside).project
      | throw "accepted a second decision"
  for firstArm in [true,false] do
    let .error "multiple conditional regions in one call" := (extraChoice firstArm).project
      | throw "accepted decisions in parallel or in the alternate arm"
    let .error "deadline crosses CALL decision" := (forkChoice firstArm true).project
      | throw "misplaced sibling of fixed decision"
    let good := (← (forkChoice firstArm false).project).definition.regions
    let some br := good.branch | throw "lost fork decision"
    let rows := if firstArm then good.events else br.head.events
    unless rows.map Prod.fst == #[500] do throw "changed legal sibling deadline"
  for scenario in [0,1,2,3,4,5] do
    let .error "deadline crosses CALL decision" := (offsetChoice scenario).project
      | throw s!"offset escaped a decision region in fixture {scenario}"
  let edges := (← (offsetChoice 6).project).definition.regions
  let some eq := edges.branch | throw "lost decision with offsets"
  unless eq.head.events.map Prod.fst == #[250] && eq.yes.events.map Prod.fst == #[250] &&
      edges.events.map Prod.fst == #[500] do throw "changed inclusive boundary"
  let some reads := (← sampleDecision.project).definition.regions.branch
    | throw "lost sample decision"
  unless reads.condition == .gpio 1 250 &&
      reads.head.events.map (fun (t,a) => (t,a.board.val,a.gpioRead)) ==
        #[(250,0,true),(250,1,true),(250,0,false)] do
    throw "GPIO reuse crossed a board or removed a write"
  let forged : Block rack (arguments []) :=
    .seq (.emit (.branch (.gpio 0))) (.seq (.emit .alternate) (.emit .join))
  let .error "control marker outside a choice" := ControlIR.timed forged
    | throw "flat markers forged a decision"

private def projected : Except String Unit := do
  plannedChoices
  let (duo,_) ← (Syscall.project `Lab pair).run {}
  let state : Syscall.Entry := ⟨17,0x1110,0,13,fun _ => 0,[]⟩
  let entry := fun (_ : BoardId rack) => some state
  let rows ← duo.prepare true 17 entry
  unless rows.length == 2 && rows.all (fun x =>
      x.words == [1] && x.member.timing.duration == 500 && x.member.regions.size == 4) do
    throw "lost per-board branch or physical projection"
  if (duo.prepare true 17 (fun i => some {state with epoch := 17+i.val})).isOk ||
      (duo.prepare true 17 (fun _ => some {state with markOwned := 15})).isOk then
    throw "accepted clock drift or wrong ownership"
  let (radio,_) ← (Syscall.project `Lab (carrier rf)).run {}
  let limits ← Template.Schema.create [⟨"f",.frequency 1·MHz,.frequency 6·MHz⟩,
    ⟨"a",.amplitude 0·FS,.amplitude 0.5·FS⟩]
  let pub ← Syscall.Carrier.publish radio limits
  let (silent,_) ← (Syscall.project `Lab (carrierPatch false)).run {}
  let (reset,_) ← (Syscall.project `Lab (carrierPatch true)).run {}
  discard (Syscall.Carrier.publish silent limits)
  unless silent.effects == radio.effects && reset.effects.map List.length == [2] &&
      !(Syscall.Carrier.publish reset limits).isOk do
    throw "exported carrier effects disagree with selected captures"
  let s ← Template.Schema.create [⟨"offset",.frequency 0·MHz,.frequency 5·MHz⟩,
    ⟨"amplitude",.amplitude 0.1·FS,.amplitude 0.2·FS⟩]
  let f ← Expr.parameter {schema := s} "offset" .frequency
  let a ← Expr.parameter {schema := s} "amplitude" .amplitude
  let scaleSchema ← Template.Schema.create [⟨"n",.index 1,.index 2⟩]
  let n ← Expr.parameter {schema := scaleSchema} "n" .index
  if (Syscall.frequency pub.frequencyRange (.binary .scaleFreq n (.lit 1·MHz))).isOk then
    throw "unverified frequency product"
  let shifted := Expr.binary .addFreq f (.lit 1·MHz)
  let prepared ← pub.prepare shifted a
  let bind ← prepared.bind 17 entry
  -- Carrier.bound covers both words for arbitrary inputs. Exercise the
  -- installed pass factor on one fixed diagnostic.
  let b ← s.bind [("offset",.frequency 2·MHz),("amplitude",.amplitude 0.1·FS)]
  let [ft,ap] := (bind b).words | throw "wrong lanes"
  unless some ft == (3·MHz).toFtw? 2 && ap == (0.1·FS).toAp0.zeroExtend 32 do
    throw "lost channel pass factor or amplitude"
  if (pub.prepare f a).isOk || (pub.prepare (.binary .addFreq f (.lit 2·MHz)) a).isOk ||
      (pub.prepare shifted (.lit 0.6·FS)).isOk ||
      (prepared.bind 17 (fun _ => some {state with pdm := 0x1111})).isOk ||
      (prepared.bind 17 (fun _ => some {state with unknown := 7})).isOk then
    throw "accepted invalid range or PDM state"

private def bindings : Except String Unit := do
  let src : Cell rack := ⟨0,"src"⟩
  let dst : Cell rack := ⟨0,"dst"⟩
  let direct := Invocation.register (Γ := arguments []) identityBit src dst
  let checked ← direct.bindContract
  let .localService (.bind _ _ _ site) ← Transport.selectFixed (.frame true) direct checked
    | throw "missing result transport"
  let plan := CallPlan.localFrame site () [] 13 25
  unless plan.operands.results == [.bit] && plan.operands.destinations == [dst] &&
      plan.use == (cellUse src .read ++ cellUse dst .write) &&
      plan.timing.duration == 0 && plan.timing.origin == 13 && plan.ready == 25 do
    throw "lost register signature, effect or occupancy"
  let request := Invocation.wired (Source.request identityBit true)
  let .wired _ original ← Transport.selectFixed .indexed request (← request.bindContract)
    | throw "missing ordinary transfer"
  let projected := CallPlan.projected (CallPlan.wired original) () [] 10 20
  unless projected.operands.results == [.bit] && projected.operands.destinations.isEmpty &&
      projected.use.effects.isEmpty && projected.timing.duration == 0 && projected.ready == 20 do
    throw "ordinary transfer bound a caller cell"
  let early := CallPlan.prepared {origin := -4,duration := 8,completion := 16,peripheral := 31} 2
  unless early.origin == -2 && early.duration == 8 && early.completion == 18 &&
      early.rearm 5 == 33 && early.rearm 20 == 38 do throw "lost peripheral or reentry deadline"

def check : IO Unit := IO.ofExcept do
  let f : Expr (arguments []) .frequency := .lit 1·MHz
  if (WordMaterializer.project Template.Schema.empty.lowerBinding .encoded .full f).isOk then
    throw "uncalibrated physical frequency became a word"
  if ((RtExpr.frequency 1·MHz).eval (fun _ => none)).isSome then
    throw "predicate guessed the pass factor"
  bindings
  projected
  -- The fixed source join is the longer arm. The shorter wait must
  -- acquire its padding before the same continuation and return.
  for firstWait in [2·us,1·us] do
    let f := pureWait firstWait
    let pureCode ← f.compilePure .master
    let waits := pureCode.blocks.map fun x => x.body.filterMap fun
      | .waitTimer n | .waitCycles n => some n
      | _ => none
    unless waits == #[[250],[500],[500],[750]] do throw s!"missing compute waits {waits}"
    let (service,_) ← f.install.run {master := some 0}
    unless service.family.regionOriginsFromCall.size == 4 && service.family.sourceDuration == 1500 do
      throw "pure CALL lost the branch contract"
  let conversion ← indexCode.compilePure .rsp
  let io : PeripheralSemantics .rsp Unit := {step := fun _ _ => none}
  let some (_, [code]) := runReference #[conversion] io 0 3 [0xfff00089] ()
    | throw "DAC conversion reference failed"
  unless code == 137 do throw "DAC result retained high bits"
  let sum ← sumCode.compilePure .rsp
  for n in ([0,0xffffe,0xfff00089,0xffffffff] : List UInt32) do
    let some (_, [w]) := runReference #[sum] io 0 3 [n.toBitVec] ()
      | throw "missing wrapped DAC result"
    unless w == ((n+3).toBitVec.truncate 20).zeroExtend 32 do throw "index or width drift"
  let ((a,b), .island m, env) ← (pairRun 1·us).runRTProgram | throw "missing rigid call island"
  unless a == 2·us && b == 5·us do throw "logical duration changed"
  let some scan := checkPoint .loopFixed3Word m (inputs env 0) | throw "CALL replay"
  unless (checkPoint .loopFixed3Word m (inputs env 1)).isNone do throw "accepted misalignment"
  unless (checkPoint .loopFixed3Word m (inputs env 0 15)).isNone do throw "accepted mark-owned TTL"
  for i in List.finRange 2 do
    let [on,off] := (scan.runAt i rfl).2.calls | throw "missing repeated call"
    let some roster := callRoster m i 0 (inputs env 0 13 i).entry.wallClock on.callerWidth
      | throw "missing source roster"
    unless on.key.args == [1] && off.key.args == [0] &&
        roster == [on.key,off.key] && roster != [{on.key with args := []},off.key] &&
        roster != [{on.key with args := [0]},off.key] &&
        roster != [{on.key with callerWidth := on.callerWidth+1},off.key] do
      throw "projected inputs, arity or caller width lost"
    unless on.target == off.target && (env i).functions.size == 1 &&
        m.lead == 2 && on.pre.wallClock == 2 && on.post.wallClock == 565 && on.edges == [39,539] && off.edges.isEmpty &&
        off.pre.wallClock == on.pre.wallClock + 750 do throw s!"unexpected edges {on.edges} {off.edges}"
  let contract : P (Contract rack) := pair.install
  let (p,_,_) ← contract.runRTProgram
  unless p.boards.length == 2 && p.owner.isNone && p.boards.all (fun c =>
      c.preload == 2 && c.timing.origin > 2 && c.exitTail > 0 &&
      c.inputs == [(0,argReg 0)] && c.signature.inputs == 1 && !c.member.handle.clobbers.isEmpty) do throw "incomplete board contracts"
  -- One ABI diagnostic. Request.words_specialize covers arbitrary bindings.
  let schema ← Template.Schema.create [⟨"f", .frequency 1·MHz, .frequency 4·MHz⟩]
  let binding ← schema.bind [("f",.frequency 2·MHz)]
  let f ← Expr.parameter ⟨schema,[]⟩ "f" .frequency
  let req := (carrier rf).requestExpr (Γ := ⟨schema,[]⟩)
    (.binary .addFreq f (.lit 1·MHz),.lit 0.1·FS)
  let [tuning,level] ← (req.specialize binding).words [(0,2)] | throw "specialized CALL arity"
  unless some tuning == (3·MHz).toFtw? 2 && level == (0.1·FS).toAp0.zeroExtend 32 do
    throw "specialized CALL encoding"
  let unresolved := pair.requestExpr (Γ := arguments []) (.result ⟨0,1⟩)
  let .error "read result requires realtime execution" := unresolved.words []
    | throw "unresolved result reached immediate arguments"
  let positive : P Unit := do
    ProgramM.lower rf.on
    CompileM.Core.wait 1·us
    projectRequest (Source.request (carrier rf) (2·MHz,0.1·FS))
  let (_, .island radio, env) ← positive.runRTProgram | throw "missing RF island"
  let some replay := checkPoint .loopFixed3Word radio (inputs env 0) | throw "RF replay"
  let some rows := (replay.runAt 1 rfl).2.exit.ext.board.captured[0] | throw "no capture"
  unless some rows[2] == (2·MHz).toFtw? 2 && rows[7] == (0.1·FS).toAp0.zeroExtend 32 do
    throw "physical slot encoding or channel pass factor"
  reject (pairRun 0) "CALL"
  reject (ProgramM.lower first.high *> (projectRequest (Source.request pair true))) "CALL"
  reject (projectRequest (Source.request cross 1·MHz)) "one owning board"
  reject (projectRequest (Source.request localOnly ())) "nonuniform"
  let (_, .island preset, presets) ← (projectRequest (Source.request (carrier rf) (2·MHz,0.1·FS))).runRTProgram
    | throw "closed-port preset"
  let some cold := checkPoint .loopFixed3Word preset (inputs presets 0) | throw "cold RF replay"
  let after := (cold.runAt 1 rfl).2.exit.ext.board
  unless after.captured[0] == some rows && after.pdm == 0x1111 do
    throw "private preset changed PDM or captured different words"
  reject (ProgramM.lower rf.on *> (projectRequest (Source.request splitTone true))) "unknown RF tone"
  reject (projectRequest (Source.request (carrier rf) (63·MHz,0.1·FS))) "outside lane tuning range"
  let invalid := identityBit.thenDo fun _ => call identityBit true
  let .error "nested CALL requires an explicit continuation" := invalid.library 0
    | throw "continuation dropped a nested CALL"
  let .error "nonlocal realtime result" := (nested other).library 0 | throw "nonlocal return"
  unless resultReplay true == some 1 && resultReplay false == some 0 do throw "lost local return"

end Tests.CallProjection
