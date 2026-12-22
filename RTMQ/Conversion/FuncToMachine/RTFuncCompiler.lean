import RTMQ.Contracts.Environment
import RTMQ.Conversion.FuncToMachine.FuncCode
import RTMQ.Conversion.FuncToMachine.LocalTiming
import Scheduling.Boundary

namespace RTMQ.Lowering
open RTMQ.Spec RTMQ.IR

def RTFuncCallees (fn : RTFunc k) : Array Nat :=
  fn.blocks.foldl (fun ids b => match b.term with
    | .call callee .. => ids.push callee | _ => ids) #[]

structure StackLayout (entryStk : Nat) where
  shifts : Array Nat
  bases : Array Nat
  ranks : Array Nat
  peakSpan : Nat
  capacity : entryStk + peakSpan ≤ tcsCapacity

private def topological (edges : Array (Array Nat)) : Option (Array Nat) := do
  let mut incoming := Array.replicate edges.size 0
  for callees in edges do
    for j in callees do
      guard (j < edges.size)
      incoming := incoming.modify j (·+1)
  let mut queue := (Array.range edges.size).filter (fun j => incoming[j]! == 0)
  for n in [:edges.size] do
    let i ← queue[n]?
    for j in edges[i]! do
      incoming := incoming.modify j (·-1)
      if incoming[j]! == 0 then queue := queue.push j
  return queue

private def layoutOK (fs : Array (RTFunc k)) (callerF : Nat) (l : StackLayout entryStk) :=
  (List.range fs.size).all fun i => fs[i]?.any fun fn =>
    let shift := l.shifts.getD i 0
    let base := l.bases.getD i 0
    shift ≤ base && base + 32 + fn.frameWidth ≤ l.peakSpan &&
      (fn.leaf || callerF ≤ shift) && (RTFuncCallees fn).all fun j =>
        j < fs.size && l.ranks.getD i 0 < l.ranks.getD j 0 &&
        base + l.shifts.getD j 0 ≤ l.bases.getD j 0 &&
        ((fs[j]?).any RTFunc.leaf || fn.frameWidth ≤ l.shifts.getD j 0)

/-- Stack displacements are physical TCS entries. Entry bounds cover calls
    from external clients as well as every path through shared callees. -/
private def proposeLayout (functions : Array (RTFunc k)) (entryStk callerF : Nat) : Option (StackLayout entryStk) := do
  let edges := functions.map RTFuncCallees
  let order ← topological edges
  let mut shifts := Array.replicate functions.size (max 1 callerF)
  let mut bases := Array.replicate functions.size 0
  let mut ranks := Array.replicate functions.size 0
  let mut peak := 32 + callerF
  for n in [:order.size] do
    let i ← order[n]?
    let fn ← functions[i]?
    let shift := if fn.leaf then 0 else 8 * ((shifts[i]! + 7) / 8)
    guard (shift ≤ 127 && fn.frameWidth ≤ 224)
    shifts := shifts.set! i shift
    let base := bases[i]! + shift
    bases := bases.set! i base
    ranks := ranks.set! i n
    peak := max peak (base + 32 + fn.frameWidth)
    for j in edges[i]! do
      bases := bases.set! j (max bases[j]! base)
      shifts := shifts.set! j (max shifts[j]! fn.frameWidth)
  if h : entryStk + peak ≤ tcsCapacity then
    let layout : StackLayout entryStk := ⟨shifts,bases,ranks,peak,h⟩
    return layout
  else none

def checkCallDag (functions : Array (RTFunc k)) (entryStk callerF : Nat) : Option (StackLayout entryStk) := do
  let layout ← proposeLayout functions entryStk callerF
  guard (layoutOK functions callerF layout)
  return layout

private theorem layoutValid (h : checkCallDag fs entryStk callerF = some l) :
    layoutOK fs callerF l := by
  unfold checkCallDag at h
  obtain ⟨x,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hg,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  simpa [guard] using hg

private theorem layoutNode {fs : Array (RTFunc k)} (h : checkCallDag fs entryStk callerF = some l)
    (found : fs[i]? = some fn) :
    l.shifts.getD i 0 ≤ l.bases.getD i 0 ∧
    l.bases.getD i 0 + 32 + fn.frameWidth ≤ l.peakSpan ∧
    (∀ j ∈ RTFuncCallees fn, j < fs.size ∧ l.ranks.getD i 0 < l.ranks.getD j 0 ∧
      l.bases.getD i 0 + l.shifts.getD j 0 ≤ l.bases.getD j 0 ∧
      ((fs[j]?).any RTFunc.leaf = true ∨ fn.frameWidth ≤ l.shifts.getD j 0)) := by
  have hi : i < fs.size := by
    apply Classical.byContradiction
    intro hh
    simp [Array.getElem?_eq_none (by omega : fs.size ≤ i)] at found
  have ok := List.all_eq_true.mp (layoutValid h) i (List.mem_range.mpr hi)
  simp [found,and_assoc] at ok
  simp only [Array.getD_eq_getD_getElem?]
  refine ⟨ok.1,ok.2.1,?_⟩
  intro j hj
  obtain ⟨idx,hidx,rfl⟩ := Array.mem_iff_getElem.mp hj
  exact ok.2.2.2 idx hidx

/-- Offset after the prologue of any dynamically reached activation. -/
inductive Activation (fs : Array (RTFunc k)) (l : StackLayout entryStk) : Nat → Nat → Prop
  | root (found : fs[i]? = some fn) : Activation fs l i (l.shifts.getD i 0)
  | call (parent : Activation fs l i atParent) (found : fs[i]? = some fn)
      (edge : j ∈ RTFuncCallees fn) : Activation fs l j (atParent + l.shifts.getD j 0)

theorem checkCallDag_stack_sound (ok : checkCallDag fs entryStk callerF = some l)
    (path : Activation fs l i offset) (found : fs[i]? = some fn) :
    entryStk + offset + 32 + fn.frameWidth ≤ tcsCapacity := by
  have bound : offset ≤ l.bases.getD i 0 := by
    clear found
    induction path with
    | root lookup => exact (layoutNode ok lookup).1
    | call parent lookup edge ih =>
      have next := ((layoutNode ok lookup).2.2 _ edge).2.2.1
      have prev := ih
      omega
  have limit := (layoutNode ok found).2.1
  have capacity := l.capacity
  omega

theorem checkCallDag_windowIndex (ok : checkCallDag fs entryStk callerF = some l)
    (path : Activation fs l i offset) (found : fs[i]? = some fn) (window : fn.leaf = false)
    (slot : allocValue fn (.localSlot v) = some r) :
    entryStk + offset + r.toNat < tcsCapacity := by
  have size := checkCallDag_stack_sound ok path found
  have bound := (allocWindow_slot fn window slot).2.2
  omega

theorem checkCallDag_edge_sound (ok : checkCallDag fs entryStk callerF = some l)
    (parent : fs[i]? = some fn) (edge : j ∈ RTFuncCallees fn)
    (child : fs[j]? = some target) (window : target.leaf = false) :
    l.ranks.getD i 0 < l.ranks.getD j 0 ∧ fn.frameWidth ≤ l.shifts.getD j 0 := by
  have h := (layoutNode ok parent).2.2 j edge
  exact ⟨h.2.1,by simpa [child,window] using h.2.2.2⟩

private def termBlocks : RTTerm → Nat
  | .branch .. => 3
  | .countBack .. | .call .. => 2
  | _ => 1

structure FunctionLayout where
  entry : Nat
  blocks : Array Nat

private def layoutFunctions (fs : Array (RTFunc k)) (first : Nat) := Id.run do
  let mut next := first
  let mut layouts := #[]
  for fn in fs do
    let entry := next
    if !fn.leaf then next := next+1
    let mut blocks := #[]
    for b in fn.blocks do
      blocks := blocks.push next
      next := next + termBlocks b.term
    layouts := layouts.push ⟨entry,blocks⟩
  return (layouts : Array FunctionLayout)

private def edgeBlock (fn : RTFunc k) (layout : FunctionLayout) (e : BlockEdge) : Option LinkBlock := do
  guard ((← fn.blocks[e.target]?).params.val == e.args.length)
  return ⟨← moveArgs fn e.args, .jumpAbs (← layout.blocks[e.target]?)⟩

/-- A diamond skips one trampoline. Both outgoing edges forward their
arguments, then jump. Projected branches forward the identity tuple. -/
def predicateWords (r : Reg) : List Instr :=
  [.alu .neq 19 (.reg r) (.imm 0),.nop .next]

def diamondEnter (taken : Bool) : Nat :=
  codeCycles (predicateWords 0) + termCycles (.skipIf 19 0) taken +
    termCycles (.jumpAbs 0) taken

def diamondDepart := termCycles (.jumpAbs 0) true

theorem diamond_control (r : Reg) (site dest : Nat) (taken : Bool) :
    codeCycles (predicateWords r) + termCycles (.skipIf 19 site) taken +
      termCycles (.jumpAbs dest) taken = diamondEnter taken := by
  cases taken <;> rfl

/-- Block zero of a windowed provider includes the link interlock.
A normalized counted loop uses a leaf and pays its own setup. -/
def AllocState.blockEntry (window : Bool) (index : Nat) : AllocState :=
  if index == 0 && window then ({} : AllocState).wait 2 else {}

private def drain (s : AllocState) : AllocState :=
  let horizon := max s.readyBy (max s.mulReady s.divReady)
  s.wait (horizon - s.cycles)

private def lowerFunction (fs : Array (RTFunc k)) (layouts : Array FunctionLayout) (index shift : Nat) :
    Option (FuncCode k) := do
  let fn ← fs[index]?
  let l ← layouts[index]?
  let entry ← fn.blocks[0]?
  guard (fn.leaf || fn.returns.val ≤ CallABI.maxWindowResults)
  if let some steady := fn.blocks[1]? then
    if let .countBack n period := steady.term then
      let #[pro,_,epi] := fn.blocks | none
      guard (fn.leaf && fn.returns == 0 && pro.params == 0 && steady.params == 0 && epi.params == 0)
      let .goto ⟨1,[]⟩ := pro.term | none
      let .ret [] := epi.term | none
      let encodePart (b : RTBlock k) := do
        let u ← b.body.foldlM (allocStmt fn) {}
        return u.words.toList
      let a ← encodePart pro
      let b ← encodePart steady
      let c ← encodePart epi
      guard ((a ++ b ++ c).all periodicOutputWord)
      if hn : 0 < n ∧ n < 2^32 then
        let form : LoopFooter := if period = codeCycles b + LoopFooter.direct.cycles then .direct else .viaJump
        if hr : form = .direct → LoopFooter.fits b.length then
         if hp : codeCycles b + form.cycles = period then
          if ha : (auditCallWords k false (a ++ b ++ linearWait form.cycles ++
              b ++ linearWait form.cycles ++ c)).isSome then
            let loop : PeriodicCode k := ⟨l.entry,n,period,a,b,c,hn,form,hr,hp,ha⟩
            let bound ← loop.boundary
            return ⟨loop.blocks,none,⟨0,0,true,some ⟨loop.bodyCycles,bound⟩⟩,none,some loop⟩
      return ← none
  let f := BitVec.ofNat 8 shift
  let mut blocks := #[]
  let mut duration := none
  if !fn.leaf then
    blocks := blocks.push ⟨prologWords f (.nop .next),.fallthrough (← l.blocks[0]?)⟩
  for i in [:fn.blocks.size] do
    let b ← fn.blocks[i]?
    let id ← l.blocks[i]?
    -- A direct entry and a back edge to block zero share the same schedule.
    let initial := AllocState.blockEntry (!fn.leaf) i
    let s ← LocalTiming.allocate fn initial b.body
    match b.term with
    | .ret values =>
      guard (values.length == fn.returns.val)
      let moved := s.emit (← moveArgs fn values)
      -- Return latency counts toward outstanding peripheral and pipeline releases.
      let returnCost := CallABI.leave fn.leaf
      let horizon := max moved.readyBy (max moved.mulReady moved.divReady)
      let delay ← Scheduling.TimeBoundary.drain.plan horizon moved.cycles returnCost
      let u := moved.wait delay
      if fn.blocks.size == 1 then
        let frame := if fn.leaf then none else some f
        let checked ← auditCallCost k frame.isSome u.words.toList u.cycles
        duration := some ⟨u.words.toList,u.cycles,frame,fn.returns,checked.val,
          checked.property.1,checked.property.2⟩
      let ep := if fn.leaf then [] else [copyLink,adjust (-f)]
      blocks := blocks.push ⟨u.words.toList ++ ep,if fn.leaf then .retLnk else .retReg CallABI.savedReturn⟩
    | .countBack .. => return ← none
    | .goto e =>
      let edge ← edgeBlock fn l e
      blocks := blocks.push ⟨(drain s).words.toList ++ edge.body,edge.term⟩
    | .branch cond yes no =>
      -- Normalize arbitrary nonzero values to numeric AMK increment mode.
      let test := predicateWords (← allocValue fn cond)
      blocks := blocks.push ⟨(drain s).words.toList ++ test,.skipIf 19 id⟩
      blocks := (blocks.push (← edgeBlock fn l no)).push (← edgeBlock fn l yes)
    | .call callee args cont =>
      let target ← fs[callee]?
      guard ((← target.blocks[0]?).params.val == args.length &&
        (← fn.blocks[cont]?).params.val == target.returns.val)
      blocks := blocks.push ⟨(drain s).words.toList ++ (← moveArgs fn args),.call (← layouts[callee]?).entry (id+1)⟩
      blocks := blocks.push ⟨[],.jumpAbs (← l.blocks[cont]?)⟩
  let iso := duration.map fun b => IsoContract.mk b.cycles b.summary.toCallBoundary
  if fn.blocks.size == 4 then
    if let some d := balanceDiamond k l.entry blocks then
      let contract : IsoContract := ⟨d.yes.cycles - 25,d.boundary⟩
      return ⟨d.blocks,none,⟨entry.params,fn.returns,false,some contract⟩,some d,none⟩
  return ⟨blocks,duration,⟨entry.params,fn.returns,fn.leaf,iso⟩,none,none⟩

structure RTLibrary (kind : BoardKind) (entryStk : Nat) where
  functions : Array (FuncCode kind)
  layouts : Array FunctionLayout
  blocks : Array LinkBlock
  stack : StackLayout entryStk

def RTLibrary.callTarget? (lib : RTLibrary k entryStk) (id : Nat) : Option (BlockId × RTCallContract) := do
  return ((← lib.layouts[id]?).entry,(← lib.functions[id]?).signature)

/-- Reserve initial block ids for callers. Each definition receives one entry
    even when it has multiple incoming call sites. -/
def compileRTFunc (fs : Array (RTFunc k)) (first entryStk callerF : Nat) : Option (RTLibrary k entryStk) := do
  let stack ← checkCallDag fs entryStk callerF
  let layouts := layoutFunctions fs first
  let mut funcs := #[]
  let mut blocks := #[]
  for i in [:fs.size] do
    let code ← lowerFunction fs layouts i (← stack.shifts[i]?)
    funcs := funcs.push code
    blocks := blocks ++ code.blocks
  return ⟨funcs,layouts,blocks,stack⟩


/-- Single-block leaf emission, including the drain that accounts for
the actual return instruction latency. -/
def LeafEmission (fn : RTFunc k) (code : FuncCode k) : Prop :=
  ∃ b a vs xs d, fn.blocks[0]? = some b ∧ b.term = .ret vs ∧
    LocalTiming.allocate fn {} b.body = some a ∧ moveArgs fn vs = some xs ∧
    Scheduling.TimeBoundary.drain.plan (max a.readyBy (max a.mulReady a.divReady))
      (a.emit xs).cycles (CallABI.leave true) = some d ∧
    code.blocks = #[⟨((a.emit xs).wait d).words.toList,.retLnk⟩]

private theorem oneStep {α : Type} (a : α) (f : Nat → α → Option (ForInStep α)) :
    (forIn [:1] a f) = (f 0 a).map (fun st => match st with
      | .done x | .yield x => x) := by
  simp [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,List.forIn_cons]
  cases f 0 a with
  | none => rfl
  | some z => cases z <;> rfl

private theorem lower_leaf {fs : Array (RTFunc k)} {layouts i shift code}
    {body : List (RTStmt k)} {vs params returns}
    (fn : fs[i]? = some ⟨1,returns,#[⟨params,body,.ret vs⟩]⟩)
    (ok : lowerFunction fs layouts i shift = some code) :
    LeafEmission (k := k) ⟨1,returns,#[⟨params,body,.ret vs⟩]⟩ code := by
  obtain ⟨_,first,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [fn] at first
  cases first
  obtain ⟨l,hl,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨entry,hentry,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases hentry
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,loop,tail⟩ := Option.bind_eq_some_iff.mp ok
  erw [oneStep] at loop
  obtain ⟨step,loop,eq⟩ := Option.map_eq_some_iff.mp loop
  obtain ⟨b,bh,loop⟩ := Option.bind_eq_some_iff.mp loop
  cases bh
  obtain ⟨id,hid,loop⟩ := Option.bind_eq_some_iff.mp loop
  obtain ⟨state,alloc,loop⟩ := Option.bind_eq_some_iff.mp loop
  obtain ⟨_,_,loop⟩ := Option.bind_eq_some_iff.mp loop
  obtain ⟨xs,moves,loop⟩ := Option.bind_eq_some_iff.mp loop
  obtain ⟨d,delay,loop⟩ := Option.bind_eq_some_iff.mp loop
  obtain ⟨check,checked,loop⟩ := Option.bind_eq_some_iff.mp loop
  cases loop
  cases eq
  cases tail
  exact ⟨_,state,vs,xs,d,rfl,rfl,alloc,moves,delay,by simp [RTFunc.leaf]⟩

def OneLocalLeaf (f : RTFunc k) :=
  ∃ returns params body vs, f = ⟨1,returns,#[⟨params,body,.ret vs⟩]⟩

private def unitLayout (j : Nat) : FunctionLayout := ⟨j,#[j]⟩
private theorem one_layout (fs : List (RTFunc k))
    (step : RTFunc k → Nat × Array FunctionLayout → Id (ForInStep (Nat × Array FunctionLayout)))
    (one : ∀ f, OneLocalLeaf f → ∀ n xs, step f (n,xs) =
      pure (.yield (n+1,xs.push (unitLayout n))))
    (h : ∀ f ∈ fs, OneLocalLeaf f) (first : Nat) (xs : Array FunctionLayout) :
    forIn fs (first,xs) step =
      pure (first+fs.length,xs ++ ((List.range' first fs.length).map unitLayout).toArray) := by
  induction fs generalizing first xs with
  | nil => simp
  | cons f fs ih =>
    rw [List.forIn_cons,one f (h f (by simp)),pure_bind]
    simp only [List.length_cons,List.range'_succ,List.map_cons]
    rw [ih (fun g hg => h g (by simp [hg]))]
    simp [Nat.add_assoc,Nat.add_comm 1,Array.push_eq_append,-Array.append_singleton]

private theorem leaf_layouts (fs : Array (RTFunc k)) (first : Nat)
    (h : ∀ f ∈ fs, OneLocalLeaf f) :
    layoutFunctions fs first = ((List.range' first fs.size).map unitLayout).toArray := by
  unfold layoutFunctions
  simp only [← Array.forIn_toList]
  rw [one_layout _ _ _ (by simpa using h)]
  · simp
  · rintro _ ⟨ret,p,b,vs,rfl⟩ n xs
    rfl


private abbrev Built (k : BoardKind) := Array (FuncCode k) × Array LinkBlock

private theorem emit_all (fs : Array (RTFunc k)) (layouts : Array FunctionLayout)
    (shape : ∀ f ∈ fs, OneLocalLeaf f) (shifts : Array Nat)
    (u z : Built k) (n : Nat) (size : u.1.size = n) (base : u.2.size = n)
    (step : Nat → Built k → Option (ForInStep (Built k)))
    (defn : ∀ i a, step i a = do
      let code ← lowerFunction fs layouts i (← shifts[i]?)
      return .yield (a.1.push code,a.2 ++ code.blocks))
    (left : Nat) (endAt : n+left = fs.size)
    (ok : forIn (List.range' n left) u step = some z) :
    z.1.size = fs.size ∧ z.2.size = fs.size ∧
    (∀ i, i < n → z.1[i]? = u.1[i]? ∧ z.2[i]? = u.2[i]?) ∧
    ∀ i f, n ≤ i → fs[i]? = some f →
      ∃ code, z.1[i]? = some code ∧ z.2[i]? = code.blocks[0]? ∧ LeafEmission f code := by
  induction left generalizing n u with
  | zero =>
    change some u = _ at ok
    cases ok
    refine ⟨by omega,by omega,fun _ _ => ⟨rfl,rfl⟩,?_⟩
    intro i f ge hi
    have := (Array.getElem?_eq_some_iff.mp hi).choose
    omega
  | succ m ih =>
    rw [List.range'_succ,List.forIn_cons,defn] at ok
    obtain ⟨x,head,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨shift,_,hx⟩ := Option.bind_eq_some_iff.mp head
    obtain ⟨code,emit,eq⟩ := Option.bind_eq_some_iff.mp hx
    cases eq
    have hn : n < fs.size := by omega
    obtain ⟨ret,params,body,vs,val⟩ := shape fs[n] (by simp)
    have fn := (Array.getElem?_eq_getElem hn).trans (congrArg some val)
    have leaf := lower_leaf fn emit
    have one : code.blocks.size = 1 := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := leaf
      rw [eq];rfl
    obtain ⟨a,b,keep,all⟩ := ih _ (n+1) (by simp [size]) (by simp [one,base]) (by omega) tail
    refine ⟨a,b,?_,?_⟩
    · intro i hi
      rw [(keep i (by omega)).1,(keep i (by omega)).2]
      simp [Array.getElem?_push,size,Nat.ne_of_lt hi,Array.getElem?_append_left (show i < u.2.size by omega)]
    · intro i f ge hi
      by_cases eq : i = n
      · subst i
        rw [fn] at hi
        cases hi
        refine ⟨code,(keep n (by omega)).1.trans ?_,(keep n (by omega)).2.trans ?_,leaf⟩
        · simp only [Array.getElem?_push,size,↓reduceIte]
        · simp [Array.getElem?_append_right (show u.2.size ≤ n by omega),base]
      · exact all i f (by omega) hi


theorem compileRTFunc_leaves {fs : Array (RTFunc k)} {first entryStk callerF} {lib : RTLibrary k entryStk}
    (shape : ∀ f ∈ fs, OneLocalLeaf f)
    (ok : compileRTFunc fs first entryStk callerF = some lib) :
    lib.blocks.size = fs.size ∧ ∀ i f, fs[i]? = some f →
      ∃ code, lib.callTarget? i = some (first+i,code.signature) ∧
        lib.blocks[i]? = code.blocks[0]? ∧ LeafEmission f code := by
  unfold compileRTFunc at ok
  obtain ⟨stack,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨out,loop,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one] at loop
  obtain ⟨_,size,_,all⟩ := emit_all fs (layoutFunctions fs first) shape stack.shifts
    (#[],#[]) out 0 rfl rfl _ (fun _ _ => rfl) fs.size (Nat.zero_add _) loop
  refine ⟨size,?_⟩
  intro i f hi
  obtain ⟨code,c,h,e⟩ := all i f (Nat.zero_le _) hi
  refine ⟨code,?_,h,e⟩
  have hlt := (Array.getElem?_eq_some_iff.mp hi).choose
  simp [RTLibrary.callTarget?,leaf_layouts fs first shape,c,List.getElem?_range' hlt,unitLayout]

namespace RTProgramCompiler

/-- Evidence from registration is tied to the exact function definitions,
    stack and caller width, at block base zero. -/
abbrev CachedLibrary (cfg : BoardEnv k) :=
  { lib : RTLibrary k cfg.entryStk //
    compileRTFunc cfg.functions 0 cfg.entryStk cfg.callerWidth = some lib }

abbrev Libraries (env : RigEnv r) := (i : BoardId r) → Option (CachedLibrary (env i))

def resolveLibrary (cfg : BoardEnv k) (cache : Option (CachedLibrary cfg)) (spills : Nat) :=
  match cache, spills with
  | some lib, 0 => some lib.val
  | _, n => compileRTFunc cfg.functions 0 cfg.entryStk (cfg.callerWidth + n)

theorem resolveLibrary_eq (cfg : BoardEnv k) (cache : Option (CachedLibrary cfg)) :
    resolveLibrary cfg cache = resolveLibrary cfg none := by
  funext n
  cases cache with
  | none => rfl
  | some lib =>
    cases n with
    | zero => exact lib.property.symm
    | succ => rfl

end RTProgramCompiler

theorem compiled_stack {lib : RTLibrary k entryStk}
    (built : compileRTFunc fs first entryStk callerF = some lib) :
    checkCallDag fs entryStk callerF = some lib.stack := by
  simp [compileRTFunc,bind,Option.bind_eq_some_iff] at built
  obtain ⟨_,ok,_,_,_,rfl⟩ := built
  exact ok

/-- The external caller has no parent node in the DAG. Use the root
bound from the checked layout, including any retry spill slots. -/
theorem compiled_root_isolation {lib : RTLibrary k entryStk}
    (built : compileRTFunc fs first entryStk callerF = some lib)
    (found : fs[i]? = some fn) (window : fn.leaf = false)
    (slot : allocValue fn (.localSlot v) = some r) :
    callerF + 32 ≤ lib.stack.shifts.getD i 0 + r.toNat ∧
    entryStk + lib.stack.shifts.getD i 0 + r.toNat < tcsCapacity := by
  have valid := compiled_stack built
  obtain ⟨hi,_⟩ := Array.getElem?_eq_some_iff.mp found
  have ok := List.all_eq_true.mp (layoutValid valid) i (List.mem_range.mpr hi)
  simp [found,window,and_assoc] at ok
  exact ⟨Nat.add_le_add (by simpa using ok.2.2.1) (allocWindow_slot fn window slot).2.1,
    checkCallDag_windowIndex valid (.root found) found window slot⟩

/-- A windowed callee cannot touch any of the parent's local slots.
The same compiled stack also proves that each child slot fits in TCS. -/
theorem compiled_call_isolation {lib : RTLibrary k entryStk}
    (built : compileRTFunc fs first entryStk callerF = some lib)
    (path : Activation fs lib.stack i offset)
    (parent : fs[i]? = some fn) (edge : j ∈ RTFuncCallees fn)
    (child : fs[j]? = some target) (window : target.leaf = false)
    (slot : allocValue target (.localSlot v) = some r) :
    fn.frameWidth + 32 ≤ lib.stack.shifts.getD j 0 + r.toNat ∧
    entryStk + (offset + lib.stack.shifts.getD j 0) + r.toNat < tcsCapacity := by
  have valid := compiled_stack built
  have base := (checkCallDag_edge_sound valid parent edge child window).2
  exact ⟨Nat.add_le_add base (allocWindow_slot target window slot).2.1,
    checkCallDag_windowIndex valid (.call path parent edge) child window slot⟩

private theorem rank_bound (xs : List Nat) (i : Nat) :
    xs[i]?.getD 0 ≤ xs.sum := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simpa using Nat.le_trans (ih i) (Nat.le_add_left _ a)

private theorem rank_le (xs : Array Nat) (i : Nat) : xs.getD i 0 ≤ xs.toList.sum := by
  rw [Array.getD_eq_getD_getElem?,← Array.getElem?_toList]
  exact rank_bound _ _

/-- Proofs about linked providers may only use contracts of their actual
callees. A finite rank from the compiled library closes this induction,
including edges to leaves that do not move the stack. -/
theorem compiled_induction {k : BoardKind} {fs : Array (RTFunc k)}
    {entryStk callerF first} {lib : RTLibrary k entryStk}
    (built : compileRTFunc fs first entryStk callerF = some lib)
    (P : Nat → RTFunc k → Prop)
    (prove : ∀ i fn, fs[i]? = some fn →
      (∀ j ∈ RTFuncCallees fn, ∃ target, fs[j]? = some target ∧ P j target) → P i fn)
    (i : Nat) (fn : RTFunc k) (found : fs[i]? = some fn) : P i fn := by
  let rank (j : Nat) := lib.stack.ranks.toList.sum - lib.stack.ranks.getD j 0
  suffices ∀ n j f, rank j = n → fs[j]? = some f → P j f from this _ _ _ rfl found
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j f eq atJ
    apply prove j f atJ
    intro l call
    have next := (layoutNode (compiled_stack built) atJ).2.2 l call
    have decrease : rank l < n := by
      have := rank_le lib.stack.ranks l
      have lt := next.2.1
      unfold rank at *
      omega
    have lookup := Array.getElem?_eq_getElem next.1
    exact ⟨_,lookup,ih _ decrease _ _ rfl lookup⟩

end RTMQ.Lowering
