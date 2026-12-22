import Tests.MachineFixture
import Pipeline.RTMQ
import Tests.FeedbackMachine
namespace Tests.FeedbackControl
open CatSeq RTMQ.IR RTMQ.Spec RTMQ.Lowering RTProgramCompiler Feedback
abbrev r : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
def fab : BroadcastPlan r := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
def gate : TtlOut r := .master 0 rfl 0
def sensor : SubM .master Unit := do
  SubM.ret [← SubM.readGpioInput]
def program (cap : Nat) : CompileM r Unit := do
  let read ← Tests.MachineFixture.subroutine 0 0 sensor
  CompileM.repeatUntil cap (CompileM.masterCall read.id)
  CompileM.constBranch (CompileM.setTtl gate true) (CompileM.setTtl gate false)
  CompileM.Core.wait (20·ns)
  CompileM.setTtl gate false

def raw := Tests.MachineFixture.link fab (program 3)
def obj := (raw.toOption.map Prod.snd).get (by decide +kernel)
def im := obj.imagesAt 0 0

private theorem slice {im : Array Word} {pc : Nat} {ws : List Instr}
    (code : (List.range ws.length).map (fun j => im[pc+j]?) =
      ws.map (fun x => some (encode x))) : EncodedAt im pc ws := by
  intro j h
  have eq := congrArg (fun xs => xs[j]?) code
  simpa [h] using eq

theorem compiled : raw = .ok ((),obj) := by
  have ok : raw.toOption.map Prod.snd = some obj := (Option.some_get _).symm
  cases eq : raw with
  | error => rw [eq] at ok;contradiction
  | ok x =>
    rw [eq] at ok
    exact congrArg (fun x => Except.ok ((),x)) (show x.2 = obj from Option.some.inj ok)

theorem linked : Feedback.Layout im 3 := by
  refine ⟨slice (by decide +kernel),slice (by decide +kernel),?_,?_⟩
  · exact ⟨⟨by decide +kernel,by decide +kernel,slice (by decide +kernel),by decide +kernel,by decide⟩,
      slice (by decide +kernel),slice (by decide +kernel),by decide +kernel,by decide,by decide⟩
  · exact ⟨slice (by decide +kernel),slice (by decide +kernel),slice (by decide +kernel),slice (by decide +kernel),by decide⟩

def j : pointDomain.Index := 0
def io (pins : Nat → Word) (start : Nat) : RTProgramInputs r (Nat × Nat) where
  islandStart p _ := p.1
  finishIsland p k := (p.1 + k + p.2,0)
  trigger _ _ := none
  barrier _ _ _ := none
  call id args state := do
    guard (id == 0 && args.isEmpty)
    let site := start+5+44*(state.attempts-1)
    let input := pins (site+10) &&& 8
    return (input,{state with externalState := (site+51, if input == 0 then 10 else 0)})

def state (pins : Nat → Word) (t n : Nat) : RTProgramState r (Nat × Nat) :=
  if n = 0 then {externalState := (t,0),observation := fun _ => observeIsland .master (board pins)} else
  let site := t+5+44*(n-1)
  let input := pins (site+10) &&& 8
  {externalState := (site+51,if input == 0 then 10 else 0)
   attempts := n,cond := input,observation := fun _ => observeIsland .master (board pins)}

def initial (pins : Nat → Word) (t : Nat) : RTProgramState r (Nat × Nat) :=
  {externalState := (t,0),observation := fun _ => observeIsland .master (board pins)}

theorem sample_eq (pins : Nat → Word) (atTick : Nat) :
    sample (board pins) atTick = pins atTick &&& 8 := by
  simp +ground [sample,board,Vector.getD]


def sampleLoop (cap : Nat) : RTProgram r pointDomain := .repeatUntil cap (.masterCall 0 [])

theorem loop_ref (pins : Nat → Word) (t cap : Nat) :
    (sampleLoop cap).referenceNode (io pins t) j (initial pins t) =
      some (state pins t (attempts (board pins) (t+5) cap)) := by
  let step := (RTProgram.masterCall (rig := r) (dom := pointDomain) 0 []).referenceNode (io pins t) j
  have hit (i : Nat) : step {state pins t i with attempts := (state pins t i).attempts+1} =
      some (state pins t (i+1)) := by
    cases i <;> rfl
  have run := runAttempts_firstQualifying step (state pins t) hit cap 0
  have eq : (fun i => (state pins t (0+i+1)).cond != 0) =
      (fun i => sample (board pins) (t+5+44*i+10) != 0) := by
    funext i;rw [Nat.zero_add,sample_eq];rfl
  rw [eq,Nat.zero_add] at run
  exact run

abbrev Arms := RigidIsland r pointDomain × RigidIsland r pointDomain × RigidIsland r pointDomain
def parts (k : RTProgram r pointDomain) : Option Arms :=
  match k with
  | .seq (.seq (.repeatUntil 3 (.masterCall 0 [])) (.constBranch (.island hi) (.island lo))) (.island join) => some (hi,lo,join)
  | _ => none
def arms := (parts obj.rtProgram).get (by decide +kernel)
theorem shape : obj.rtProgram = .seq (.seq (sampleLoop 3)
    (.constBranch (.island arms.1) (.island arms.2.1))) (.island arms.2.2) := by
  have ok : parts obj.rtProgram = some arms := (Option.some_get _).symm
  unfold parts at ok
  split at ok
  · rw [← Option.some.inj ok]
    assumption
  · contradiction


def choice (hit : Bool) := if hit then arms.1 else arms.2.1


def single (x : RigidIsland r pointDomain) := do
  let [site] := x.sites 0 | none
  let requested := x.lead + site.desired.eval 0
  let delay := r.boards[0].trigSkew + r.boards[0].outputDelay site.channel
  guard (delay ≤ requested)
  let .peripheral (.ttlWrite m v) := site.op | none
  return (requested-delay,m,v)

theorem project (isle : RigidIsland r pointDomain) (offset : Nat) (value : Word)
    (ok : single isle = some (offset,1,value)) (obs : IslandObservation) (tick : Nat) :
    isle.projectAt j 0 tick obs =
      some (projectOp .master (tick+offset) obs (.ttlWrite 1 value)) := by
  unfold single at ok
  split at ok <;> try contradiction
  rename_i site sites
  dsimp at ok
  obtain ⟨_,g,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h <;> try contradiction
  rename_i _ _ v op
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  unfold RigidIsland.projectAt
  rw [sites]
  change some (IslandOp.project (tick + (isle.lead + site.desired.eval 0)) obs site.op) = _
  rw [op]
  rfl

abbrev Ref := RTProgramState r (Nat × Nat)
theorem island (pins : Nat → Word) (t : Nat) (isle : RigidIsland r pointDomain)
    (offset dur : Nat) (value : Word)
    (ok : single isle = some (offset,1,value)) (dt : isle.duration.eval 0 = dur)
    (x : Ref) :
    (RTProgram.island isle).referenceNode (io pins t) j x =
      some {x with
        externalState := (x.externalState.1+dur+x.externalState.2,0),
        observation := fun _ => (projectOp .master (x.externalState.1+offset) (x.observation 0)
          (.ttlWrite 1 value)).snapshot} := by
  change ((((isle.projectAt j 0 x.externalState.1 (x.observation 0)).map IslandObservation.snapshot).bind
    (fun first => some (fun i => Fin.cases first Fin.elim0 (i : Fin 1)))).bind fun obs =>
        some ({x with
          externalState := (x.externalState.1+isle.duration.eval 0+x.externalState.2,0)
          observation := obs} : Ref)) = _
  rw [project isle _ _ ok,dt]
  simp only [Option.map_some,Option.bind_some,Option.some.injEq]
  congr 1
  funext i
  have e : i = 0 := by apply Fin.ext;have h : i.val < 1 := i.isLt;change i.val = 0;omega
  rw [e];rfl


def feedbackEnd (pins : Nat → Word) (tick : Nat) (b : Bool) (x : Ref) : Ref :=
  {x with
    externalState := (tick+7+penalty b,0)
    observation := fun _ => observeIsland .master (result pins tick b)}

def fork := RTProgram.constBranch (.island arms.1) (.island arms.2.1)
def rejoin := RTProgram.island arms.2.2

theorem finish (pins : Nat → Word) (t : Nat) (x : Ref) (tick : Nat) (b : Bool)
    (chosen : (x.cond != 0) = b)
    (clock : x.externalState = (tick,penalty b))
    (boardEq : x.observation 0 = observeIsland .master (board pins)) :
    (fork.seq rejoin).referenceNode (io pins t) j x = some (feedbackEnd pins tick b x) := by
  have edge : single (choice b) = some (0,1,bit b) := by cases b <;> decide +kernel
  have width : (choice b).duration.eval 0 = 1 := by cases b <;> decide +kernel
  have write := island pins t _ _ _ _ edge width x
  have stop := island pins t arms.2.2 5 6 0 (by decide +kernel) (by decide +kernel)
  unfold fork rejoin
  rw [RTProgram.referenceNode,RTProgram.referenceNode,chosen]
  have arm : (if b then (RTProgram.island arms.1).referenceNode (io pins t) j x
      else (RTProgram.island arms.2.1).referenceNode (io pins t) j x) =
      (RTProgram.island (choice b)).referenceNode (io pins t) j x := by cases b <;> rfl
  rw [arm,write,Option.bind_some,stop,clock,boardEq]
  have second : masked (bit b) 1 0 = 0 := by cases b <;> decide
  have first : masked 0 1 (bit b) = bit b := by cases b <;> decide
  change some ({externalState := (tick+1+penalty b+6+0,0)
                cond := x.cond
                observation := fun _ => ⟨[⟨tick+1+penalty b+5,ttlAddr,1,masked (masked 0 1 (bit b)) 1 0,none⟩,
                    ⟨tick,ttlAddr,1,masked 0 1 (bit b),none⟩],masked (masked 0 1 (bit b)) 1 0,0,.replicate 2 0,none⟩
                attempts := x.attempts} : Ref) = _
  rw [first,second,show tick+1+penalty b+6+0 = tick+7+penalty b by omega,
    show tick+1+penalty b+5 = tick+6+penalty b by omega]
  rfl

open Call CoreDefs Preparation

abbrev row := obj.plans 0
def acceptId (t : RelocTerm) (id : Nat) : Bool :=
  match t with
  | .wideBranch .. => false
  | .branchRel .. => id == 8
  | .constBranch .. => id == 11
  | .jumpAbs dest => id == 15 && dest == 19
  | _ => true

def checkId (p : ProgramCFG.Block pointDomain × Nat) := acceptId p.1.term p.2

theorem id_rule {id xs t} (placed : Placed row 0 id xs t) : acceptId t id := by
  have law : row.blocks.zipIdx.all checkId := by decide +kernel
  obtain ⟨a,h,rfl⟩ := Option.map_eq_some_iff.mp placed.1
  exact List.all_eq_true.mp law (a,id) (by simp [List.mem_zipIdx_iff_getElem?,h])


theorem layout_sites :
    Placed row 0 8 footerWords (.branchRel latchReg 2 9) ∧
    Placed row 0 11 [] (.constBranch condReg 16 12) ∧
    Placed row 0 15 [] (.jumpAbs 19) := by
  obtain ⟨stop,h⟩ := obj.control_sites 0 0
  obtain ⟨wide,h⟩ := h
  rw [shape,ControlShape] at h
  obtain ⟨exit,h,_⟩ := h
  rw [ControlShape] at h
  obtain ⟨mid,loop,arms⟩ := h
  rw [sampleLoop,ControlShape,ite_eq_left (by decide)] at loop
  obtain ⟨init,_,footer,_,_,_,_,tail,saved⟩ := loop
  simp only [Nat.lt_irrefl,ite_false] at saved
  rw [ControlShape] at arms
  obtain ⟨split,bypass,_,branch,_,jump,_⟩ := arms
  have narrow {id xs r y n bal} (p : Placed row 0 id xs (.wideBranch r y n bal)) : False := by
    exact Bool.false_ne_true (id_rule p)
  simp only [Reach.select] at tail branch jump
  split at tail
  · exact (narrow tail).elim
  split at branch
  · exact (narrow branch).elim
  simp at jump
  have k : footer = 8 := by simpa [acceptId] using id_rule tail
  have m : split = 11 := by simpa [acceptId] using id_rule branch
  have n : bypass = 15 ∧ exit = 19 := by simpa [acceptId] using id_rule jump
  rw [k,saved.1] at tail
  rw [m,n.1] at branch
  rw [n.1,n.2] at jump
  exact ⟨tail,branch,jump⟩


theorem joined {pins} {s : Master.State} {b}
    (q : Ready s) (pc : s.pc = 15) (data : s.ext.board = board pins)
    (cond : Cell s.toCoreState 29 (flagWord b) s.wallClock) :
    ∃ u, Path im s u (11+penalty b) effects ∧ u.pc = 22 ∧
      u.ext.board = mark pins (s.wallClock+10) b ∧ u.stk = s.stk ∧
      u.stkReadReadyAt = s.stkReadReadyAt := by
  have entry : Entry row 11 s := by unfold Entry;rw [pc];decide +kernel
  have eff {x : Master.State} (v : Bool) (ready : Ready x) (bx : x.ext.board = board pins)
      (xp : Entry row (if v then 16 else 12) x) :
      ∃ y, Path im x y 1 effects ∧ Entry row (if v then 19 else 15) y ∧
        y.ext.board = mark pins x.wallClock v ∧ y.stk = x.stk ∧
        y.stkReadReadyAt = x.stkReadReadyAt := by
    have site : x.pc = if v then 21 else 19 :=
      Option.some.inj (xp.symm.trans (by cases v <;> decide +kernel))
    obtain ⟨y,d,o⟩ := Body.edge ready (mask := 1) (value := bit v) (a := .xp 1 0)
      (b := .imm (if v then 1 else 0))
      (by rw [bx];exact (by decide : (#v[8,0,0,0] : Vector Word 4).getD 0 0 &&& 1 = 0))
      (by rw [bx];simp [board]) (by rw [site];cases v <;> decide)
      (by decide) rfl (by cases v <;> rfl)
    have code : EncodedAt im x.pc [word v] := by
      rw [site]
      cases v
      · exact linked.choice.miss
      · exact linked.choice.hit
    refine ⟨y,d.path code (by simp [Instr.pcIndependent]),?_,?_,d.held.stack,d.held.read⟩
    · unfold Entry
      rw [show y.pc = x.pc+1 from d.pc,site]
      cases v <;> decide +kernel
    · rw [o];simp only [Master.write,bx]
      rw [show (board pins).ttl = 0 from rfl,show masked 0 1 (bit v) = bit v by cases v <;> decide]
      rfl
  obtain ⟨u,p,up,out,rest⟩ := Feedback.choice (w := effects) (pre := fun x => x = board pins)
    data (effect := fun v t _ => mark pins t v) (cost := fun _ => 1) layout_sites.2.1
    layout_sites.2.2 (fun v x => eff (x := x) v) q entry cond
  exact ⟨u,p,Option.some.inj (up.symm.trans (by decide +kernel)),out,rest⟩


def checkpoint (s : Master.State) (dt : Nat) (i : Nat) (x : Master.State) : Prop :=
  x.wallClock = s.wallClock+44*i+dt ∧ x.ext.board = s.ext.board ∧
  x.stk = s.stk ∧ x.stkReadReadyAt = s.stkReadReadyAt ∧ readable x

theorem retries {s : Master.State}
    (q : Ready s) (pc : s.pc = 5) (rd : readable s)
    (c : Cell s.toCoreState 31 3 s.wallClock) :
    ∃ u, Pass im s u (44*(attempts s.ext.board s.wallClock 3 - 1)+41) effects ∧
      u.pc = 15 ∧ Cell u.toCoreState 29
        (flagWord (decision s.ext.board s.wallClock 3 != 0)) u.wallClock := by
  let hit := fun i => sample s.ext.board (s.wallClock+44*i+10) != 0
  have start : Entry row 2 s := by unfold Entry;rw [pc];decide +kernel
  have contract : Iteration row 0 2 8 effects hit 28 (checkpoint s 0) (checkpoint s 28) := by
    refine ⟨fun _ h => .inr (.inr h),?_,?_⟩
    · intro i x n qx xp hx bound count
      obtain ⟨time,data,stack,win,read⟩ := hx
      have site : x.pc = 5 := Option.some.inj (xp.symm.trans (by decide +kernel))
      obtain ⟨y,a,yp,res⟩ := linked.retry.callee.run (w := outputs) qx site
        (by decide) read (.inr (.inr rfl)) (.inr (.inl rfl)) (.inl rfl)
      obtain ⟨z,b,zp,cond⟩ := normalize_run (w := fun i => i = 29) a.next
        (by rw [yp];decide) (im := im) (by rw [yp];exact linked.retry.normalize) _ res rfl
      have path := (a.widen (z := effects) (fun _ x => .inl x)).thenDo
        (b.widen (fun _ x => .inr (.inl x)))
      refine ⟨z,path.toPath,?_,⟨?_,path.board.trans data,path.stack.trans stack,
        path.window.trans win,path.gpio read⟩,b.keep_cell (a.keep_cell count (by simp [outputs])) (by decide),?_⟩
      · unfold Entry;rw [zp,yp];decide +kernel
      · rw [path.clock,time]
      · rw [time,data] at cond;exact cond
    · intro i x y hx _ p
      obtain ⟨time,data,stack,win,read⟩ := hx
      refine ⟨?_,p.board.trans data,p.stack.trans stack,p.window.trans win,p.gpio read⟩
      rw [p.clock,time];omega
  obtain ⟨u,path,up,test,x,hx,p⟩ := contract.run layout_sites.1 q start 0 2
    ⟨rfl,rfl,rfl,rfl,rd⟩ (by decide) c
  simp only [Nat.zero_add] at path test
  exact ⟨u,⟨path,p.board.trans hx.2.1,p.stack.trans hx.2.2.1,p.window.trans hx.2.2.2.1,
    fun _ => p.gpio hx.2.2.2.2⟩,Option.some.inj (up.symm.trans (by decide +kernel)),test⟩


theorem realizes {s : Master.State} {pins t} (input : InputState s pins t) :
    let chosen := select pins t 3
    let tick := armTick pins t 3
    ∃ k u, runImage im k s = some u ∧ Straight.Stopped u ∧ u.pc = 30 ∧
      u.wallClock = tick+9+penalty chosen ∧ u.ext.board = result pins tick chosen ∧
      protects s u := by
  obtain ⟨m,s,init,q,ok,sp,st,sb,c,stk,rd,sent,frame⟩ := linked.beginRun input
  obtain ⟨x,a,xp,test⟩ := retries q sp ok c
  obtain ⟨k,u,run,stopped,pc,clock,out,p,r,g,f⟩ :=
    linked.choice.run (s := x) (joined a.next xp (a.board.trans sb) test)
  obtain ⟨j,path⟩ := a.run
  refine ⟨m+(j+k),u,?_,stopped,pc,?_,?_,p.trans (a.stack.trans stk),r.trans (a.window.trans rd),
    g.trans (a.sent.trans sent),frame.trans (a.keep.trans f)⟩
  · rw [runImage_add,init,Option.bind_some,runImage_add,path];exact run
  · rw [clock,a.clock,sb,st];rfl
  · rw [out,a.clock,sb,st];rfl

theorem matches_reference {pins : Nat → Word} {t : Nat} {s : Master.State}
    (input : InputState s pins t) :
    let count := attempts (board pins) (t+5) 3
    ∃ a k u, raw = .ok ((),obj) ∧ obj.rtProgram.reference (io pins t) j (initial pins t) = some a ∧
      runImage (obj.imagesAt 0 0) k s = some u ∧
      (∀ i, a.observation i = observeIsland .master u.ext.board) ∧
      a.attempts = count ∧ a.externalState.1+2 = u.wallClock ∧ Straight.Stopped u ∧
      u.pc = 30 ∧ protects s u := by
  obtain ⟨k,u,run,halt,pc,endTime,out,frame⟩ := realizes input
  let n := attempts (board pins) (t+5) 3
  let x := state pins t n
  have pos : 0 < n := positive _ _ 2
  have nz := Nat.ne_of_gt pos
  have chosen : (x.cond != 0) = select pins t 3 := by
    unfold select decision
    rw [sample_eq]
    simp only [x,state,nz,↓reduceIte,n]
  have start : x.externalState = (armTick pins t 3,penalty (select pins t 3)) := by
    rw [← chosen]
    simp only [x,state,nz,↓reduceIte,armTick,penalty,bne_iff_ne,ne_eq,ite_not,beq_iff_eq]
    unfold n; rfl
  have obs : x.observation 0 = observeIsland .master (board pins) := by simp [x,state,nz]
  have joined := finish pins t x _ _ chosen start obs
  have ref : obj.rtProgram.reference (io pins t) j (initial pins t) =
      some (feedbackEnd pins (armTick pins t 3) (select pins t 3) x) := by
    unfold RTProgram.reference
    rw [shape,RTProgram.referenceNode,RTProgram.referenceNode,loop_ref,Option.bind_some]
    rw [show (fork.seq rejoin).referenceNode (io pins t) j x =
      (fork.referenceNode (io pins t) j x).bind (rejoin.referenceNode (io pins t) j) by
        rw [RTProgram.referenceNode]] at joined
    change Option.map _ ((fork.referenceNode (io pins t) j x).bind (rejoin.referenceNode (io pins t) j)) = _
    rw [joined];rfl
  refine ⟨_,k,u,compiled,ref,run,?_,?_,?_,halt,pc,frame⟩
  · intro i;rw [out];rfl
  · change x.attempts = n
    simp [x,state,nz]
  · rw [endTime];simp only [feedbackEnd];omega


def tape (atTick : Nat) : Nat → Word := fun tick => if tick == atTick then 8 else 0

def inspect (image : Array Word) (pins : Nat → Word) :
    Except String (List ImageReplay.Event × Nat) := do
  let log ← ImageReplay.replay .master image (enter pins 0) 128
  return (log.events.toList,log.parkedAt)

def wrongBranch := im.set! 15 (encode (conditionalWord 0 6))
def skipped := im.set! 2 (encode (.glo retryReg 2))
def earlyJoin := im.set! 20 (encode (.clo ptrAddr 23 .pause))

private def compare (input tick : Nat) (hit : Bool) : Except String Unit := do
  let pins := tape input
  let some oracle := obj.rtProgram.reference (io pins 0) j (initial pins 0)
    | throw "missing source history"
  let expected := ((oracle.observation 0).trace.reverse.map
    (fun e => (⟨e.cycle,.ttl e.value⟩ : ImageReplay.Event)),oracle.externalState.1+3)
  -- Stopped counts through shutdown. parkedAt is the first hold tick, one cycle later.
  let second := tick+6+penalty hit
  unless expected == ([⟨tick,.ttl (bit hit)⟩,⟨second,.ttl 0⟩],second+4) do
    throw "unexpected physical clock"
  unless (← inspect im pins) == expected do throw "dispatch disagrees with source"

private def payload (n : Nat) : CompileM r Unit := do
  for _ in [:n] do
    CompileM.setTtl gate true
    CompileM.Core.wait (20·ns)
    CompileM.setTtl gate false
    CompileM.Core.wait (20·ns)

private def experiment (n : Nat) (isLoop : Bool) : CompileM r Unit := do
  let read ← Tests.MachineFixture.subroutine 0 0 sensor
  CompileM.masterCall read.id
  if isLoop then CompileM.repeatUntil 2 (payload n *> CompileM.masterCall read.id)
  else CompileM.constBranch (CompileM.setTtl gate true) (payload n)

private def pulseLog (start : Nat) : List ImageReplay.Event :=
  (List.range 32).map fun i => ⟨start+i*5,.ttl (bit (i%2 == 0))⟩

private def longFeedback : Except String Unit := do
  for loop in [false,true] do
    let (_,small) ← Tests.MachineFixture.link fab (experiment 2 loop)
    let (_,large) ← Tests.MachineFixture.link fab (experiment 16 loop)
    let image := large.imagesAt 0 0
    unless (small.imagesAt 0 0).size == (if loop then 47 else 40) &&
        image.size == (if loop then 189 else 182) do throw "feedback width selection"
    for hit in [false,true] do
      let log ← ImageReplay.replay .master image (enter (fun _ => if hit then 8 else 0) 0) 1024
      let (events,park) := match loop,hit with
        | false,false => (pulseLog 42,215)
        | false,true => ([⟨42,.ttl 1⟩],46)
        | true,true => (pulseLog 33,239)
        | true,false => (pulseLog 33 ++ pulseLog 239,445)
      unless log.events.toList == events && log.parkedAt == park do
        throw s!"wide feedback timing (loop={loop}, hit={hit})"

def check : Except String Unit := do
  longFeedback
  compare 15 56 true
  compare 59 100 true
  compare 103 144 true
  compare 0 144 false
  -- Every mutation must reach a real HOLD. A fetch error fails the test.
  let err ← inspect wrongBranch (tape 15)
  unless err == ([⟨56,.ttl 0⟩,⟨72,.ttl 0⟩],76) && err != (← inspect im (tape 15)) do
    throw "wrong branch"
  let short ← inspect skipped (tape 103)
  unless short == ([⟨100,.ttl 0⟩,⟨116,.ttl 0⟩],120) && short != (← inspect im (tape 103)) do
    throw "skipped third sample"
  let drift ← inspect earlyJoin (tape 0)
  unless drift == ([⟨144,.ttl 0⟩,⟨159,.ttl 0⟩],163) && drift != (← inspect im (tape 0)) do
    throw "incorrect rejoin"
