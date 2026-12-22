import Pipeline.RTMQ.Experiment.Refinement
import Pipeline.RTMQ.Experiment.Run
import Pipeline.RTMQ.Bootstrap
import RTMQ.Checker.Reentry
import RTMQ.Checker.CsrFrame
namespace Tests.Reentry
open RTMQ RTMQ.Spec RTMQ.IR RTMQ.Lowering CatSeq
open RTMQ.Lowering.Reentry Call.Pulse
abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
def fab : SyncFabric rack := .single 0
def source : IdleInvariant rack := {board := fun _ => {pins := ⟨0,0⟩}}
def target : IdleInvariant rack := {board := fun _ => {pins := ⟨1,0⟩}}
def input (ttl : Word) : (i : BoardId rack) → IslandChecker.State rack.boards[i].kind
  | ⟨0,_⟩ => {ext := {board := {ttl}}, rsm := 4, stk := 192}
def trial := CheckedTransition.check source target "empty" fab (input 0)
  (wait (320·ns))
def gate : TtlOut rack := .master 0 rfl 0
def set (b : Bool) : ProgramM rack Unit := do
  if b then gate.high else gate.low
  wait 320·ns
def pulse : ProgramM rack Unit := do
  gate.high
  wait 160·ns
  gate.low
  wait 160·ns

def slot := CheckedTransition.check target target "repump" fab (input 0) pulse
def xs : List TimedWord := [.issue (.amk ttlAddr (.xp 1 0) (.imm 1) .next),.timer 0 38,
  .issue (.amk ttlAddr (.xp 1 0) (.imm 0) .next),.timer 0 38]
def registered := slot.toOption.get (by decide +kernel)
def image := (registered.replay.runAt 0 (by decide)).1
def changes : List Change := [(0,1),(40,0)]
theorem pulse_trace : Trace 1 0 xs changes := by
  let h := (inspectTrace 1 0 xs).get (by decide +kernel)
  have eq : h.val = changes := by decide +kernel
  exact eq ▸ h.property

theorem safe : Covers ⟨1,0⟩ ⟨1,0⟩ 1 changes :=
  last [(0,1)] 40 (v := 0) rfl rfl

def reset (ttl : Word) : Master.State := {ext := {board := {ttl}}, rsm := 4, stk := 192}
theorem start (ttl : Word) : Active ⟨0,0⟩ 0 1 (reset ttl) :=
  ⟨⟨⟨⟨⟨⟨rfl,rfl,rfl,by change 0 < ichCapacity;decide⟩,rfl⟩,rfl,rfl,rfl⟩,by
    simp [linkReadable,reset,Vector.getD,Peripherals.selector,BoardIO.selector]⟩,by simp [reset,Vector.getD],by simp [reset]⟩,by
    rw [audited];simp [IdlePins.matches,reset,Vector.getD]⟩

theorem counterexample : trial.isOk ∧ (source.auditAt 0 (input 1 0)).isOk ∧
    ¬ Covers ⟨0,0⟩ ⟨1,0⟩ 1 [] ∧
    (trial.toOption.bind fun t =>
      let v := t.replay.runAt 0 (by decide)
      (runImage v.1 v.2.fetches (input 1 0)).map fun u =>
        (target.auditAt 0 u).isOk) = some false :=
  ⟨by decide +kernel,by decide +kernel,fun h => (by decide : ¬ IdlePins.matches ⟨1,0⟩ 1)
    (h 1 rfl),by decide +kernel⟩

open RTMQ.Controller.Recovery
def boot := Bootstrap.prepare fab target source.board 12 [⟨0,12,.bootEntry,true⟩] (input 1) (set false)
def coldStart := (boot.toOption.get (by decide +kernel)).2
def bootWords := (coldStart.images[0]?).get (by decide +kernel) |>.2
def cold : List TimedWord := [.issue (.amk ttlAddr (.xp 1 0) (.imm 0) .next),.timer 0 78]

theorem placed {im : Array Word} {pc : Nat} {ws : List Instr}
    (code : (List.range ws.length).map (fun j => im[pc+j]?) =
      ws.map (fun x => some (encode x))) : EncodedAt im pc ws := by
  intro j h
  have eq := congrArg (fun xs => xs[j]?) code
  simpa [h] using eq

abbrev Idle := Active ⟨1,0⟩ 0 1

theorem bootstrap {s : Master.State} (stack : s.stk = 192) (a : Active ⟨0,0⟩ 0 1 s) (p : s.pc = 0) :
    ∃ u, runImage bootWords 4 s = some u ∧ Idle u ∧ u.wallClock = s.wallClock + 80 ∧
      u.ext.board = drive 1 s.wallClock s.ext.board (0,0) ∧ u.pc = 4 ∧ Bootstrap.boundary (r := rack) (i := 0) u := by
  have trace : Trace 1 0 cold [(0,0)] := by
    let h := (inspectTrace 1 0 cold).get (by decide +kernel)
    have eq : h.val = [(0,0)] := by decide +kernel
    exact eq ▸ h.property
  have code : EncodedAt bootWords s.pc (cold.flatMap TimedWord.words) := by
    rw [p];apply placed;decide +kernel
  obtain ⟨u,run,next,d,board⟩ := Reentry.run trace (dst := ⟨1,0⟩)
    (last [] 0 (v := 0) rfl rfl) code (by rw [p];decide) a
  have low := terminated (xs := (cold.flatMap TimedWord.words).take 3) d.run
  refine ⟨u,run,next,d.clock,board,by rw [d.pc,p];rfl,?_⟩
  have r := next.core.toReady
  simp +ground [Bootstrap.boundary,d.held.stack,stack,r.enabled,r.clock,r.free,r.clear,r.aligned,
    r.idle,low,r.clean,RegisterWindow.taskFloor]

theorem task {s : Master.State} (a : Idle s) (p : s.pc = 0) :
    ∃ u, runImage image 8 s = some u ∧ Idle u ∧ u.wallClock = s.wallClock + 80 ∧
      u.ext.board = changes.foldl (drive 1 s.wallClock) s.ext.board ∧ Call.Untouched s u ∧
      u.gloStaged = none ∧ u.pc = s.pc+8 := by
  have code : EncodedAt image s.pc (xs.flatMap TimedWord.words) := by
    rw [p];apply placed;decide +kernel
  obtain ⟨u,run,next,d,board⟩ := Reentry.run pulse_trace safe code (by rw [p];decide) a
  exact ⟨u,run,next,d.clock,board,d.held,terminated (xs := (xs.flatMap TimedWord.words).take 7) d.run,d.pc⟩

open RTMQ.Assembly
def physical : AddressMap rack := ⟨fun _ => ⟨0,0⟩,by decide⟩
def abi : RTMQ.Controller.Protocol := {
  command := 1, args := 2, status := 3, decision := 4, state := 6, stopTag := 7,
  capacity := 8, capacityFits := by decide}
def resident := Primary.prepare fab target physical abi (fun i h => False.elim
  (h (Fin.ext (by have hi := i.isLt;change i.val < 1 at hi; change i.val = 0;omega)))) 30

def install (pkg : Except String (Experiment.Package fab target)) : Except String (Array Word) := do
  let installed ← (← resident).link (some (← pkg))
  let some (_,im) := installed[0]? | throw "missing board"
  return im.words
def tasks (a := abi) := Experiment.compileTasks #[registered] a
def twice := Experiment.compileRun (.seq (.step registered) (.step registered))
def service := (install (tasks abi)).toOption.get (by decide +kernel)
def linked := (install twice).toOption.get (by decide +kernel)

def fresh : Master.State := {ext := {board := {}}}
def submit (s : Master.State) (epoch selector count : Word)
    (index : Word := 0) (cmd := Primary.runOpcode) := do
  let t := s.wallClock + 30
  let a ← receiveData s t 2 count epoch
  let d ← receiveData a (t+5) 4 selector index
  let c ← receiveData d (t+10) 1 epoch cmd
  return c

def launch (im : Array Word) (selector count : Word) (index : Word := 0) :=
  (runImage im 32 fresh).bind fun s => submit s 1 selector count index

/-- Deliver only the last packet, exactly one tick after a local send.
No synthetic state/epoch is inserted into the Controller's memory. -/
def selfDelivery (s : Master.State) := do
  let (t,f) ← s.ext.sent.head?
  guard (f[3] == 0 && s.wallClock == t+1 && !f[2].getLsbD 20)
  receiveData s (t+1) (f[2].truncate 20) f[1] f[0]

def experiment := do
  let a ← launch linked 1 1
  let b ← selfDelivery (← runImage linked 153 a)
  let c ← selfDelivery (← runImage linked 26 b)
  runImage linked 19 c

def selected (stop : Bool) := do
  let a ← launch service 1 2
  let b ← runImage service 138 a
  let c ← if stop then receiveData b b.wallClock 7 1 1 else some b
  let d ← selfDelivery (← runImage service 36 c)
  let e ← if stop then some d else selfDelivery (← runImage service 112 d)
  let f ← selfDelivery (← runImage service 26 e)
  runImage service 19 f

def returned (s : Master.State) :=
  s.pc == 33 && s.rsm == 2 && s.holdAt == some (s.wallClock+1) &&
  !s.resumeMisaligned && s.stk == 0 && (target.auditAt 0 s).isOk && s.ext.scratch[12] == 1

def observe (s : Master.State) :=
  (returned s,s.wallClock,s.ext.scratch[13],s.ext.board.trace)

theorem run_exit : experiment.map observe = some (true,630,1,
    [⟨446,ttlAddr,1,0,none⟩,⟨406,ttlAddr,1,1,none⟩,⟨323,ttlAddr,1,0,none⟩,⟨283,ttlAddr,1,1,none⟩]) := by
  decide +kernel
theorem selected_exit : (selected false).map observe = some (true,943,2,
    [⟨749,ttlAddr,1,0,none⟩,⟨709,ttlAddr,1,1,none⟩,⟨427,ttlAddr,1,0,none⟩,⟨387,ttlAddr,1,1,none⟩]) := by
  decide +kernel
theorem request_during_first_call : (selected true).map observe = some (true,621,1,
    [⟨427,ttlAddr,1,0,none⟩,⟨387,ttlAddr,1,1,none⟩]) := by
  decide +kernel

def fault (s : Master.State) :=
  s.rsm == 0 && s.holdAt.isSome && s.ext.board.trace.isEmpty && s.ext.scratch[12] == 0

theorem badEpoch : ((launch service 2 1).bind (runImage service 108)).any fault := by decide +kernel
theorem badIndex : ((launch service 1 1 1).bind (runImage service 130)).any fault := by decide +kernel
theorem badImport : (install (tasks {abi with decision := 700})).isOk = false := by decide +kernel

def atFirst := (launch service 1 2).bind (runImage service 141)


private theorem got {a : Except String α} {x} (h : a.toOption = some x) : a = .ok x := by
  cases a <;> first | contradiction | simp_all [Except.toOption]

def controller := resident.toOption.get (by decide +kernel)
def payload := twice.toOption.get (by decide +kernel)
def selector := (tasks abi).toOption.get (by decide +kernel)

theorem produced : (payload.boards.toList.map Prod.fst = [0] ∧ payload.accepts abi 30) ∧
    (selector.boards.toList.map Prod.fst = [0] ∧ selector.accepts abi 30) := by
  have run : twice = .ok payload := got (Option.some_get _).symm
  have tab : tasks abi = .ok selector := got (Option.some_get _).symm
  obtain ⟨⟨_,_,_,x⟩,closed⟩ := Experiment.compiled_run run
  obtain ⟨⟨_,_,_,y⟩,_,imports⟩ := Experiment.compiled_tasks tab
  exact ⟨⟨x,closed _ _⟩,⟨y,(imports _ _).mpr ⟨rfl,rfl⟩⟩⟩

def atBlock (pkg : Experiment.Package fab target) (idx pc : Nat) : Bool := (Option.isSome do
  let (_,obj) ← controller.boards[0]?
  let (_,payload) ← pkg.boards[0]?
  let blocks := Primary.Resident.combined obj payload
  let (sym,_) ← linkProgram blocks
  let blk ← blocks[idx]?
  guard (sym.entryPc[idx]? == some pc)
  guard (blk.body == xs.flatMap TimedWord.words))

theorem body_at {p : Except String (Experiment.Package fab target)} {pkg im}
    (made : p = .ok pkg) (members : pkg.boards.toList.map Prod.fst = [0])
    (installed : install p = .ok im)
    (idx pc : Nat) (h : atBlock pkg idx pc) : EncodedAt im pc (xs.flatMap TimedWord.words) := by
  have r : resident = .ok controller := got (Option.some_get _).symm
  simp only [install,r,made,bind,Except.bind,pure,Except.pure] at installed
  cases link : controller.link (some pkg) with
  | error e => simp [link] at installed
  | ok fleet =>
    obtain ⟨_,_,placed⟩ := Primary.Resident.resolved link
    let entry := (controller.boards[0]?).get (by decide +kernel)
    have id : entry.1 = 0 := by decide +kernel
    have c : controller.boards[0]? = some (0,entry.2) := by rw [← id];exact (Option.some_get _).symm
    obtain ⟨image,o,sym,pos,get,linked,_,_,site⟩ := placed 0 0 _ c
    rw [link] at installed
    simp only [pos] at installed
    cases installed
    have chosen : pkg.boards[0]? = some (0,o) := by
      rw [← Array.getElem?_toList]
      generalize pkg.boards.toList = entries at members get ⊢
      cases entries with
      | nil => contradiction
      | cons pair others =>
        rcases pair with ⟨i,q⟩
        simp at members
        obtain ⟨rfl,rfl⟩ := members
        simp at get
        cases get;rfl
    simp [atBlock,c,chosen,linked,guard] at h
    cases hb : (Primary.Resident.combined entry.2 o)[idx]? with
    | none => simp [hb] at h
    | some b =>
      rw [hb,Option.bind_some] at h
      split at h <;> try contradiction
      rename_i dest
      simp [Option.bind_some] at h
      obtain ⟨loc⟩ := site idx _ hb
      rw [loc.entry] at dest
      cases dest
      split at h <;> try contradiction
      rename_i body
      rw [← body]
      intro j hj
      have part := loc.encoded j (by simp;omega)
      simpa [List.getElem_append_left hj] using part

theorem relocated_run :
    EncodedAt linked 184 (xs.flatMap TimedWord.words) ∧
    EncodedAt linked 208 (xs.flatMap TimedWord.words) ∧
    EncodedAt service 231 (xs.flatMap TimedWord.words) := by
  have a : twice = .ok payload := got (Option.some_get _).symm
  have b : tasks abi = .ok selector := got (Option.some_get _).symm
  have x : install twice = .ok linked := got (Option.some_get _).symm
  have y : install (tasks abi) = .ok service := got (Option.some_get _).symm
  exact ⟨body_at a produced.1.1 x 31 184 (by decide +kernel),
    body_at a produced.1.1 x 36 208 (by decide +kernel),
    body_at b produced.2.1 y 39 231 (by decide +kernel)⟩


def firstRun := (launch linked 1 1).bind (runImage linked 97)
def finishCall (im : Array Word) (x : Option Master.State) :=
  x.bind (runImage im 8) |>.bind (runImage im 7)
def secondRun := (finishCall linked firstRun).bind (runImage linked 9)
def returnedFirst := finishCall service atFirst
def visit := do
  let x ← returnedFirst
  let y ← selfDelivery (← runImage service 18 x)
  runImage service 79 y

theorem every_call {s : Master.State} (a : Idle s)
    {im : Array Word} (whereAt : (im = linked ∧ (s.pc = 184 ∨ s.pc = 208)) ∨
      (im = service ∧ s.pc = 231)) :
    ∃ u, runImage im 8 s = some u ∧ Idle u ∧ u.wallClock = s.wallClock + 80 ∧
      u.ext.board = changes.foldl (drive 1 s.wallClock) s.ext.board ∧ Call.Untouched s u ∧
      u.gloStaged = none ∧ u.pc = s.pc+8 := by
  have code : EncodedAt im s.pc (xs.flatMap TimedWord.words) := by
    rcases whereAt with ⟨rfl,h|h⟩|⟨rfl,h⟩ <;> rw [h]
    · exact relocated_run.1
    · exact relocated_run.2.1
    · exact relocated_run.2.2
  have bound : s.pc + (xs.flatMap TimedWord.words).length < ichCapacity := by
    rcases whereAt with ⟨_,h|h⟩|⟨_,h⟩ <;> rw [h] <;> decide
  obtain ⟨u,run,next,d,board⟩ := Reentry.run pulse_trace safe code bound a
  exact ⟨u,run,next,d.clock,board,d.held,terminated
    (xs := (xs.flatMap TimedWord.words).take 7) d.run,d.pc⟩

def boundaryOk (p : Nat) (s : Master.State) :=
  s.pc < ichCapacity && s.pc == p && s.stk == 192 && s.gloStaged.isNone && s.holdAt.isNone && !s.resumeMisaligned &&
  s.wallClock == s.fetchAt && s.ext.deadline.isNone && s.rsm == 4 &&
  !s.pendingResume && s.chiStaged.isNone &&
  decide (linkReadable s) && s.ext.board.dio.getD 0 0 &&& 1 == 0 &&
  s.ext.board.trace.head?.all (fun e => e.cycle < s.wallClock) &&
  (target.auditAt 0 s).isOk

theorem reachable (x : Option Master.State) (p : Nat) (h : x.any (boundaryOk p)) :
    ∃ s, x = some s ∧ s.pc = p ∧ s.stk = 192 ∧ s.gloStaged = none ∧ Idle s := by
  cases x with
  | none => contradiction
  | some s =>
  change boundaryOk p s = true at h
  simp only [boundaryOk,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none,
    Bool.not_eq_true',decide_eq_true_eq,Option.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fit,pc⟩,stk⟩,lo⟩,free⟩,align⟩,clk⟩,dl⟩,en⟩,clear⟩,clean⟩,lnk⟩,dir⟩,past⟩,audit⟩ := h
  exact ⟨s,rfl,pc,stk,lo,⟨⟨⟨⟨⟨⟨free,align,clk,fit⟩,dl⟩,en,clear,clean⟩,lnk⟩,dir,past⟩,audit⟩⟩

def exitOk (pc : Nat) (s : Master.State) :=
  s.stk == 0 && s.pc == pc && (target.auditAt 0 s).isOk &&
    s.holdAt.isNone && s.ext.deadline.isNone

def Visit (im : Array Word) (x : Option Master.State) (atPc back : Nat) : Prop :=
  ∃ s u v, x = some s ∧ s.pc = atPc ∧ s.stk = 192 ∧ s.gloStaged = none ∧ Idle s ∧
    runImage im 8 s = some u ∧ Idle u ∧ u.wallClock = s.wallClock+80 ∧
    u.ext.board = changes.foldl (drive 1 s.wallClock) s.ext.board ∧
    u.stk = 192 ∧ u.gloStaged = none ∧ u.pc = atPc+8 ∧
    runImage im 7 u = some v ∧ finishCall im x = some v ∧ exitOk back v

theorem entered {im : Array Word} {x : Option Master.State} {atPc back : Nat}
    (h : x.any (boundaryOk atPc))
    (whereAt : (im = linked ∧ (atPc = 184 ∨ atPc = 208)) ∨ (im = service ∧ atPc = 231))
    (ret : (finishCall im x).any (exitOk back)) : Visit im x atPc back := by
  obtain ⟨s,hx,pc,stk,lo,idle⟩ := reachable x atPc h
  subst atPc
  obtain ⟨u,run,out,clock,board,held,low,ip⟩ := every_call idle whereAt
  obtain ⟨v,attached,ok⟩ := by
    simp only [Option.any_eq_true] at ret
    exact ret
  refine ⟨s,u,v,hx,rfl,stk,lo,idle,run,out,clock,board,held.stack.trans stk,low,ip,?_,attached,ok⟩
  simpa [finishCall,hx,run] using attached

theorem firstRun_ok : Visit linked firstRun 184 176 :=
  entered (by decide +kernel) (.inl ⟨rfl,.inl rfl⟩) (by decide +kernel)

theorem secondRun_ok : Visit linked secondRun 208 200 :=
  entered (by decide +kernel) (.inl ⟨rfl,.inr rfl⟩) (by decide +kernel)

theorem atFirst_ok : Visit service atFirst 231 223 :=
  entered (by decide +kernel) (.inr ⟨rfl,rfl⟩) (by decide +kernel)

theorem visit_ok : Visit service visit 231 223 :=
  entered (by decide +kernel) (.inr ⟨rfl,rfl⟩) (by decide +kernel)

/-- Both calls in the straight-line Experiment, and two visits to the same
selector entry. Each second visit is derived from the first return. -/
theorem repeated :
    Visit linked firstRun 184 176 ∧ Visit linked secondRun 208 200 ∧
    Visit service atFirst 231 223 ∧ Visit service visit 231 223 := by
  exact ⟨firstRun_ok,secondRun_ok,atFirst_ok,visit_ok⟩

theorem images_protected : CsrFrame.clean service true ∧ CsrFrame.clean linked true ∧
    CsrFrame.clean bootWords true := by decide +kernel

theorem bad_csr :
    (runImage #[encode (.clo faiAddr 1 .next)] 1 fresh).isNone ∧
    (runImage #[encode (.clo macAddr 1 .next)] 1 fresh).isNone ∧
    (runImage #[encode (.clo bplAddr 1 .next)] 1 fresh).isNone := by decide +kernel

end Tests.Reentry
