import RTMQ.Conversion.ProgramToMachine.Feedback
namespace RTMQ.Lowering.Feedback
open RTMQ.Spec RTMQ.IR CoreDefs Preparation Call RTProgramCompiler
variable {s u : Master.State} {im : Array Word} {site : Nat} {b : Bool}

def word (b : Bool) : Instr := .amk ttlAddr (.xp 1 0) (.imm (if b then 1 else 0)) .next
def bit (b : Bool) : Word := if b then 1 else 0

structure Choice (im : Array Word) (site : Nat) : Prop where
  miss : EncodedAt im (site+4) [word false]
  hit : EncodedAt im (site+6) [word true]
  rejoin : EncodedAt im (site+7) (linearWait 5 ++ [word false])
  endCode : EncodedAt im (site+13) Straight.shutdown
  room : site+15 < ichCapacity

def board (pins : Nat → Word) : MasterState := {dio := #v[8,0,0,0],extTtlIn := pins}
def mark (pins : Nat → Word) (tick : Nat) (b : Bool) : MasterState :=
  {board pins with ttl := bit b, trace := [⟨tick,ttlAddr,1,bit b,none⟩]}

def penalty (b : Bool) := if b then 0 else 10

def result (pins : Nat → Word) (tick : Nat) (b : Bool) : MasterState :=
  {board pins with trace :=
    [⟨tick+6+penalty b,ttlAddr,1,0,none⟩,⟨tick,ttlAddr,1,bit b,none⟩]}

variable {pins : Nat → Word}

def protects (s u : Master.State) :=
  u.stk = s.stk ∧ u.stkReadReadyAt = s.stkReadReadyAt ∧ u.ext.sent = s.ext.sent ∧
    Preserves s u effects

theorem Choice.run (layout : Choice im site)
    (split : ∃ u, Path im s u (11+penalty b) effects ∧ u.pc = site+7 ∧
      u.ext.board = mark pins (s.wallClock+10) b ∧ u.stk = s.stk ∧
      u.stkReadReadyAt = s.stkReadReadyAt) :
    ∃ k u, runImage im k s = some u ∧ Straight.Stopped u ∧ u.pc = site+15 ∧
      u.wallClock = s.wallClock+19+penalty b ∧ u.ext.board = result pins (s.wallClock+10) b ∧
      protects s u := by
  have room := layout.room
  obtain ⟨x,path,xp,xb,stk,rd⟩ := split
  obtain ⟨y,wait⟩ := path.next.linear 5 (by rw [xp]; change site+12 < _;omega)
  have yp : y.pc = site+12 := by rw [wait.pc,xp];rfl
  have yt : y.wallClock = s.wallClock+16+penalty b := by rw [wait.time,path.clock];omega
  obtain ⟨z,edge,out⟩ := Body.edge wait.next (mask := 1) (value := 0) (a := .xp 1 0) (b := .imm 0)
    (by rw [wait.board,xb]; exact (by decide : (#v[8,0,0,0] : Vector Word 4).getD 0 0 &&& 1 = 0))
    (by rw [wait.board,xb,yt];simp [mark];omega) (by omega) (by decide) rfl rfl
  have zp : z.pc = site+13 := by rw [edge.pc,yp];rfl
  obtain ⟨u,stop,halt,up,ut,ub,sent,_,times,frame,mem,_⟩ :=
    Straight.suspend z 0 (.inl rfl) edge.next.toQuiet edge.next.clean edge.next.clear (by rw [edge.next.enabled]; rfl) (by omega)
  have c := wait.body.thenDo edge
  have pre := path.thenDo (c.path (by rw [xp];exact layout.rejoin)
    (by simp +ground [linearWait,Instr.pcIndependent,Instr.nop]))
  obtain ⟨k,run⟩ := pre.run
  have f := runBody_fetch Straight.shutdown im z u (by rw [zp];exact layout.endCode)
    (by simp +ground [Straight.shutdown,Instr.pcIndependent,Instr.nop])
    (by change z.pc+2 ≤ _;omega) stop
  refine ⟨k+2,u,by rw [runImage_add,run];exact f,halt,by omega,?_,?_,
    frame.stack.trans (c.held.stack.trans stk),frame.switched.trans (c.held.read.trans rd),
    sent.trans pre.sent,?_⟩
  · rw [ut,edge.clock,yt];omega
  · rw [ub,out];simp only [Master.write,wait.board,xb,yt]
    rw [show (mark pins (s.wallClock+10) b).ttl = bit b from rfl,
      show masked (bit b) 1 0 = 0 by cases b <;> decide]
    rfl
  · intro i free
    have keep := pre.keep i free
    rw [mem,times];exact keep

def enter (pins : Nat → Word) (t : Nat) : Master.State :=
  {wallClock := t,fetchAt := t,ext.board := board pins}

structure Layout (im : Array Word) (n : Nat) : Prop where
  startup : EncodedAt im 0 Straight.startup
  cap : EncodedAt im 2 (loadWord retryReg (BitVec.ofNat 32 n) ++ [.nop .next])
  retry : Loop im 5 30 247
  choice : Choice im 15

variable {n : Nat} {t : Nat}

structure InputState (s : Master.State) (pins : Nat → Word) (t : Nat) : Prop where
  launch : Straight.Launch s
  output : s.ext.board = board pins
  clock : s.wallClock = t
  link : linkReadable s
  gpio : readable s

theorem reset (pins : Nat → Word) (t : Nat) : InputState (enter pins t) pins t :=
  ⟨⟨⟨⟨rfl,rfl,rfl,by change 0 < ichCapacity;decide⟩,rfl⟩,rfl,rfl,by change (0#32).extractLsb' 20 12 = 0;decide,rfl⟩,rfl,rfl,
    by simp [enter,linkReadable,Vector.getD,Peripherals.selector,BoardIO.selector],
    by simp [enter,readable,Vector.getD,Peripherals.selector,BoardIO.selector]⟩

theorem Layout.beginRun (h : Layout im n) {s : Master.State} (input : InputState s pins t) :
    ∃ k x, runImage im k s = some x ∧ Ready x ∧ readable x ∧ x.pc = 5 ∧
      x.wallClock = t+5 ∧ x.ext.board = board pins ∧
      Cell x.toCoreState 31 (BitVec.ofNat 32 n) x.wallClock ∧ protects s x := by
  obtain ⟨u,ex,ready,p,c,b,sent,f,mem,readyAt,sel,ttl,link⟩ := Straight.start_regs s input.launch
  have run := runBody_fetch Straight.startup im s u (by rw [input.launch.pc];exact h.startup)
    (by simp +ground [Straight.startup,Instr.pcIndependent]) (by rw [input.launch.pc];decide) ex
  have ok : Ready u := ⟨ready,link input.link⟩
  have rd : readable u := by
    unfold readable
    rw [c,sel,ttl]
    exact Nat.le_trans input.gpio (Nat.le_add_right ..)
  have load := Exec.load (w := effects) ready.toQuiet retryReg (BitVec.ofNat 32 n)
    (by decide) (by decide) (by rw [p];decide) (by simp +ground [effects,privateRegs])
  have gap := Exec.nop (w := effects) load.ready (by change u.pc+3 < _;rw [p];decide)
  have path := Pass.exec (im := im) ok (load.append gap) (by rw [p];exact h.cap)
  obtain ⟨k,fetch⟩ := path.run
  refine ⟨Straight.startup.length+k,_,?_,path.next,path.gpio rd,?_,?_,?_,
    loaded_cell (s := u) (r := retryReg),path.stack.trans f.stack,path.window.trans f.switched,
    path.sent.trans sent,?_⟩
  · rw [runImage_add,run];exact fetch
  · change u.pc+3 = _;rw [p]
  · change u.wallClock+3 = _;rw [c,input.clock]
  · rw [path.board,b,input.output]
  · apply Preserves.trans (u := u) _ path.keep
    intro i free
    have ne : 29 ≠ i := by rintro rfl;exact free (.inr (.inl rfl))
    rw [mem,readyAt]
    simp [Vector.set!,Vector.getD,ne]

def select (pins : Nat → Word) (t cap : Nat) := decision (board pins) (t+5) cap != 0

def armTick (pins : Nat → Word) (t cap : Nat) :=
  t+5 + (44*(attempts (board pins) (t+5) cap - 1)+41) + 10
