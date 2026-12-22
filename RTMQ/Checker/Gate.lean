import RTMQ.Checker.Call
import RTMQ.Conversion.BoardToSchedule.RwgCommit
namespace RTMQ.Lowering.Call.Gate
open RTMQ.Spec RTMQ.IR Straight Rwg
variable {caps : RwgCaps} {s : Machine caps}

def set (b : RwgState caps) (v : BitVec 20) : RwgState caps :=
  {b with pdm := (0#12 ++ v) &&& 0x7777}

theorem first (h : Ready s) (v : BitVec 20) (room : s.pc+2 < ichCapacity) :
    ∃ u, Body s u [.chi pdmAddr 0,.clo pdmAddr v .next] 2 ∧ u.ext.board = set s.ext.board v := by
  let t := finish s (high s pdmAddr 0) (.chi pdmAddr 0) false
  let u := finish t (written t pdmAddr .flag (set s.ext.board v)) (.clo pdmAddr v .next) false
  have qt : Quiet t := ⟨⟨rfl,h.aligned,rfl,by change s.pc+1 < _;omega⟩,h.idle⟩
  refine ⟨u,⟨?_,⟨⟨⟨⟨rfl,h.aligned,rfl,room⟩,h.idle⟩,h.enabled,?_,rfl⟩,?_⟩,
    rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    .write (addr := pdmAddr) rfl rfl (Nat.le_refl _)⟩,rfl⟩
  · change (stepInstr s (.chi pdmAddr 0)).bind _ = _
    rw [high_step s h.toQuiet pdmAddr 0 (by decide) (k := .flag) rfl (by decide),Option.bind_some]
    change (stepInstr t (.clo pdmAddr v .next)).bind some = _
    rw [literal t qt pdmAddr v (by decide) (k := .flag) rfl (by decide)
      (hi := 0) (.inl rfl) (out := set s.ext.board v) (fun _ _ _ => rfl)]
    rfl
  · simp [u,t,finish,high,written,h.clear]
  · have l := h.link
    simp +ground [linkReadable,u,t,high,finish,written,Vector.getD,Vector.set!,
      Peripherals.selector,BoardIO.selector] at l ⊢
    omega


theorem second (h : Ready s) (v : BitVec 20) (room : s.pc+1 < ichCapacity) :
    ∃ u, Body s u [.clo pdmAddr v .next] 1 ∧ u.ext.board = set s.ext.board v := by
  let u := finish s (written s pdmAddr .flag (set s.ext.board v)) (.clo pdmAddr v .next) false
  refine ⟨u,⟨?_,⟨⟨⟨⟨rfl,h.aligned,rfl,room⟩,h.idle⟩,h.enabled,?_,rfl⟩,?_⟩,
    rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    .write (addr := pdmAddr) rfl rfl (Nat.le_refl _)⟩,rfl⟩
  · change (stepInstr s (.clo pdmAddr v .next)).bind some = _
    rw [literal s h.toQuiet pdmAddr v (by decide) (k := .flag) rfl (by decide)
      (hi := 0) (.inr ⟨h.clean,rfl⟩) (out := set s.ext.board v) (fun _ _ _ => rfl)]
    rfl
  · simp [u,finish,written,h.clear]
  · have l := h.link
    simp +ground [linkReadable,u,finish,written,Vector.getD,Vector.set!,
      Peripherals.selector,BoardIO.selector] at l ⊢
    omega

variable {im : Array Word} {fn : BitVec 20} {a b : BitVec 20} {hi : BitVec 12} {lo : BitVec 20}

/-- The contract exposes the two intermediate gate updates in order.
All times count from the CALL instruction, including both transfers. -/
def Installed (caps : RwgCaps) (im : Array Word) (fn : BitVec 20) (a b : BitVec 20) (load : Nat) :=
  ∀ s : Machine caps, Ready s → s.pc+1 < ichCapacity →
    im[s.pc]? = some (encode (.clo ptrAddr fn .pause)) →
    ∃ x y v, runImage im 3 s = some x ∧ x.wallClock = s.wallClock+12 ∧
      x.ext.board = set s.ext.board a ∧ runImage im 4 x = some y ∧
      y.wallClock = s.wallClock+14+load ∧ y.ext.board = set x.ext.board b ∧
      runImage im 4 y = some v ∧ v.ext.board = y.ext.board ∧
      Return im s v (27+load) ∧ x.pc = fn.toNat+2 ∧ y.pc = fn.toNat+6

theorem refines {body : IsoBody (.rwg caps)}
    (leaf : body.frame = none) (profile : body.words = [.chi pdmAddr 0,.clo pdmAddr a .next] ++
      timerWords hi lo ++ [.clo pdmAddr b .next] ++ linearWait 3)
    (cost : body.cycles = 7+(hi ++ lo).toNat)
    (valid : timMinLoad ≤ (hi ++ lo).toNat) (room : fn.toNat+9 < ichCapacity)
    (placed : EncodedAt im fn.toNat (body.prefixWords ++ [body.retWord])) :
    Installed caps im fn a b (hi ++ lo).toNat := by
  intro s h cont word
  let start := jumpState s fn.toNat
  have target : fn.toNat < ichCapacity := by omega
  obtain ⟨x,one,openGate⟩ := first (h.jump target) a (by change fn.toNat+2 < _;omega)
  have xpc : x.pc = fn.toNat+2 := one.pc
  obtain ⟨t,delay⟩ := one.next.timer valid (by change x.pc+3 < _;omega)
  have tpc : t.pc = x.pc+3 := delay.pc
  obtain ⟨y,two,closeGate⟩ := second delay.next b (by omega)
  have ypc : y.pc = t.pc+1 := two.pc
  obtain ⟨u,endWait⟩ := two.next.linear 3 (by change y.pc+3 < _;omega)
  have run := ((one.thenDo delay.body).thenDo two).thenDo endWait.body
  have exec : Body start u body.words body.cycles := by
    rw [profile,cost,show 7+(hi ++ lo).toNat = 2+(1+(hi ++ lo).toNat)+1+3 by omega]
    exact run
  have plain : ∀ i ∈ body.words, i.pcIndependent = true := by
    rw [profile]
    simp [timerWords,linearWait,Instr.pcIndependent,pdmAddr,ptrAddr,timAddr,Instr.nop]
  have size : body.words.length = 9 := by rw [profile];rfl
  obtain ⟨v,ret,out,fetched⟩ := Body.returned (fn := fn) h target cont word leaf plain
    (by rw [size];exact room) placed exec
  rw [cost,show body.overhead = 20 by simp [IsoBody.overhead,leaf],
    show 20+(7+(hi ++ lo).toNat) = 27+(hi ++ lo).toNat by omega] at ret
  rw [IsoBody.prefixWords,leaf] at placed fetched
  simp only [profile,List.append_assoc] at placed
  have headAt : EncodedAt im start.pc [.chi pdmAddr 0,.clo pdmAddr a .next] := by
    intro i h
    simp at h
    rcases i with _|_|i
    · exact placed 0 (by simp)
    · exact placed 1 (by simp)
    · omega
  have secondPart : EncodedAt im x.pc (timerWords hi lo ++ [.clo pdmAddr b .next]) := by
    rw [xpc]
    intro i h
    simp [timerWords] at h
    rcases i with _|_|_|_|i
    · exact placed 2 (by simp [timerWords])
    · exact placed 3 (by simp [timerWords])
    · exact placed 4 (by simp [timerWords])
    · exact placed 5 (by simp [timerWords])
    · omega
  have jump : runImage im 1 s = some start := fetchOne s start _ word h.bound
    (call_step s fn h.toQuiet (by simp [highForPtr,h.clean]) target)
  have openRun : runImage im 3 s = some x := by
    rw [show 3 = 1+2 from rfl,runImage_add,jump,Option.bind_some]
    exact runBody_fetch _ _ _ _ headAt
      (by simp [Instr.pcIndependent,pdmAddr,ptrAddr]) (by change fn.toNat+2 ≤ _;omega) one.run
  have closeRun : runImage im 4 x = some y :=
    runBody_fetch _ _ _ _ secondPart
      (by simp [timerWords,Instr.pcIndependent,pdmAddr,timAddr,ptrAddr,Instr.nop])
      (by change x.pc+4 ≤ _;omega) (delay.body.thenDo two).run
  refine ⟨x,y,v,openRun,one.clock,openGate,closeRun,?_,?_,?_,out.trans endWait.board,ret,xpc,by omega⟩
  · rw [two.clock,delay.time,one.clock];change s.wallClock+10+2+_+_ = _;omega
  · rw [closeGate,delay.board]
  · change runImage im (1+(body.words.length+1)) s = some v at fetched
    rw [size,show 1+(9+1) = 3+(4+4) from rfl,runImage_add,openRun,Option.bind_some,
      runImage_add,closeRun,Option.bind_some] at fetched
    exact fetched

/-- PDM changes neither the pending PAR_UPD guards nor the captured
bank. The following strobe must still respect either prior guard. -/
theorem Installed.inherits {load : Nat} (i : Installed caps im fn a b load)
    (h : Ready s) (cont : s.pc+1 < ichCapacity)
    (call : im[s.pc]? = some (encode (.clo ptrAddr fn .pause))) :
    ∃ v, Return im s v (27+load) ∧ v.ext.board = set s.ext.board b ∧
      ∀ p : Fin 4, v.ext.board.strobeReady[p] = s.ext.board.strobeReady[p] ∧
        v.ext.board.portReady[p] = s.ext.board.portReady[p] := by
  obtain ⟨x,y,v,_,_,one,_,_,two,_,out,ret,_⟩ := i s h cont call
  refine ⟨v,ret,?_⟩
  rw [out,two,one]
  exact ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩

/-- Consume the two release obligations of an actual linked RF service.
The latest update on each port reserves both resources for 14 cycles.
An older outstanding deadline is never discarded. -/
theorem after_update {pc : Nat} {body : IsoBody (.rwg caps)} {width effects}
    (c : LinkedCall (k := .rwg caps) im pc s body width effects) (p : Fin 4) {commit : Nat}
    (strobe : body.summary.strobe[p].lastRelease = some (commit+parUpdCycles))
    (tone : body.summary.tone[p].lastRelease = some (commit+parUpdCycles)) :
    runImage im (1+(body.prefixWords.length+1)) s = some c.exit ∧
    (∀ n ∈ body.summary.strobe[p].firstNeed, s.ext.board.strobeReady[p] ≤ s.wallClock+n) ∧
    (∀ n ∈ body.summary.tone[p].firstNeed, s.ext.board.portReady[p] ≤ s.wallClock+n) ∧
    ∀ next : Nat, (c.exit.ext.board.strobeReady[p] ≤ next ∧ c.exit.ext.board.portReady[p] ≤ next) ↔
      s.ext.board.strobeReady[p] ≤ next ∧ s.ext.board.portReady[p] ≤ next ∧
        s.wallClock+commit+14 ≤ next := by
  obtain ⟨run,one,two,u,v,_⟩ := c.rwg_boundary_sound p
  refine ⟨run,one,two,?_⟩
  intro next
  rw [u,v]
  unfold Scheduling.ResourceWindow.exitReady
  rw [strobe,tone]
  simp only [Option.elim_some,parUpdCycles]
  omega

end RTMQ.Lowering.Call.Gate
