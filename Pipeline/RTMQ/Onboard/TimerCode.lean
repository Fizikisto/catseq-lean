import RTMQ.Conversion.ScheduleToMachine.Preparation
import Pipeline.RTMQ.Onboard.Arithmetic

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Preparation Straight CoreDefs
variable {s : Schema} {k : BoardKind} {p : Plan s} {b : Binding s} {args : List Reg}
variable {B : Type} [BoardIO B] {u : State B}

def Args (u : CoreState) (args : List Reg) (payload : List Word) : Prop :=
  ∀ (j : Fin 8) i v, args[j.val]? = some (window i) → payload[i]? = some v →
    Cell u (argReg j).toNat v u.wallClock

def clobber (i : Nat) := i = 20

theorem arg_range (j : Fin 8) : 2 ≤ (argReg j).toNat ∧ (argReg j).toNat < 16 := by
  revert j; decide

theorem Args.preserve {payload xs} {v : State B} (h : Args u.toCoreState args payload)
    (step : Exec u v xs clobber) : Args v.toCoreState args payload := by
  intro j i w mem data
  have hi := (arg_range j).2
  exact step.preserve (h j i w mem data) (by unfold clobber; omega)
    (by rw [step.clock];omega)

theorem sum_step {v : Word} (q : Quiet u) (room : u.pc+2 < ichCapacity)
    (a : AluOp) (j : Fin 8) (left : Cell u.toCoreState 20 v u.wallClock) {y}
    (right : Cell u.toCoreState (argReg j).toNat y u.wallClock) :
    ∃ t, Exec u t [.alu a 20 (.reg 20) (.reg (argReg j)),.nop .next] clobber ∧
      Cell t.toCoreState 20 (aluValue a v y) t.wallClock := by
  obtain ⟨lo,hi⟩ := arg_range j
  have put := Exec.alu (w := clobber) (i := 20) (dst := 20) q (by omega) a (.reg 20) (.reg (argReg j))
    (l := v) (r := y) (left.fixed (r := 20) (by decide) (by decide))
    (right.fixed lo (Nat.lt_trans hi (by decide))) (by decide) rfl rfl
  exact ⟨_,put.append (Exec.nop put.ready room),stored_cell (s := u) (by decide)⟩


private theorem arithmetic_only {body : List (RTStmt k)} {x y}
    (computation : Computes args p b body x y) :
    body.any (fun stmt => stmt matches .loadDch .. | .storeDch .. | .readScratch .. | .spi24 ..) = false := by
  induction computation with
  | nil => rfl
  | alu _ _ _ _ _ _ _ ih => exact ih

private theorem sum_run {f : RTFunc k} {body : List (RTStmt k)} {x y}
    (computation : Computes args p b body x y) (localSlot : allocValue f (.localSlot 0) = some 20)
    (initial : AllocState) {final}
    (ok : body.foldlM (allocStmt f) initial = some final) :
    ∃ code, final.words.toList = initial.words.toList ++ code ∧
    ∀ u : State B, Quiet u → u.pc+code.length < ichCapacity →
      Args u.toCoreState args (p.payload b) → Cell u.toCoreState 20 x u.wallClock →
      ∃ t, Exec u t code clobber ∧ Cell t.toCoreState 20 y t.wallClock := by
  induction computation generalizing initial with
  | nil =>
    change some initial = _ at ok
    cases ok
    exact ⟨[],by simp,fun _ q _ _ h => ⟨_,Exec.nil q,h⟩⟩
  | @alu ss acc out neg j l v arg input tail ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,stmt,rest⟩ := Option.bind_eq_some_iff.mp ok
    have eq : mid = (initial.emit [.alu (op neg) 20 (.reg 20) (.reg (argReg j))]).wait 1 := by
      simp only [allocStmt,issueStmt,allocOperand,localSlot] at stmt
      cases stmt; rfl
    obtain ⟨code,words,run⟩ := ih mid rest
    refine ⟨.alu (op neg) 20 (.reg 20) (.reg (argReg j)) :: .nop .next :: code,?_,?_⟩
    · rw [words,eq]
      simp +ground [AllocState.wait,AllocState.emit,linearWait]
    intro u q room h val
    simp only [List.length_cons] at room
    obtain ⟨t,step,hv⟩ := sum_step q (by omega) (op neg) j val (h j l v arg input)
    have pc : t.pc = u.pc+2 := step.pc
    obtain ⟨z,zs,cell⟩ := run t step.ready (by omega) (h.preserve step) hv
    exact ⟨z,step.append zs,cell⟩


private theorem bias_run (q : Quiet u) (v : Word) (room : u.pc+immWidth v+1 < ichCapacity) :
    ∃ t, Exec u t (loadImm 20 v ++ [.nop .next]) clobber ∧
      Cell t.toCoreState 20 v t.wallClock := by
  unfold immWidth at room
  unfold loadImm
  split <;> rename_i h
  · rw [ite_eq_left h] at room
    let low := v.extractLsb' 0 20
    let t := finish u (scratchSet u 20 (low.signExtend 32) (some 20)) (.glo 20 low) false
    have step : Exec u t [.glo 20 low] clobber := by
      refine ⟨by simp [registerOnly],?_,⟨⟨rfl,q.aligned,rfl,by change u.pc+1 < _;omega⟩,q.idle⟩,
        rfl,rfl,rfl,rfl,?_,id,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
      · change (stepInstr u (.glo 20 low)).bind some = _
        rw [glo_step u q 20 low (by decide) (by decide)]; rfl
      · simp +ground [t,finish,scratchSet,Instr.flow]
      · intro i ne
        have other : 20 ≠ i := Ne.symm ne
        simp +ground [t,finish,scratchSet,Vector.getD,Vector.set!,other]
    refine ⟨_,step.append (Exec.nop step.ready room),?_⟩
    have val : low.signExtend 32 = v := eq_of_beq h
    simp +ground [Preparation.Cell,afterNop,t,finish,scratchSet,val,Vector.getD,Vector.set!,Instr.flow,tcsGap]
  · rw [ite_eq_right h] at room
    have step := Exec.load (w := clobber) q 20 v (by decide) (by decide) (by omega) rfl
    exact ⟨_,step.append (Exec.nop step.ready room),loaded_cell (s := u) (r := 20)⟩

theorem allocation_body {f : RTFunc k} {timer : Timer s} {final}
    (ok : arithmetic k p timer = .ok (f,args)) (binding : Binding s) {block}
    (entry : f.blocks[0]? = some block)
    (allocated : LocalTiming.allocate f {} block.body = some final)
    : ∃ ss, Computes args p binding ss (BitVec.ofInt 32 timer.delay.ticks.bias) (timer.result binding) ∧
      allocValue f (.localSlot 0) = some 20 ∧
      ss.foldlM (allocStmt f)
        ((({} : AllocState).emit (loadImm 20 (BitVec.ofInt 32 timer.delay.ticks.bias))).wait 1) =
        some final := by
  obtain ⟨arity,ss,_,rfl,expr⟩ := arithmetic_spec ok binding
  cases entry
  let bias := BitVec.ofInt 32 timer.delay.ticks.bias
  let f := timerLeaf k arity bias ss
  have addr : allocValue f (.localSlot 0) = some 20 := rfl
  have init : allocStmt f {} (.constant (.localSlot 0) bias) =
      some ((({} : AllocState).emit (loadImm 20 bias)).wait 1) := by
    change some (({} : AllocState).emit (loadImm 20 bias ++ [.nop .next])) = _
    unfold loadImm; split <;> rfl
  change LocalTiming.allocate f {} (.constant (.localSlot 0) bias :: ss) = _ at allocated
  rw [LocalTiming.single_accumulator (show f.locals = 1 from rfl) (by
    have ht := arithmetic_only expr
    simp at ht ⊢
    intro x hx; specialize ht x hx; cases x <;> exact ht),List.foldlM_cons,init] at allocated
  exact ⟨ss,expr,addr,allocated⟩

theorem allocation_run {f : RTFunc k} {timer : Timer s} {final}
    (ok : arithmetic k p timer = .ok (f,args)) (binding : Binding s) {block}
    (entry : f.blocks[0]? = some block)
    (allocated : LocalTiming.allocate f {} block.body = some final)
    (q : Quiet u) (room : u.pc+final.words.size < ichCapacity)
    (h : Args u.toCoreState args (p.payload binding)) :
    ∃ t, Exec u t final.words.toList clobber ∧ Cell t.toCoreState 20 (timer.result binding) t.wallClock := by
  let bias := BitVec.ofInt 32 timer.delay.ticks.bias
  obtain ⟨ss,expr,addr,steps⟩ := allocation_body ok binding entry allocated
  obtain ⟨ws,words,run⟩ := sum_run (B := B) expr addr _ steps
  have code : final.words.toList = (loadImm 20 bias ++ [.nop .next]) ++ ws := by
    simpa [AllocState.wait,AllocState.emit,linearWait] using words
  rw [← Array.length_toList,code,List.length_append] at room
  simp only [List.length_append,loadImm_length,List.length_singleton] at room
  obtain ⟨v,step,hv⟩ := bias_run q bias (by omega)
  have pc := step.pc
  simp only [List.length_append,loadImm_length,List.length_singleton] at pc
  obtain ⟨t,body,res⟩ := run v step.ready (by omega) (h.preserve step) hv
  rw [code]
  exact ⟨t,step.append body,res⟩


def results (i : Nat) := i = 20 ∨ i = 8 ∨ i = 2

theorem copy_delay (q : Quiet u) (room : u.pc+2 < ichCapacity) {src dst : Reg}
    {v : Word} (read : readTcs u.toCoreState src = some v) (lo : 2 ≤ dst.toNat)
    (hi : dst.toNat < fixedGprLimit) {w : Nat → Prop} (owns : w dst.toNat) :
    ∃ t, Exec u t [copy dst src,.nop .next] w ∧ Cell t.toCoreState dst.toNat v t.wallClock := by
  have step := Exec.alu (dst := dst) q (by omega) .bor (.reg src) (.imm 0)
    (l := v) (r := 0) read rfl lo (by simp [tcsIndex,hi]) owns
  have val : aluValue .bor v 0 = v := by simp [aluValue]
  rw [val] at step
  exact ⟨_,step.append (Exec.nop step.ready room),stored_cell (s := u)
    (Nat.lt_trans hi (by decide))⟩

theorem result_run (q : Quiet u) {v : Word} {f : RTFunc k} {t : Timer s}
    (ok : arithmetic k p t = .ok (f,args)) (binding : Binding s) {block} (entry : f.blocks[0]? = some block)
    {returns} (ret : block.term = .ret returns) {xs} (moved : moveArgs f returns = some xs)
    (room : u.pc+xs.length < ichCapacity) (h : Cell u.toCoreState 20 v u.wallClock) :
    ∃ z, Exec u z xs results ∧ Cell z.toCoreState (argReg 0).toNat v z.wallClock := by
  obtain ⟨_,_,_,rfl,_⟩ := arithmetic_spec ok binding
  cases entry
  cases ret
  cases moved
  change u.pc+4 < _ at room
  obtain ⟨w,step,a⟩ := copy_delay (w := results) q (by omega) (src := 20) (dst := 8)
    (h.fixed (by decide) (by decide)) (by decide) (by decide) (.inr (.inl rfl))
  have pc : w.pc = u.pc+2 := step.pc
  obtain ⟨z,last,b⟩ := copy_delay (w := results) step.ready (by omega) (src := 8) (dst := 2)
    (a.fixed (by decide) (by decide)) (by decide) (by decide) (.inr (.inr rfl))
  exact ⟨z,step.append last,b⟩


theorem timer_run {f : RTFunc k} {t : Timer s} {final}
    (ok : arithmetic k p t = .ok (f,args)) (binding : Binding s) {block}
    (entry : f.blocks[0]? = some block)
    (allocated : LocalTiming.allocate f {} block.body = some final)
    {returns} (ret : block.term = .ret returns) {xs} (moved : moveArgs f returns = some xs)
    (q : Quiet u) (room : u.pc+(final.emit xs).words.size < ichCapacity)
    (h : Args u.toCoreState args (p.payload binding)) :
    ∃ z, Exec u z (final.emit xs).words.toList results ∧
      readTcs z.toCoreState (argReg 0) = some (t.result binding) := by
  have code : (final.emit xs).words.toList = final.words.toList ++ xs := by
    simp [AllocState.emit]
  rw [← Array.length_toList,code,List.length_append,Array.length_toList] at room
  obtain ⟨w,run,a⟩ := allocation_run ok binding entry allocated q (by omega) h
  have pc := run.pc
  rw [Array.length_toList] at pc
  obtain ⟨z,post,v⟩ := result_run run.ready ok binding entry ret moved (by omega) a
  rw [code]
  exact ⟨z,(run.widen fun _ e => .inl e).append post,v.fixed (by decide) (by decide)⟩

end Pipeline.RTMQ.Onboard
