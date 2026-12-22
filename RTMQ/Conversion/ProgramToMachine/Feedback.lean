import RTMQ.Conversion.ProgramToMachine.Retry
namespace RTMQ.Lowering.Feedback
open RTMQ.Spec RTMQ.IR CoreDefs Preparation Call RTProgramCompiler

variable {s u : Master.State} {im : Array Word} {site : Nat}

structure Loop (im : Array Word) (site target : Nat) (off : BitVec 8) : Prop where
  callee : Sampler im site target
  normalize : EncodedAt im (site+1) Feedback.normalize
  footer : EncodedAt im (site+3) footerWords
  branch : im[site+9]? = some (encode (conditionalWord latchReg off))
  back : (BitVec.ofNat 32 (site+9) + off.signExtend 32).toNat = site
  room : site+10 < ichCapacity

def outputs (i : Nat) := i = 2 ∨ i = 8 ∨ i = 20
def effects (i : Nat) := outputs i ∨ i = 29 ∨ privateRegs i

theorem Pass.widen (h : Pass im s u t w) (sub : ∀ i, w i → z i) :
    Pass im s u t z :=
  {h with keep := fun i no => h.keep i (mt (sub i) no)}

def retry (v : Bool) (left : Nat) := !v && left != 0
variable {target : Nat} {off : BitVec 8}

theorem Loop.once (h : Loop im site target off) (q : Ready s) (pc : s.pc = site)
    (ok : readable s) (n : Nat) (bound : n+1 < 2^32)
    (count : Cell s.toCoreState 31 (BitVec.ofNat 32 (n+1)) s.wallClock) :
    let hit := sample s.ext.board (s.wallClock+10) != 0
    ∃ v, Pass im s v (if retry hit n then 44 else 41) effects ∧
      v.pc = (if retry hit n then site else site+10) ∧
      Cell v.toCoreState 31 (BitVec.ofNat 32 n) v.wallClock ∧
      Cell v.toCoreState 29 (flagWord hit) v.wallClock := by
  let hit := sample s.ext.board (s.wallClock+10) != 0
  have room := h.room
  obtain ⟨x,a,xp,res⟩ := h.callee.run (w := outputs) q pc (by omega) ok
    (.inr (.inr rfl)) (.inr (.inl rfl)) (.inl rfl)
  obtain ⟨y,b,yp,cond⟩ := normalize_run (w := fun i => i = 29) a.next
    (by omega) (im := im) (by rw [xp];exact h.normalize) _ res rfl
  have carried := b.keep_cell (a.keep_cell count (by simp [outputs])) (by decide)
  obtain ⟨z,exec,dec,branchFlag⟩ := Feedback.footer b.next.toQuiet (by omega) bound carried cond
  have c := Pass.exec (im := im) b.next exec (by rw [yp,xp];exact h.footer)
  have zp : z.pc = site+9 := by rw [exec.pc,yp,xp];rfl
  have d := Feedback.branch (w := privateRegs) (im := im) (off := off) (reg := latchReg)
    (dest := site) c.next (by omega) (by rw [zp];exact h.back) (by omega)
    (by rw [zp];exact h.branch) (branchFlag.fixed (r := latchReg) (by decide) (by decide))
  have path := ((a.widen (z := effects) (fun _ x => .inl x)).thenDo
    (b.widen (fun _ x => .inr (.inl x)))).thenDo ((c.thenDo d).widen (fun _ x => .inr (.inr x)))
  have active : Cell z.toCoreState 29 (flagWord hit) z.wallClock :=
    c.keep_cell cond (by simp [privateRegs])
  have long := Nat.le_add_right z.wallClock (if retry hit n then 10 else 7)
  refine ⟨afterBranch z site (retry hit n),?_,?_,⟨dec.1,Nat.le_trans dec.2 long⟩,⟨active.1,Nat.le_trans active.2 long⟩⟩
  · have add : 26+2+(footerWords.length+(if retry hit n then 10 else 7)) =
        (if retry hit n then 44 else 41) := by split <;> rfl
    rw [← add];exact path
  · change (if retry hit n then site else z.pc+1) = _
    rw [zp]


def attempts (board : MasterState) (t cap : Nat) :=
  firstQualifying (fun i => sample board (t+44*i+10) != 0) cap

def decision (board : MasterState) (t cap : Nat) :=
  sample board (t + 44*(attempts board t cap - 1)+10)

theorem positive (b : MasterState) (t n : Nat) : 0 < attempts b t (n+1) := by
  unfold attempts
  rw [firstQualifying];split <;> omega

theorem attempts_next (b : MasterState) (t n : Nat) :
    attempts b t (n+1) = if sample b (t+10) != 0 then 1 else 1 + attempts b (t+44) n := by
  unfold attempts
  rw [firstQualifying]
  simp only [Function.comp_def,Nat.mul_zero,Nat.add_zero,Nat.mul_succ]
  congr 3
  funext i
  rw [show t+(44*i+44) = t+44+44*i by omega]

theorem Loop.run (h : Loop im site target off) (q : Ready s) (pc : s.pc = site)
    (ok : readable s) (n : Nat) (bound : n+1 < 2^32)
    (count : Cell s.toCoreState 31 (BitVec.ofNat 32 (n+1)) s.wallClock) :
    ∃ v, Pass im s v (44*(attempts s.ext.board s.wallClock (n+1)-1)+41) effects ∧
      v.pc = site+10 ∧ Cell v.toCoreState 29
        (flagWord (decision s.ext.board s.wallClock (n+1) != 0)) v.wallClock := by
  induction n generalizing s with
  | zero =>
    obtain ⟨v,f,p,_,z⟩ := h.once q pc ok 0 bound count
    have once : attempts s.ext.board s.wallClock 1 = 1 := by
      rw [attempts_next];split <;> rfl
    simp only [retry,bne_self_eq_false,Bool.and_false,Bool.false_eq_true,ite_false] at f p
    unfold decision
    rw [once]
    exact ⟨v,f,p,z⟩
  | succ n ih =>
    obtain ⟨v,f,p,c,z⟩ := h.once q pc ok (n+1) bound count
    by_cases hit : sample s.ext.board (s.wallClock+10) = 0
    · simp [retry,hit] at f p
      obtain ⟨u,g,up,result⟩ := ih f.next p (f.gpio ok) (by omega) c
      have step : attempts s.ext.board s.wallClock (n+1+1) =
          1 + attempts v.ext.board v.wallClock (n+1) := by
        rw [attempts_next,f.board,f.clock];simp [hit]
      have pos := positive v.ext.board v.wallClock n
      have same : decision s.ext.board s.wallClock (n+1+1) =
          decision v.ext.board v.wallClock (n+1) := by
        unfold decision
        rw [step,← f.board]
        congr 1;have := f.clock;omega
      refine ⟨u,?_,up,by rw [same];exact result⟩
      rw [step,show 44*(1 + attempts v.ext.board v.wallClock (n+1)-1)+41 =
          44+(44*(attempts v.ext.board v.wallClock (n+1)-1)+41) by omega]
      exact f.thenDo g
    · have pos : (sample s.ext.board (s.wallClock+10) != 0) = true := bne_iff_ne.mpr hit
      simp only [retry,pos,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false] at f p
      unfold decision
      rw [attempts_next,ite_eq_left pos]
      exact ⟨v,f,p,z⟩

end RTMQ.Lowering.Feedback

namespace RTMQ.Lowering.Feedback
open RTMQ.Spec RTMQ.IR CoreDefs Preparation Call RTProgramCompiler ProgramCFG
variable {d : ParamDomain} {f : ImageFamily d} {j : d.Index} {s : Master.State}
  {id yes no next head : Nat} {w : Nat → Prop} {b : Bool}

abbrev Entry (f : ImageFamily d) (id : Nat) (s : Master.State) :=
  f.sym.entryPc[id]? = some s.pc

/-- The executable split at the compiler's linked site, including the three
    alignment slots on fallthrough. Only the actual register is consulted. -/
theorem dispatch (site : Placed f j id [] (.constBranch condReg yes no))
    (q : Ready s) (pc : Entry f id s) (cond : Cell s.toCoreState 29 (flagWord b) s.wallClock) :
    ∃ u, Pass (f.image j) s u 10 w ∧ Entry f (if b then yes else no) u := by
  obtain ⟨_,_,_,entry,res,code⟩ := site
  have addr := Option.some.inj (entry.symm.trans pc)
  simp only [List.length_nil,List.nil_append,Nat.add_zero,addr] at code res
  unfold resolveTerm resolveSized at res
  obtain ⟨_,h,eq⟩ := Option.map_eq_some_iff.mp res
  obtain ⟨_,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨off,hoff,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨dest,target,bound,_,jump⟩ := relative_sound hoff
  obtain ⟨fall,room⟩ := adjacent_sound ha
  rw [← eq] at code
  obtain ⟨u,path,up⟩ := equal_split (w := w) (im := f.image j) (reg := condReg)
    q room jump bound (code 0 (by change 0 < 4;decide)) (by
      intro k hk
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact code (k+1) (by change k < 3 at hk;change k+1 < 4;omega))
    (cond.fixed (r := condReg) (by decide) (by decide))
  refine ⟨u,path,?_⟩
  unfold Entry
  rw [up]
  cases b
  · exact fall
  · exact target


theorem bypass (site : Placed f j id [] (.jumpAbs next))
    (q : Ready s) (pc : Entry f id s) :
    ∃ u, Pass (f.image j) s u 10 w ∧ Entry f next u := by
  obtain ⟨_,_,_,entry,res,code⟩ := site
  have addr := Option.some.inj (entry.symm.trans pc)
  simp only [List.length_nil,List.nil_append,Nat.add_zero,addr] at code res
  unfold resolveTerm resolveSized at res
  obtain ⟨_,h,eq⟩ := Option.map_eq_some_iff.mp res
  obtain ⟨_,ha,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  unfold absolute at ha
  obtain ⟨dest,ht,ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨_,_,ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  obtain ⟨target,_,bound⟩ := target_sound ht
  rw [← eq] at code
  have fit : (BitVec.ofNat 20 dest).toNat = dest := by
    change dest < 131072 at bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt];omega
  have jump := Pass.jump (im := f.image j) (w := w) (fn := BitVec.ofNat 20 dest) q
    (by rw [fit];exact bound) (code 0 (by change 0 < 1;decide))
  exact ⟨_,jump,by unfold Entry;rw [target];exact congrArg some fit.symm⟩

/-- Composition with arbitrary arms. Each arm contract covers every legal
    entry at its own block and an independently specified board effect. -/
theorem choice {pre : MasterState → Prop} (input : pre s.ext.board) {cost : Bool → Nat} {effect : Bool → Nat → MasterState → MasterState}
    (site : Placed f j id [] (.constBranch condReg yes no))
    (skip : Placed f j next [] (.jumpAbs joinId))
    (arm : ∀ v (x : Master.State), Ready x → pre x.ext.board → Entry f (if v then yes else no) x →
      ∃ y, Path (f.image j) x y (cost v) w ∧ Entry f (if v then joinId else next) y ∧
        y.ext.board = effect v x.wallClock x.ext.board ∧ y.stk = x.stk ∧
        y.stkReadReadyAt = x.stkReadReadyAt)
    (q : Ready s) (pc : Entry f id s) (cond : Cell s.toCoreState 29 (flagWord b) s.wallClock) :
    ∃ u, Path (f.image j) s u (10+cost b+(if b then 0 else 10)) w ∧ Entry f joinId u ∧
      u.ext.board = effect b (s.wallClock+10) s.ext.board ∧ u.stk = s.stk ∧
      u.stkReadReadyAt = s.stkReadReadyAt := by
  obtain ⟨x,h,e⟩ := dispatch (w := w) site q pc cond
  obtain ⟨y,a,yp,out,stack,window⟩ := arm b x h.next (h.board.symm ▸ input) e
  rw [h.board,h.clock] at out
  cases b
  · obtain ⟨z,d,zp⟩ := bypass (w := w) skip a.next yp
    exact ⟨z,(h.toPath.thenDo a).thenDo d.toPath,zp,d.board.trans out,
      d.stack.trans (stack.trans h.stack),d.window.trans (window.trans h.window)⟩
  · exact ⟨y,h.toPath.thenDo a,yp,out,stack.trans h.stack,window.trans h.window⟩


theorem footer_site (site : Placed f j id footerWords (.branchRel latchReg head next))
    (q : Ready s) (pc : Entry f id s) (n : Nat) (bound : n+1 < 2^32)
    (count : Cell s.toCoreState 31 (BitVec.ofNat 32 (n+1)) s.wallClock)
    (answer : Cell s.toCoreState 29 (flagWord b) s.wallClock) :
    ∃ u, Pass (f.image j) s u (if retry b n then 16 else 13) privateRegs ∧
      Entry f (if retry b n then head else next) u ∧
      Cell u.toCoreState 31 (BitVec.ofNat 32 n) u.wallClock ∧
      Cell u.toCoreState 29 (flagWord b) u.wallClock := by
  obtain ⟨_,_,_,entry,res,code⟩ := site
  have addr := Option.some.inj (entry.symm.trans pc)
  rw [addr] at code res
  unfold resolveTerm resolveSized at res
  obtain ⟨_,h,eq⟩ := Option.map_eq_some_iff.mp res
  obtain ⟨_,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨off,hoff,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨dest,target,fit,_,jump⟩ := relative_sound hoff
  obtain ⟨fall,room⟩ := adjacent_sound ha
  rw [← eq] at code
  change EncodedAt _ _ (footerWords ++ [conditionalWord latchReg off]) at code
  change s.pc+6+1 < ichCapacity at room
  obtain ⟨x,exec,dec,flag⟩ := footer q.toQuiet (by omega) bound count answer
  have machine : EncodedAt (f.image j) s.pc footerWords := by
    intro k hk
    rw [code k
      (by rw [List.length_append];exact Nat.lt_of_lt_of_le hk (Nat.le_add_right ..)), List.getElem_append_left hk]
  have h := Pass.exec q exec machine
  have xpc : x.pc = s.pc+6 := exec.pc
  have e := branch (w := privateRegs) (im := f.image j) (off := off) (reg := latchReg)
    (dest := dest) h.next (by omega) (by rw [xpc];exact jump) fit
    (by rw [xpc];exact code 6 (by change 6 < 7;decide))
    (flag.fixed (r := latchReg) (by decide) (by decide))
  have yes := h.keep_cell answer (by simp [privateRegs])
  have later := Nat.le_add_right x.wallClock (if retry b n then 10 else 7)
  refine ⟨afterBranch x dest (retry b n),?_,?_,⟨dec.1,Nat.le_trans dec.2 later⟩,
    ⟨yes.1,Nat.le_trans yes.2 later⟩⟩
  · rw [show (if retry b n then 16 else 13) =
      footerWords.length+(if retry b n then 10 else 7) by split <;> rfl]
    exact h.thenDo e
  · unfold Entry
    change _ = some (if retry b n then dest else x.pc+1)
    rw [xpc]
    split
    · exact target
    · exact fall


/-- A body exposes an invariant at entry and a postcondition at the decision
    barrier. A continuing miss re-establishes the invariant across the pure
    footer. The rate, chosen samples and effects are source-side functions. -/
structure Iteration (f : ImageFamily d) (j : d.Index) (head id : Nat)
    (w : Nat → Prop) (hit : Nat → Bool) (cost : Nat)
    (inv post : Nat → Master.State → Prop) : Prop where
  frame : ∀ k, privateRegs k → w k
  body : ∀ a s n, Ready s → Entry f head s → inv a s → n+1 < 2^32 →
    Cell s.toCoreState 31 (BitVec.ofNat 32 (n+1)) s.wallClock →
    ∃ u, Path (f.image j) s u cost w ∧ Entry f id u ∧ post a u ∧
      Cell u.toCoreState 31 (BitVec.ofNat 32 (n+1)) u.wallClock ∧
      Cell u.toCoreState 29 (flagWord (hit a)) u.wallClock
  resume : ∀ a s u, post a s → hit a = false → Pass (f.image j) s u 16 privateRegs →
    inv (a+1) u

/-- No assumption about a trace, a supplied number of attempts, or the
    successful execution of any particular iteration. -/
theorem Iteration.run {hit : Nat → Bool} {cost : Nat} {inv post : Nat → Master.State → Prop}
    (iter : Iteration f j head id w hit cost inv post)
    (site : Placed f j id footerWords (.branchRel latchReg head next))
    (q : Ready s) (pc : Entry f head s) (a n : Nat) (initial : inv a s) (bound : n+1 < 2^32)
    (count : Cell s.toCoreState 31 (BitVec.ofNat 32 (n+1)) s.wallClock) :
    let k := firstQualifying (fun i => hit (a+i)) (n+1) - 1
    ∃ u, Path (f.image j) s u ((cost+16)*k+(cost+13)) w ∧ Entry f next u ∧
      Cell u.toCoreState 29 (flagWord (hit (a+k))) u.wallClock ∧
      ∃ v, post (a+k) v ∧ Pass (f.image j) v u 13 privateRegs := by
  induction n generalizing s a with
  | zero =>
    obtain ⟨x,step,xp,out,c,z⟩ := iter.body a s 0 q pc initial bound count
    obtain ⟨y,p,yp,_,e⟩ := footer_site site step.next xp 0 bound c z
    simp only [retry,bne_self_eq_false,Bool.and_false,Bool.false_eq_true,ite_false] at p yp
    have eq : firstQualifying (fun i => hit (a+i)) 1 = 1 := by rw [firstQualifying];split <;> rfl
    rw [eq];simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add,Nat.add_zero];exact ⟨y,step.thenDo (p.widen iter.frame).toPath,yp,e,x,out,p⟩
  | succ n ih =>
    obtain ⟨x,step,xp,out,c,z⟩ := iter.body a s (n+1) q pc initial bound count
    obtain ⟨y,p,yp,c',e⟩ := footer_site site step.next xp (n+1) bound c z
    cases test : hit a with
    | true =>
      simp [retry,test] at p yp
      have eq : firstQualifying (fun i => hit (a+i)) (n+1+1) = 1 := by rw [firstQualifying];simp [test]
      rw [eq];simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add,Nat.add_zero];exact ⟨y,step.thenDo (p.widen iter.frame).toPath,yp,e,x,out,p⟩
    | false =>
      simp [retry,test] at p yp
      have again := iter.resume a x y out test p
      obtain ⟨u,path,up,flag,endAt⟩ := ih p.next yp (a+1) again (by omega) c'
      let m := firstQualifying (fun i => hit (a+1+i)) (n+1)
      have pos : 0 < m := by unfold m;rw [firstQualifying];split <;> omega
      have eq : firstQualifying (fun i => hit (a+i)) (n+1+1) = 1 + m := by
        rw [firstQualifying]
        simp only [Nat.add_zero,test,Bool.false_eq_true,ite_false,Function.comp_def]
        unfold m
        congr 2
        funext i
        rw [show a+(i+1) = a+1+i by omega]
      rw [eq]
      dsimp only
      rw [show 1+m-1 = m-1+1 by omega,Nat.mul_succ,
        show a+(m-1+1) = a+1+(m-1) by omega,
        show (cost+16)*(m-1)+(cost+16)+(cost+13) = cost+16+((cost+16)*(m-1)+(cost+13)) by omega]
      exact ⟨u,(step.thenDo (p.widen iter.frame).toPath).thenDo path,up,flag,endAt⟩
end RTMQ.Lowering.Feedback
