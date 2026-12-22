import RTMQ.Checker.Scan.Core
namespace RTMQ.Lowering.Scan
open RTMQ.Spec CoreDefs
variable {s u z : State} {xs ys : List Instr} {dt du t : Nat} {d e f : Data}

def At (xs : List Instr) (t dt : Nat) (d e : Data) :=
  ∀ s, Ready s → view s = d → s.wallClock = t → s.pc + xs.length < ichCapacity →
    ∃ u, runBody s xs = some u ∧ Ready u ∧ view u = e ∧
      u.pc = s.pc + xs.length ∧ u.wallClock = t + dt

theorem Does.atTime (t : Nat) (h : Does xs dt d e) : At xs t dt d e := by
  intro s q x eq room
  subst t;exact h _ q x room

theorem At.seq (a : At xs t dt d e) (b : At ys (t+dt) du e f) :
    At (xs ++ ys) t (dt+du) d f := by
  intro s h start clock room
  rw [List.length_append] at room
  obtain ⟨u,x,q,r,hp,ht⟩ := a _ h start clock (by omega)
  obtain ⟨v,y,q',r',hp',ht'⟩ := b _ q r ht (by omega)
  refine ⟨v,?_,q',r',by rw [List.length_append];omega,by omega⟩
  unfold runBody at x ⊢
  rw [List.foldlM_append,x];exact y

theorem enabled : Does [.clo rsmAddr 4 .next] 1 d d := by
  intro s h start room
  let u := finish s (Straight.rsm s 4) (.clo rsmAddr 4 .next) false
  refine ⟨u,?_,h.next ⟨⟨⟨rfl,h.aligned,rfl,room⟩,h.idle⟩,rfl,rfl,rfl⟩
    (Nat.le_succ _) rfl rfl rfl rfl,start,rfl,rfl⟩
  change (stepInstr s (.clo rsmAddr 4 .next)).bind some = _
  rw [Straight.mask_step s h.toQuiet h.clean h.clear (by rw [h.enabled];rfl) _ (by decide)];rfl

def edit (d : Data) (t : Nat) (m v : Word) :=
  {d with board := Call.Pulse.drive m t d.board (0,v)}

theorem edge {m v : Word} {a b} (output : d.board.dio.getD 0 0 &&& m = 0)
    (past : ∀ e ∈ d.board.trace.head?, e.cycle < t) (ne : m ≠ 0)
    (mask : ∀ s : State, Straight.maskValue s a = some m)
    (value : ∀ s : State, Straight.sourceValue s b = some v) :
    At [.amk ttlAddr a b .next] t 1 d (edit d t m v) := by
  intro s h start clock room
  subst d t
  let u := finish s (Master.write s m v) (.amk ttlAddr a b .next) false
  refine ⟨u,?_,h.next ⟨⟨⟨rfl,h.aligned,rfl,room⟩,h.idle⟩,h.enabled,
    by simp [u,finish,Master.write,h.clear],rfl⟩ (Nat.le_succ _) rfl rfl rfl rfl,rfl,rfl,rfl⟩
  change (stepInstr s (.amk ttlAddr a b .next)).bind some = _
  rw [Master.amk_masked_step s h.toQuiet output past ne (mask _) (value _)];rfl

private theorem timerData (eq : callWaitView u = callWaitView s)
    (h : Ready s) (q : Straight.Ready u) (le : s.wallClock ≤ u.wallClock) :
    Ready u ∧ view u = view s := by
  have ext := (congrArg (fun z => z.1.2.2.2.2.2.2) eq)
  simp only [callWaitView,waitView,Prod.mk.injEq] at eq
  obtain ⟨⟨mem,raw,base,_,_,rd,_⟩,_,_,wr⟩ := eq
  refine ⟨h.next q le base rd wr raw,?_⟩
  unfold view
  rw [mem]
  have result := congrArg (fun x : MasterExt => Data.mk s.tcsMem x.scratch x.board x.sent x.frm) ext
  exact result

theorem fixed {hi lo} (valid : timMinLoad ≤ (hi ++ lo : Word).toNat) :
    Does (timerWords hi lo) (1+(hi ++ lo : Word).toNat) d d := by
  intro s h start room
  change s.pc+3 < _ at room
  obtain ⟨u,run,pc,free,clock,fetch,idle,align,clear,on,clean⟩ :=
    timer_wait_sound s hi lo h.toIssueReady (by omega) h.idle h.clear valid
  have q : Straight.Ready u := ⟨⟨⟨free,align,fetch.symm,by omega⟩,idle⟩,on,clear,clean⟩
  obtain ⟨next,same⟩ := timerData (timerView _ _ _ _ run).1 h q (by omega)
  exact ⟨u,run,next,same.trans start,pc,by omega⟩

theorem dynamic (r : Reg) (src : 2 ≤ r.toNat) (eq : d.get r = w) (valid : timMinLoad ≤ w.toNat) :
    Does [timerLoadReg r,timerHold] w.toNat d d := by
  intro s h start room
  change s.pc+2 < _ at room
  have rd := h.read src
  rw [start,eq] at rd
  obtain ⟨u,_,run,pc,free,clock,fetch,idle,align,clear,on,clean⟩ :=
    register_timer_sound s r w h.toIssueReady (by omega) h.idle h.clear rd valid
  have q : Straight.Ready u := ⟨⟨⟨free,align,fetch.symm,by omega⟩,idle⟩,on,clear,clean⟩
  obtain ⟨next,same⟩ := timerData (registerView _ _ _ run).1 h q (by omega)
  exact ⟨u,run,next,same.trans start,pc,clock⟩

end RTMQ.Lowering.Scan
