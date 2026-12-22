import RTMQ.Analysis.FetchTrace
import Pipeline.RTMQ.Host.Coherent

open CatSeq
namespace Pipeline.RTMQ.Host.Coherent
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source Barrier
open ImageReplay CommitLog
variable {B : Type} [BoardIO B] [Logged B] [Observer B] {im : Array Word} {caps : RwgCaps}

structure Window (im : Array Word) (pc : Nat) (xs : List Instr) : Prop where
  placed : EncodedAt im pc xs
  room : pc + xs.length ≤ ichCapacity
  safe : xs.all Instr.pcIndependent

theorem Window.split {pc xs ys} (w : Window im pc (xs ++ ys)) :
    Window im pc xs ∧ Window im (pc+xs.length) ys := by
  obtain ⟨code,room,ok⟩ := w
  rw [List.length_append] at room
  rw [List.all_append,Bool.and_eq_true] at ok
  refine ⟨⟨?_,by omega,ok.1⟩,⟨?_,by omega,ok.2⟩⟩
  · intro j h
    have eq := code j (by simp;omega)
    rw [List.getElem_append_left h] at eq
    exact eq
  · intro j h
    have eq := code (xs.length+j) (by simp [h])
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at eq
    simpa [Nat.add_assoc] using eq

def Fresh (s : Straight.State B) := Earlier (entries s) s.wallClock

omit [Observer B] in
theorem Fresh.after {s u : Straight.State B} (past : Fresh s)
    (same : u.ext.board = s.ext.board) (later : s.wallClock ≤ u.wallClock) :
    Fresh u := by
  unfold Fresh entries
  rw [same]
  exact Earlier.later past later

structure Fetch (im : Array Word) (s u : Straight.State B) (es : List Event := []) : Prop where
  ordered : s.pc ≤ u.pc
  run : runImage im (u.pc - s.pc) s = some u
  observed : fetchTrace im (u.pc - s.pc) s = some (u,es)
  fresh : Fresh u

theorem Fetch.thenDo {s t u : Straight.State B} {es fs} (p : Fetch im s t es) (q : Fetch im t u fs) :
    Fetch im s u (es ++ fs) := by
  have a := p.ordered
  have b := q.ordered
  refine ⟨by omega,?_,?_,q.fresh⟩
  · rw [show u.pc-s.pc = (t.pc-s.pc)+(u.pc-t.pc) by omega,runImage_add,p.run]
    exact q.run
  · rw [show u.pc-s.pc = (t.pc-s.pc)+(u.pc-t.pc) by omega]
    exact fetch_append p.observed q.observed

theorem Fetch.id (s : Straight.State B) (past : Fresh s) : Fetch im s s := by
  refine ⟨Nat.le_refl _,?_,?_,past⟩
  · rw [Nat.sub_self,runImage_eq_iter]; rfl
  · rw [Nat.sub_self]; rfl

theorem Window.exec {s t : Straight.State B} {xs es}
    (w : Window im s.pc xs) (h : bodyTrace xs s = some (t,es)) (pc : t.pc = s.pc+xs.length)
    (endLog : Fresh t) : Fetch im s t es := by
  refine ⟨by omega,?_,?_,endLog⟩
  · rw [pc,Nat.add_sub_cancel_left]
    exact runBody_fetch xs im s t w.placed (List.all_eq_true.mp w.safe) w.room (body_run h)
  · rw [pc,Nat.add_sub_cancel_left]
    exact body_fetch w.placed (List.all_eq_true.mp w.safe) w.room h

theorem Window.quiet {s t : Straight.State B} {xs} (w : Window im s.pc xs)
    (h : runBody s xs = some t) (pc : t.pc = s.pc+xs.length)
    (past : Fresh s) (same : t.ext.board = s.ext.board) (clean : NoPdm xs) : Fetch im s t :=
  w.exec (body_quiet h (congrArg Logged.log same) past clean) pc (past.after same (body_log h).1)

theorem Window.take {s t : Straight.State B} {xs ys}
    (w : Window im s.pc (xs ++ ys)) (h : runBody s xs = some t) (pc : t.pc = s.pc+xs.length)
    (past : Fresh s) (same : t.ext.board = s.ext.board) (clean : NoPdm xs) :
    Fetch im s t ∧ Window im t.pc ys :=
  ⟨w.split.1.quiet h pc past same clean,pc.symm ▸ w.split.2⟩

private theorem cons_clean {i : Instr} {xs} (first : ∀ pre, writesPdm pre i = false)
    (tail : NoPdm xs) : NoPdm (i :: xs) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|h
  · exact first
  · exact tail j h

private theorem nil_clean : NoPdm [] := by intro i hi; cases hi

theorem arm_clean (tag : Fin 8192) : NoPdm (park tag) := by
  repeat' first | exact nil_clean | (apply cons_clean; intro; rfl)

theorem gap_clean (p : Gap.Policy) (n : Nat) : NoPdm (Gap.emit p n) := by
  intro i hi pre
  unfold Gap.emit at hi
  split at hi
  · simp only [timWait,timerWords,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> rfl
  · simp only [linearWait,List.mem_append,List.mem_replicate] at hi
    rcases hi with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl

theorem window {i : BoardId (rack caps)} {xs ys : List Instr}
    {b : Binding schema} {head body : Island (rack caps) schema}
    (x : IslandStream head i b xs) (y : IslandStream body i b ys)
    (e : im = ((sequence i xs ys).map encode).toArray)
    (capacity : (sequence i xs ys).length ≤ ichCapacity) :
    Window im 0 (sequence i xs ys) := by
  refine ⟨?_,by simpa using capacity,independent (streamIndependent x) (streamIndependent y)⟩
  intro j h
  simp [e,h]


/-- The effect of a block, available at any relocation. -/
def Segment (xs : List Instr) (duration : Nat) (before after : B) (time : Nat) (es : List Event := []) : Prop :=
  ∀ s : Straight.State B, Straight.Ready s → s.ext.board = before →
    s.wallClock = time → Fresh s → s.pc + xs.length < ichCapacity →
    ∃ u, bodyTrace xs s = some (u,es) ∧ Fresh u ∧ Straight.Ready u ∧
      u.pc = s.pc+xs.length ∧ u.wallClock = time+duration ∧
      u.ext.board = after ∧ u.ext.sent = s.ext.sent ∧ Straight.Frame s u

theorem Segment.delay (p : Gap.Policy) (n : Nat) (hi : n ≤ 2^32) (x : B) (t : Nat) :
    Segment (Gap.emit p n) n x x t := by
  intro s q board time past room
  obtain ⟨u,run,r,pc,c,b,h,_,_,_,f⟩ := Straight.wait p s q n hi room
  exact ⟨u,body_quiet run (congrArg Logged.log b) past (gap_clean p n),
    past.after b (by omega),r,pc,c.trans (congrArg (· + n) time),b.trans board,h,f⟩

theorem Segment.join {xs ys m n t es fs} {x y z : B}
    (h : Segment xs m x y t es) (k : Segment ys n y z (t+m) fs) :
    Segment (xs ++ ys) (m+n) x z t (es ++ fs) := by
  intro s q board time past room
  rw [List.length_append] at room
  obtain ⟨u,r,up,rq,pc,c,ub,h1,f⟩ := h s q board time past (by omega)
  obtain ⟨v,e,vp,vq,pc',c',vb,h2,g⟩ := k u rq ub c up (by omega)
  refine ⟨v,body_append r e,vp,vq,by rw [pc',pc,List.length_append,Nat.add_assoc],by omega,
    vb,h2.trans h1,f.trans g⟩

theorem Segment.fetch {xs ys n t es} {x y : B} {s : Straight.State B} (h : Segment xs n x y t es)
    (w : Window im s.pc (xs ++ ys)) (pos : 0 < ys.length)
    (q : Straight.Ready s) (board : s.ext.board = x) (time : s.wallClock = t) (past : Fresh s) :
    ∃ u, Fetch im s u es ∧ Window im u.pc ys ∧ Straight.Ready u ∧ u.pc = s.pc+xs.length ∧
      u.wallClock = t+n ∧ u.ext.board = y ∧ u.ext.sent = s.ext.sent ∧ Straight.Frame s u := by
  have cap := w.room
  rw [List.length_append] at cap
  obtain ⟨u,r,up,ready,pc,clock,b,h1,f⟩ := h s q board time past (by omega)
  exact ⟨u,w.split.1.exec r pc up,pc.symm ▸ w.split.2,ready,pc,clock,b,h1,f⟩

theorem boot {s : Straight.State B} {xs ys n y es}
    (w : Window im 0 (Straight.startup ++ xs ++ ys)) (pos : 0 < ys.length)
    (init : Straight.Launch s) (past : Fresh s)
    (body : Segment xs n s.ext.board y (s.wallClock+2) es) :
    ∃ u, Fetch im s u es ∧ Window im u.pc ys ∧ Straight.Ready u ∧
      u.pc = 2+xs.length ∧ u.wallClock = s.wallClock+2+n ∧ u.ext.board = y ∧
      u.ext.sent = s.ext.sent ∧ Straight.Frame s u := by
  obtain ⟨a,r,q,pc,t,b,sent,f⟩ := Straight.start s init
  rw [← init.pc,List.append_assoc] at w
  obtain ⟨ok,w⟩ := w.take r (by rw [pc,init.pc];rfl) past b (by
    intro i hi pre; simp [Straight.startup] at hi; rcases hi with rfl|rfl <;> rfl)
  obtain ⟨u,fetch,w',ready,pc',clock,board,h1,g⟩ := body.fetch w pos q b t ok.fresh
  exact ⟨u,ok.thenDo fetch,w',ready,by omega,clock,board,h1.trans sent,f.trans g⟩

theorem shutdown {s : Straight.State B}
    (w : Window im s.pc Straight.shutdown) (q : Straight.Ready s) (past : Fresh s) :
    ∃ u, Fetch im s u ∧ Straight.Stopped u ∧ u.pc = s.pc+2 ∧
      u.wallClock = s.wallClock+2 ∧ u.ext.board = s.ext.board ∧
      u.ext.sent = s.ext.sent ∧ Straight.Frame s u := by
  have bound := w.room
  change s.pc+2 ≤ _ at bound
  obtain ⟨u,r,st,pc,t,b,h,_,_,f⟩ := Straight.stop s q.toQuiet q.clean q.clear (by rw [q.enabled]; rfl) (by omega)
  exact ⟨u,w.quiet r pc past b (by
    intro i hi pre; simp [Straight.shutdown] at hi; rcases hi with rfl|rfl <;> rfl),st,pc,t,b,h,f⟩

abbrev stamp (sender : Nat) := (sender+10,message 65535 7)

theorem send {s : NodeState MasterExt} {ys}
    (w : Window im s.pc (dispatch ++ ys)) (pos : 0 < ys.length ∨ s.pc+15 < ichCapacity) (q : Straight.Ready s) (past : Fresh s) :
    ∃ u, Fetch im s u ∧ Window im u.pc ys ∧ Straight.Ready u ∧ u.pc = s.pc+dispatch.length ∧
      u.wallClock = s.wallClock+15 ∧ u.ext.board = s.ext.board ∧
      u.ext.sent = stamp s.wallClock::s.ext.sent ∧ Straight.Frame s u ∧
      u.tcsMem = s.tcsMem ∧ u.tcsReady = s.tcsReady := by
  have cap := w.room
  rw [List.length_append] at cap
  change s.pc+(15+ys.length) ≤ _ at cap
  obtain ⟨u,r,ready,pc,t,b,f,sent,mem,raw⟩ := send_run s 7 65535 (by decide) q (by omega)
  unfold dispatch at w
  rw [List.append_assoc] at w
  obtain ⟨h,w⟩ := w.take r pc past b (by
    repeat' first | exact nil_clean | (apply cons_clean; intro; rfl))
  obtain ⟨v,run,qv,hv,time,board,log,_,mem2,raw2,frame⟩ :=
    Straight.wait .minWords u ready 4 (by decide) (by change u.pc+4 < _;omega)
  obtain ⟨endRun,tail⟩ := w.take run hv h.fresh board (gap_clean .minWords 4)
  exact ⟨v,h.thenDo endRun,tail,qv,by change v.pc = u.pc+4 at hv;change v.pc = s.pc+15;omega,
    by omega,board.trans b, log.trans sent,f.trans frame,mem2.trans mem,raw2.trans raw⟩

theorem receive {s : Straight.State B} {ys} (sender : Nat)
    (w : Window im s.pc (resume 7 ++ ys)) (pos : 0 < ys.length ∨ s.pc+6 < ichCapacity)
    (sel : BoardIO.selector s.ext.board scpAddr = scpAddr) (q : Straight.Ready s)
    (early : s.wallClock ≤ sender) (past : Fresh s) :
    ∃ p v u, Fetch im s p ∧ ProgramCFG.deliverFrame 7 65535 route (stamp sender) p = some v ∧
      Fetch im v u ∧ Window im u.pc ys ∧ Straight.Ready u ∧ u.pc = s.pc+6 ∧
      u.wallClock = sender+15 ∧ u.ext.board = s.ext.board ∧ Straight.Frame s u ∧
      u.tcsMem = s.tcsMem ∧ u.tcsReady = s.tcsReady ∧ u.ext.sent = s.ext.sent := by
  have cap := w.room
  rw [List.length_append] at cap
  change s.pc+(6+ys.length) ≤ _ at cap
  obtain ⟨p,v,u,pre,delivery,post,r,pc,vpc,upc,t,b,f,_,bp,bv,tv,mem,raw,sent⟩ :=
    receive_run s 7 65535 route rfl (phase := .steady) (by decide)
      sender sender early (Nat.le_refl _) q (by omega) sel
  unfold resume at w
  rw [List.append_assoc] at w
  obtain ⟨a,w⟩ := w.take pre pc past bp (arm_clean _)
  rw [← vpc] at w
  obtain ⟨c,tail⟩ := w.take post (by change u.pc = v.pc+1;omega) (a.fresh.after bv tv)
    (b.trans (bv.trans bp).symm) (by intro i hi pre; change i ∈ [_] at hi; simp at hi; subst i; rfl)
  exact ⟨p,v,u,a,delivery,c,tail,r,upc,t,b,f,mem,raw,sent⟩

structure Input where
  arrival : Nat
  release : Nat
  hi : Word
  lo : Word

def Input.sender (e : Input) := e.arrival + e.release + 1
def Input.epoch (e : Input) := e.sender + 15

def Input.inject (e : Input) (s : NodeState MasterExt) :=
  receiveData s e.arrival 13 e.hi e.lo e.release

theorem request {s : NodeState MasterExt} {ys}
    (e : Input) (w : Window im s.pc (resume 13 ++ ys)) (pos : 0 < ys.length)
    (q : Straight.Ready s) (early : s.wallClock+6 ≤ e.arrival) (past : Fresh s) :
    ∃ p v u, Fetch im s p ∧ e.inject p = some v ∧ Fetch im v u ∧ Window im u.pc ys ∧
      Straight.Ready u ∧ u.pc = s.pc+6 ∧ u.wallClock = e.sender ∧ u.ext.board = s.ext.board ∧
      u.ext.sent = s.ext.sent ∧ Straight.Frame s u := by
  have cap := w.room
  rw [List.length_append] at cap
  change s.pc+(6+ys.length) ≤ _ at cap
  obtain ⟨p,pre,a,pc,t,b,h,f,_,clean,_,_⟩ := park_run s 13 q (by omega) rfl
  obtain ⟨v,u,delivered,post,r,entry,pc',time,board,log,frame,_,bv,tv,_,_⟩ :=
    wake p 13 a clean (by omega) e.arrival e.release (by omega) e.hi e.lo
  unfold resume at w
  rw [List.append_assoc] at w
  obtain ⟨first,w⟩ := w.take pre pc past b (arm_clean _)
  rw [← entry] at w
  obtain ⟨fin,tail⟩ := w.take post (by change u.pc = v.pc+1;omega) (first.fresh.after bv tv)
    (board.trans bv.symm) (by intro i hi pre; change i ∈ [_] at hi; simp at hi; subst i; rfl)
  exact ⟨p,v,u,first,delivered,fin,tail,r,by omega,time,board.trans b,log.trans h,f.trans frame⟩

structure Exit (im : Array Word) (s u : Straight.State B) (board : B) (t : Nat) : Prop where
  stopped : Straight.Stopped u
  pc : u.pc = im.size
  clock : u.wallClock = t
  state : u.ext.board = board
  frame : Straight.Frame s u

structure Leader (im : Array Word) (e : Input) (n : Nat) (s u : NodeState MasterExt) : Prop where
  exit : Exit im s u s.ext.board (e.epoch+n+15+2)
  frames : u.ext.sent = stamp (e.epoch+n) :: stamp e.sender :: s.ext.sent
  path : ∃ p v a, Fetch im s p ∧ e.inject p = some v ∧ Fetch im v a ∧
    a.ext.sent = stamp e.sender :: s.ext.sent ∧ Fetch im a u

structure Worker (im : Array Word) (e : Input) (n : Nat) (s u : Straight.State B)
    (board : B) (es : List Event) : Prop where
  exit : Exit im s u board (e.epoch+n+15+2)
  path : ∃ p v a b, Fetch im s p ∧
    ProgramCFG.deliverFrame 7 65535 route (stamp e.sender) p = some v ∧ Fetch im v a es ∧
    ProgramCFG.deliverFrame 7 65535 route (stamp (e.epoch+n)) a = some b ∧ Fetch im b u


theorem workerPath {s : Straight.State B} {e : Input} {xs ys k n} {output : B} {es : List Event}
    (init : Straight.Launch s) (past : Fresh s)
    (sel : ∀ board : B, BoardIO.selector board scpAddr = scpAddr)
    (early : s.wallClock+2+k ≤ e.sender)
    (idle : Segment xs k s.ext.board s.ext.board (s.wallClock+2))
    (eff : Segment ys n s.ext.board output e.epoch es)
    (w : Window im 0 (Straight.startup ++ xs ++ resume 7 ++ ys ++ (resume 7 ++ Straight.shutdown)))
    (size : im.size = 2 + xs.length + 6 + ys.length + (6+2)) :
    ∃ u, Worker im e n s u output es := by
  rw [List.append_assoc _ ys,List.append_assoc _ (resume 7)] at w
  obtain ⟨a,ra,wa,qa,pca,ta,ba,_,fa⟩ :=
    boot w (by rw [List.length_append];exact Nat.add_pos_left (by decide) _) init past idle
  obtain ⟨p,v,d,rp,dev,rd,wd,qd,pcd,td,bd,fd,_⟩ :=
    receive e.sender wa (Or.inl (by rw [List.length_append];exact Nat.add_pos_right _ (by decide)))
      (sel _) qa (by omega) ra.fresh
  obtain ⟨t,rt,wt,qt,pct,tt,bt,_,ft⟩ :=
    eff.fetch wd (by decide) qd (bd.trans ba) td rd.fresh
  obtain ⟨h,j,g,rh,dev',rg,wg,qg,pcg,tg,bg,fg,_⟩ :=
    receive (e.epoch+n) wt (Or.inl (by decide)) (sel _) qt (by rw [tt];exact Nat.le_refl _) rt.fresh
  obtain ⟨u,ru,stop,pcu,tu,bu,_,fu⟩ := shutdown wg qg rg.fresh
  exact ⟨u,⟨stop,by omega,by omega,bu.trans (bg.trans bt),
    fa.trans (fd.trans (ft.trans (fg.trans fu)))⟩,
    p,v,h,j,ra.thenDo rp,dev,by simpa using (rd.thenDo rt).thenDo rh,dev',rg.thenDo ru⟩

theorem leaderPath {s : NodeState MasterExt} {e : Input} {xs ys k n}
    (init : Straight.Launch s) (past : Fresh s) (early : s.wallClock+2+k+6 ≤ e.arrival)
    (idle : Segment xs k s.ext.board s.ext.board (s.wallClock+2))
    (eff : Segment ys n s.ext.board s.ext.board e.epoch)
    (w : Window im 0 (Straight.startup ++ xs ++ (resume 13 ++ dispatch) ++ ys ++
      (dispatch ++ Straight.shutdown)))
    (size : im.size = 2 + xs.length + (6+15) + ys.length + (15+2)) :
    ∃ u, Leader im e n s u := by
  rw [List.append_assoc _ ys,List.append_assoc _ (resume 13 ++ dispatch),
    List.append_assoc (resume 13)] at w
  obtain ⟨a,ra,wa,qa,pca,ta,ba,ha,fa⟩ :=
    boot w (by rw [List.length_append];exact Nat.add_pos_left (by decide) _) init past idle
  obtain ⟨p,v,d,rp,dev,rd,wd,qd,pcd,td,bd,hd,fd⟩ :=
    request e wa (by rw [List.length_append];exact Nat.add_pos_left (by decide) _) qa (by omega) ra.fresh
  obtain ⟨m,rm,wm,qm,pcm,tm,bm,hm,fm,_⟩ :=
    send wd (Or.inl (by rw [List.length_append];exact Nat.add_pos_right _ (by decide))) qd rd.fresh
  have log : m.ext.sent = stamp e.sender :: s.ext.sent := by rw [hm,td,hd,ha]
  obtain ⟨t,rt,wt,qt,pct,tt,bt,ht,ft⟩ :=
    eff.fetch wm (by decide) qm (bm.trans (bd.trans ba)) (by rw [tm,td];rfl) rm.fresh
  obtain ⟨g,rg,wg,qg,pcg,tg,bg,hg,fg,_⟩ := send wt (Or.inl (by decide)) qt rt.fresh
  obtain ⟨u,ru,stop,pcu,tu,bu,hu,fu⟩ := shutdown wg qg rg.fresh
  change m.pc = d.pc+15 at pcm
  change g.pc = t.pc+15 at pcg
  exact ⟨u,⟨stop,by omega,by omega,bu.trans (bg.trans bt),
    fa.trans (fd.trans (fm.trans (ft.trans (fg.trans fu))))⟩,by rw [hu,hg,tt,ht,log],
    p,v,m,ra.thenDo rp,dev,rd.thenDo rm,log,(rt.thenDo rg).thenDo ru⟩


def states (m : NodeState MasterExt) (r : NodeState (RwgExt caps)) (p : NodeState RspExt) :
    BoardStates (rack caps)
  | ⟨0,_⟩ => m
  | ⟨1,_⟩ => r
  | ⟨2,_⟩ => p

private theorem slots {P : BoardId (rack caps) → Prop}
    (a : P 0) (b : P 1) (c : P 2) : ∀ i, P i := by
  intro i
  have lt : i.val < 3 := i.isLt
  have alt : i = 0 ∨ i = 1 ∨ i = 2 := by
    rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h|h|h
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (Fin.ext h))
    · exact .inr (.inr (Fin.ext h))
  rcases alt with rfl|rfl|rfl <;> assumption

variable {images : BoardId (rack caps) → Array Word}

theorem fetchAll {m r p m' r' p'} {es fs}
    (a : Fetch (B := MasterState) (images 0) m m')
    (b : Fetch (B := RwgState caps) (images 1) r r' es)
    (c : Fetch (B := RspState) (images 2) p p' fs) :
    MachineRTProgramRun (fabric caps) images (states m r p) (states m' r' p') := by
  exact ⟨.localRun (fun i => (states m' r' p' i).pc - (states m r p i).pc)
    (slots a.run b.run c.run)⟩

theorem broadcast {m r p r' p'} {t}
    (sent : stamp t ∈ m.ext.sent)
    (b : ProgramCFG.deliverFrame 7 65535 route (stamp t) r = some r')
    (c : ProgramCFG.deliverFrame 7 65535 route (stamp t) p = some p') :
    MachineRTProgramRun (fabric caps) images (states m r p) (states m r' p') := by
  refine ⟨.broadcast (slots (.sender rfl) ?_ ?_)⟩
  · exact .frame (by change (1 : Fin 3) ≠ 0;decide) _ sent b
  · exact .frame (by change (2 : Fin 3) ≠ 0;decide) _ sent c

theorem combine {e n m r p m' r' p' outR outP er ep}
    (a : Leader (images 0) e n m m')
    (b : Worker (B := RwgState caps) (images 1) e n r r' outR er)
    (c : Worker (B := RspState) (images 2) e n p p' outP ep) :
    MachineRTProgramRun (fabric caps) images (states m r p) (states m' r' p') := by
  obtain ⟨mp,mv,ma,m0,ext,m1,log,m2⟩ := a.path
  obtain ⟨rp,rv,ra,rb,r0,d1,r1,d2,r2⟩ := b.path
  obtain ⟨pp,pv,pa,pb,p0,g1,p1,g2,p2⟩ := c.path
  obtain ⟨booted⟩ := fetchAll (images := images) m0 r0 p0
  have event : MachinePath (fabric caps) images (states mp rp pp) (states mv rp pp) := by
    refine .scpExternal e.arrival 13 e.hi e.lo e.release ext (slots ?_ ?_ ?_)
    · intro bad; exact (bad rfl).elim
    · exact fun _ => rfl
    · exact fun _ => rfl
  obtain ⟨start⟩ := fetchAll (images := images) m1 (Fetch.id rp r0.fresh) (Fetch.id pp p0.fresh)
  obtain ⟨first⟩ := broadcast (images := images) (m := ma) (by rw [log]; simp) d1 g1
  obtain ⟨run⟩ := fetchAll (images := images) m2 r1 p1
  obtain ⟨last⟩ := broadcast (images := images) (m := m') (by rw [a.frames]; simp) d2 g2
  obtain ⟨stop⟩ := fetchAll (images := images) (Fetch.id m' m2.fresh) r2 p2
  exact ⟨.trans booted (.trans event (.trans start (.trans first (.trans run (.trans last stop)))))⟩


variable {s : Schema}

def imagesOf (old : Shot (rack caps) s) (b : Binding s) (i : BoardId (rack caps)) :=
  (old.bind b).materialize.boards[i.val].2.data

def Realizes (b : Binding s) (a : Island (rack caps) s) (i : BoardId (rack caps))
    (k : Nat) (x y : B) (time : Nat) (es : List Event := []) : Prop :=
  ∀ xs, IslandStream a i b xs → Segment xs k x y time es

private theorem workerCompiled {a b : Binding s} {old : Shot (rack caps) s}
    {schedule : Schedule (rack caps) s} {head body : Island (rack caps) s}
    (compiled : compile schedule a (some (fabric caps)) = .ok old)
    (sync : schedule.epochs = .sync head (inbox caps) (.last body))
    {i : BoardId (rack caps)} (worker : i ≠ 0)
    {st : Straight.State B} {e : Input} {k n} {output : B} {es : List Event}
    (init : Straight.Launch st) (past : Fresh st)
    (sel : ∀ board : B, BoardIO.selector board scpAddr = scpAddr)
    (early : st.wallClock+2+k ≤ e.sender)
    (idle : Realizes b head i k st.ext.board st.ext.board (st.wallClock+2))
    (eff : Realizes b body i n st.ext.board output e.epoch es) :
    ∃ u, Worker (imagesOf old b i) e n st u output es := by
  obtain ⟨xs,ys,first,second,img,cap⟩ := layout_code (b := b) compiled sync i
  have w := window first second img cap
  simp only [sequence,startCode,stopCode,worker,↓reduceIte] at w img
  refine workerPath init past sel early (idle xs first) (eff ys second) w ?_
  unfold imagesOf
  rw [img,List.size_toArray,List.length_map]
  simp only [List.length_append]
  rfl

structure Environment (e : Input) (k : Nat) (m : NodeState MasterExt)
    (r : NodeState (RwgExt caps)) (p : NodeState RspExt) : Prop where
  master : Straight.Launch m
  rwg : Straight.Launch r
  rsp : Straight.Launch p
  masterLog : Fresh m
  rwgLog : Fresh r
  rspLog : Fresh p
  arrival : m.wallClock+2+k+6 ≤ e.arrival
  rf : r.wallClock+2+k ≤ e.sender
  servo : p.wallClock+2+k ≤ e.sender

theorem coordinated {a b : Binding s} {old : Shot (rack caps) s}
    {schedule : Schedule (rack caps) s} {head body : Island (rack caps) s}
    (compiled : compile schedule a (some (fabric caps)) = .ok old)
    (sync : schedule.epochs = .sync head (inbox caps) (.last body))
    {m r p e k n outR outP er ep} (env : Environment (caps := caps) e k m r p)
    (idleM : Realizes b head 0 k m.ext.board m.ext.board (m.wallClock+2))
    (idleR : Realizes b head 1 k r.ext.board r.ext.board (r.wallClock+2))
    (idleP : Realizes b head 2 k p.ext.board p.ext.board (p.wallClock+2))
    (lead : Realizes b body 0 n m.ext.board m.ext.board e.epoch)
    (rf : Realizes b body 1 n r.ext.board outR e.epoch er)
    (servo : Realizes b body 2 n p.ext.board outP e.epoch ep) :
    let im := imagesOf old b
    ∃ u v w, MachineRTProgramRun (fabric caps) im (states m r p) (states u v w) ∧
      Leader (im 0) e n m u ∧ Worker (im 1) e n r v outR er ∧ Worker (im 2) e n p w outP ep := by
  obtain ⟨xs,ys,first,second,img,cap⟩ := layout_code (b := b) compiled sync 0
  have w := window first second img cap
  simp only [sequence,startCode,stopCode,↓reduceIte] at w img
  have size : (imagesOf old b 0).size = 2+xs.length+(6+15)+ys.length+(15+2) := by
    unfold imagesOf
    rw [img,List.size_toArray,List.length_map]
    simp only [List.length_append]
    rfl
  obtain ⟨_,master⟩ := leaderPath env.master env.masterLog env.arrival (idleM xs first) (lead ys second) w size
  obtain ⟨_,rwg⟩ := workerCompiled compiled sync (i := 1) (by change (1 : Fin 3) ≠ 0;decide)
    env.rwg env.rwgLog (fun _ => rfl) env.rf idleR rf
  obtain ⟨_,rsp⟩ := workerCompiled compiled sync (i := 2) (by change (2 : Fin 3) ≠ 0;decide)
    env.rsp env.rspLog (fun _ => rfl) env.servo idleP servo
  exact ⟨_,_,_,combine (images := imagesOf old b) master rwg rsp,master,rwg,rsp⟩

end Pipeline.RTMQ.Host.Coherent
