import Pipeline.RTMQ.Host.CoherentExecution
import RTMQ.Conversion.ProgramToMachine.RTProgramCompiler

namespace Pipeline.RTMQ.Point
open CatSeq RTMQ.Spec RTMQ.IR RTMQ.Lowering
open Host.Coherent Barrier RTProgramCompiler IslandScheduler ImageReplay CommitLog
variable {caps : RwgCaps} {B : Type} [BoardIO B] [Logged B] [Observer B]
variable {im : Array Word} {n t : Nat}


def cluster (k : RwgCaps) := (SyncFabric.coordinated (r := rack k)
  ⟨0,rfl,[(1,route),(2,route)],65535,7,16,by simp,of_decide_eq_true rfl,rfl⟩)

def ending (i : BoardId (rack caps)) := if i = 0 then dispatch else resume 7

theorem end_broadcast (i : BoardId (rack caps)) :
    Terminal (fragment (fabric caps) i .steady .wake true) (ending i) := by
  unfold ending
  split
  next h =>
    subst i
    rw [leader]
    exact .send _ _ rfl rfl
  next h =>
    rw [receiver i h]
    exact .receive _ _ rfl rfl

theorem coordinated_end (i : BoardId (rack caps)) :
    i ∈ (cluster caps).members ∧
    Terminal (Barrier.domain (cluster caps) i .steady .wake true) (ending i) := by
  have lt : i.val < 3 := i.isLt
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by
    rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h|h|h
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (Fin.ext h))
    · exact .inr (.inr (Fin.ext h))
  rcases cases with rfl|rfl|rfl <;> exact ⟨of_decide_eq_true rfl,end_broadcast _⟩

structure Entry (s : Straight.State B) (t : Nat) : Prop where
  start : Straight.Launch s
  fresh : Fresh s
  time : s.wallClock+2 = t

def Fragment (im : Array Word) (suffix : List Instr) (t n : Nat) (x y : B) (es : List Event) :=
  ∃ xs, Window im 0 (Straight.startup ++ xs ++ (suffix ++ Straight.shutdown)) ∧
    Segment xs n x y t es


theorem Fragment.of_layout {xs : List Instr} {tail : List Word} {i : BoardId (rack caps)}
    {x y : B} {es} (cap : im.size ≤ ichCapacity)
    (code : im.toList = ((Straight.startup ++ xs ++ (ending i ++ Straight.shutdown)).map encode) ++ tail)
    (safe : xs.all Instr.pcIndependent) (exec : Segment xs n x y t es) :
    Fragment im (ending i) t n x y es := by
  refine ⟨xs,⟨?_,?_,?_⟩,exec⟩
  · intro j hj
    rw [Nat.zero_add,← Array.getElem?_toList,code,List.getElem?_append_left (by simpa only [List.length_map] using hj),
      List.getElem?_map,List.getElem?_eq_getElem hj]
    rfl
  · rw [← Array.length_toList,code,List.length_append,List.length_map] at cap
    omega
  · have endSafe : (ending i).all Instr.pcIndependent := by unfold ending;split <;> rfl
    simp only [List.all_append,safe,endSafe,Bool.and_true]
    rfl

structure Exit (im : Array Word) (s u : Straight.State B) (board : B) (finish : Nat) : Prop where
  stop : Straight.Stopped u
  clock : u.wallClock = finish+17
  bound : u.pc ≤ im.size
  state : u.ext.board = board
  frame : Straight.Frame s u

structure Leader (im : Array Word) (s u : NodeState MasterExt) (finish : Nat) : Prop where
  exit : Exit im s u s.ext.board finish
  frames : u.ext.sent = stamp finish :: s.ext.sent
  path : Fetch im s u

structure Worker (im : Array Word) (s u : Straight.State B) (board : B)
    (finish : Nat) (es : List Event) : Prop where
  exit : Exit im s u board finish
  frames : u.ext.sent = s.ext.sent
  path : ∃ p v, Fetch im s p es ∧
    ProgramCFG.deliverFrame 7 65535 route (stamp finish) p = some v ∧ Fetch im v u

private theorem bound {pc} (w : Window im pc Straight.shutdown) : pc+2 ≤ im.size := by
  have dec := w.placed 1 (by decide)
  have ne : im[pc+1]? ≠ none := by rw [dec];simp
  have bound : pc+1 < im.size := by simpa using ne
  omega


theorem master {s : NodeState MasterExt} (e : Entry s t)
    (body : Fragment im dispatch t n s.ext.board s.ext.board []) :
    ∃ u, Leader im s u (t+n) := by
  obtain ⟨xs,w,seg⟩ := body
  rw [← e.time] at seg
  obtain ⟨v,r,rw,q,_,c,b,l,f⟩ := boot w (by decide) e.start e.fresh seg
  obtain ⟨a,h,code,g,_,d,y,m,k,_⟩ := send rw (.inl (by decide)) q r.fresh
  obtain ⟨u,last,st,pc,tick,bd,log,fr⟩ := shutdown code g h.fresh
  rw [e.time] at c
  exact ⟨u,⟨st,by omega,pc.symm ▸ bound code,bd.trans (y.trans b),f.trans (k.trans fr)⟩,
    by rw [log,m,l,c],(r.thenDo h).thenDo last⟩

theorem worker {s : Straight.State B} {y es} (e : Entry s t)
    (body : Fragment im (resume 7) t n s.ext.board y es)
    (sel : BoardIO.selector y scpAddr = scpAddr) :
    ∃ u, Worker im s u y (t+n) es := by
  obtain ⟨xs,w,seg⟩ := body
  rw [← e.time] at seg
  obtain ⟨v,r,rw,q,_,c,b,l,f⟩ := boot w (by decide) e.start e.fresh seg
  rw [e.time] at c
  obtain ⟨p,v',a,h,rx,h',code,g,_,d,z,k,_,_,m⟩ := receive (t+n) rw (.inl (by decide))
    (by rw [b];exact sel) q (by omega) r.fresh
  obtain ⟨u,last,st,pc,tick,bd,log,fr⟩ := shutdown code g h'.fresh
  refine ⟨u,⟨st,by omega,pc.symm ▸ bound code,bd.trans (z.trans b),f.trans (k.trans fr)⟩,
    log.trans (m.trans l),p,v',?_,rx,h'.thenDo last⟩
  simpa using r.thenDo h

variable {images : BoardId (rack caps) → Array Word}
theorem together {m r p m' r' p' outR outP er ep}
    (a : Leader (images 0) m m' t)
    (b : Worker (B := RwgState caps) (images 1) r r' outR t er)
    (c : Worker (B := RspState) (images 2) p p' outP t ep) :
    MachineRTProgramRun (fabric caps) images (states m r p) (states m' r' p') := by
  obtain ⟨rp,rv,r0,d,r1⟩ := b.path
  obtain ⟨pp,pv,p0,g,p1⟩ := c.path
  obtain ⟨run⟩ := fetchAll (images := images) a.path r0 p0
  obtain ⟨sync⟩ := Host.Coherent.broadcast (images := images) (m := m') (by rw [a.frames];simp) d g
  obtain ⟨stop⟩ := fetchAll (images := images) (Fetch.id m' a.path.fresh) r1 p1
  exact ⟨.trans run (.trans sync stop)⟩

end Pipeline.RTMQ.Point
