import RTMQ.Checker.BoardState
import RTMQ.Checker.Gate
import RTMQ.Checker.Pulse

namespace RTMQ.Lowering.Reentry
open RTMQ.Spec RTMQ.IR Call Pulse

def digital (pins : IdlePins) (direction : Word := 0) : IdleBoard := {pins,direction}

theorem audited {p : IdlePins} {dir : Word} {s : Master.State} :
    ((digital p dir).audit .master s).isOk =
      (p.matches s.ext.board.ttl && s.ext.board.dio.getD 0 0 == dir) := by
  simp +ground [IdleBoard.audit,bind,Except.bind,pure,Except.pure,digital,RwgProtection.empty]
  split <;> rename_i h
  · split
    · rename_i k; rw [h,k];simp; rfl
    · rename_i k;rw [h,beq_eq_false_iff_ne.mpr k];rfl
  · simp [h];rfl

def level (m : Word) (ttl : Word) (es : List Change) :=
  es.foldl (fun old e => masked old m e.2) ttl

theorem outputs (b : MasterState) (m : Word) (base : Nat) (es : List Change) :
    let out := es.foldl (drive m base) b
    out.ttl = level m b.ttl es ∧ out.dio = b.dio := by
  induction es generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih => exact ih (drive m base b e)

structure Active (pins : IdlePins) (dir m : Word) (s : Master.State) : Prop extends Input m s where
  pinsMatch : ((digital pins dir).audit .master s).isOk

/-- The transition obligation depends only on the last level of each bit.
Only the modeled source mask is known, including on a later invocation. -/
def Covers (src dst : IdlePins) (m : Word) (es : List Change) : Prop :=
  ∀ ttl, src.matches ttl → dst.matches (level m ttl es)

variable {src dst : IdlePins} {dir m : Word} {xs : List TimedWord} {es : List Change}
    {s : Master.State} {im : Array Word}

theorem run (trace : Trace m 0 xs es) (covered : Covers src dst m es)
    (located : EncodedAt im s.pc (xs.flatMap TimedWord.words))
    (fits : s.pc + (xs.flatMap TimedWord.words).length < ichCapacity) (a : Active src dir m s) :
    ∃ u, runImage im (xs.flatMap TimedWord.words).length s = some u ∧
      Active dst dir m u ∧ Body s u (xs.flatMap TimedWord.words) (xs.map TimedWord.cycles).sum ∧
      u.ext.board = es.foldl (drive m s.wallClock) s.ext.board := by
  obtain ⟨u,d,q,board⟩ := trace.exec a.toInput (base := s.wallClock) rfl fits
  refine ⟨u,runBody_fetch _ _ _ _ located trace.independent (Nat.le_of_lt fits) d.run,
    ⟨q,?_⟩,d,board⟩
  have initial := a.pinsMatch
  rw [audited,Bool.and_eq_true_iff] at initial ⊢
  obtain ⟨ttl,dio⟩ := outputs s.ext.board m s.wallClock es
  rw [board,ttl,dio]
  exact ⟨covered _ initial.1,initial.2⟩


theorem preserves (p : IdlePins) (m : Word) : Covers p p m [] := fun _ h => h

theorem last {p q : IdlePins} {m v : Word} (es : List Change) (t : Nat)
    (covers : q.mask &&& m = q.mask) (value : q.matches v) :
    Covers p q m (es ++ [(t,v)]) := by
  intro ttl _
  simp only [IdlePins.matches,beq_iff_eq,level,List.foldl_append,List.foldl_cons,List.foldl_nil]
  have data : v &&& q.mask = q.value := eq_of_beq value
  generalize List.foldl _ _ _ = prev
  rw [← data]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bit := congrArg (fun x => x.getLsbD i) covers
  cases h : q.mask[i] <;> simp [masked,hi,h] at bit ⊢
  simp [bit]

end RTMQ.Lowering.Reentry
namespace RTMQ.Lowering.Call.Gate
open RTMQ.Spec RTMQ.IR
private def cool (b : RwgState caps) (t : Nat) (xs : List (Fin 4)) : Except String PUnit :=
  forIn xs PUnit.unit fun port _ => do
    unless max b.portReady[port] b.strobeReady[port] ≤ t do throw s!"port {port} cooldown"
    return .yield PUnit.unit

private theorem mono (b : RwgState caps) {x y : Nat} (le : x ≤ y) (xs : List (Fin 4))
    (ok : cool b x xs = .ok PUnit.unit) : cool b y xs = .ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [cool,List.forIn_cons,bind,Except.bind,pure,Except.pure] at ok ⊢
    by_cases h : max b.portReady[p] b.strobeReady[p] ≤ x
    · simp only [h,Nat.le_trans h le, ite_true] at ok ⊢;exact ih ok
    simp only [h,ite_false] at ok;contradiction

theorem later {s u : Rwg.Machine caps} (inv : IdleBoard)
    (initial : (inv.audit (.rwg caps) s).isOk)
    (same : u.ext.board = s.ext.board) (le : s.wallClock ≤ u.wallClock) :
    (inv.audit (.rwg caps) u).isOk := by
  cases h : cool s.ext.board s.wallClock (List.finRange 4) with
  | error e =>
    simp only [cool,bind,Except.bind,pure,Except.pure] at h
    simp only [IdleBoard.audit,bind,Except.bind,pure,Except.pure] at initial
    rw [h] at initial
    simp only [Except.isOk,throw] at initial
    repeat' first | contradiction | split at initial
  | ok x =>
    have h' := mono s.ext.board le (List.finRange 4) h
    unfold cool at h h'
    simp only [IdleBoard.audit,same] at initial ⊢
    rw [h] at initial
    rw [h'];exact initial

/-- For any ready audited entry, the pair of PDM changes cannot disturb an
open port outside the change or a floor that depends on such a port. -/
theorem holds_set {p : RwgProtection} {b : RwgState caps} {v : BitVec 20}
    (ok : p.holds b)
    (ports : ∀ i ∈ p.openPorts, (set b v).pdm.extractLsb' (4*i.val) 3 = 0)
    (lanes : ∀ pair ∈ p.floors, (set b v).pdm.extractLsb' (4*(pair.1.val/32)) 3 = 0) :
    p.holds (set b v) := by
  simp only [RwgProtection.holds,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok ⊢
  refine ⟨ports,fun pair mem => ?_⟩
  obtain ⟨⟨⟨a,_⟩,b'⟩,c⟩ := ok.2 pair mem
  exact ⟨⟨⟨a,lanes pair mem⟩,b'⟩,c⟩

theorem Installed.idle {s : Rwg.Machine caps} (inv : IdleBoard)
    (installed : Installed caps im fn a b load)
    (entry : (inv.audit (.rwg caps) s).isOk) (ready : Ready s)
    (pdm : s.ext.board.pdm = (0#12 ++ b) &&& 0x7777)
    (cont : s.pc+1 < ichCapacity) (call : im[s.pc]? = some (encode (.clo ptrAddr fn .pause)))
    (safe : inv.protection.holds (set s.ext.board a)) :
    ∃ x y v, runImage im 3 s = some x ∧ runImage im 4 x = some y ∧ runImage im 4 y = some v ∧
      Return im s v (27+load) ∧ x.wallClock = s.wallClock+12 ∧
      x.ext.board = set s.ext.board a ∧ inv.protection.holds x.ext.board ∧
      y.wallClock = s.wallClock+14+load ∧ y.ext.board = s.ext.board ∧
      v.ext.board = s.ext.board ∧ (inv.audit (.rwg caps) v).isOk := by
  obtain ⟨x,y,v,hx,cx,bx,hy,cy,by',hv,bv,ret,_⟩ := installed s ready cont call
  have restore : y.ext.board = s.ext.board := by
    rw [by',bx];unfold set;rw [← pdm]
  rw [restore] at bv
  exact ⟨x,y,v,hx,hy,hv,ret,cx,bx,bx.symm ▸ safe,cy,restore,bv,
    later inv entry bv (ret.clock.symm ▸ Nat.le_add_right ..)⟩

end RTMQ.Lowering.Call.Gate
namespace RTMQ.Lowering
open RTMQ.Spec CoreDefs
theorem settled_fields [BoardIO B] (s u : NodeState (CohExt B))
    (h : Peripherals.settle s true = some u) :
    u.ext.board = s.ext.board ∧ u.gloStaged = s.gloStaged := by
  change settleTimer s true = some u at h
  cases ht : s.ext.deadline with
  | none => simp [settleTimer,ht,Id.run,pure] at h;cases h;exact ⟨rfl,rfl⟩
  | some t =>
    unfold settleTimer at h
    simp only [ht,Id.run] at h
    split at h
    · unfold timerEvent at h
      rw [ht] at h
      split at h
      · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        cases h;exact ⟨rfl,rfl⟩
      · simp only [bind,pure,Option.bind] at h
        split at h
        · cases h; exact ⟨rfl,rfl⟩
        unfold resumeAt at h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        cases h;exact ⟨rfl,rfl⟩
    · cases h;exact ⟨rfl,rfl⟩

theorem terminated [BoardIO B] {s u : NodeState (CohExt B)} {xs}
    (h : runBody s (xs ++ [timerHold]) = some u) : u.gloStaged = none := by
  unfold runBody at h
  rw [List.foldlM_append] at h
  obtain ⟨v,_,h⟩ := Option.bind_eq_some_iff.mp h
  change (stepInstr v timerHold).bind some = some u at h
  obtain ⟨y,h,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  have clear := timerHold_clear h
  unfold stepInstr stepLocal at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨a,b⟩,eq,h⟩ := Option.bind_eq_some_iff.mp h
  rw [issue_timerHold v clear] at eq
  cases eq
  exact (settled_fields _ _ h).2

namespace Call.Gate
open Rwg
inductive Neutral : Instr → Prop
  | pdm : Neutral (.chi pdmAddr 0)
  | tim (n) : Neutral (.chi timAddr n)
  | timer (v) : Neutral (.clo timAddr v .next)
  | fused : Neutral timerHold
  | nop (f) : Neutral (.nop f)
variable {s u : Machine caps}
private theorem silent {i} (n : Neutral i) (h : stepInstr s i = some u) :
    u.ext.board = s.ext.board := by
  have clean : i = timerHold → s.pendingResume = false := fun eq => timerHold_clear (eq ▸ h)
  unfold stepInstr stepLocal at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨a,b⟩,eq,h⟩ := Option.bind_eq_some_iff.mp h
  apply (settled_fields _ _ h).1.trans
  change a.ext.board = _
  cases n with
  | pdm | tim => cases eq;rfl
  | fused => rw [issue_timerHold s (clean rfl)] at eq; cases eq; rfl
  | nop f => cases f <;> cases eq <;> rfl
  | timer =>
    simp +ground [issue,writeCsr,csrClass,commit,Peripherals.kind,Peripherals.put,cohPut] at eq
    simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨_,⟨_,_,rfl⟩,rfl,_⟩ := eq
    rfl


private theorem segment {im : Array Word} {xs : List Instr} {m : Nat}
    (h : EncodedAt im s.pc xs) (quiet : ∀ i ∈ xs, Neutral i)
    (le : m ≤ xs.length) (r : runImage im m s = some u) :
    u.ext.board = s.ext.board := by
  rw [runImage_eq_iter] at r
  induction m generalizing s xs with
  | zero => change some s = _ at r;cases r;rfl
  | succ m ih =>
    cases xs with
    | nil => simp at le
    | cons i xs =>
      have head := h 0 (by simp)
      simp only [Nat.add_zero,List.getElem_cons_zero] at head
      rw [Iter] at r
      obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp r
      simp [fetchStep,head,decode_encode,guard] at hv
      obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp hv
      have ni := quiet i List.mem_cons_self
      have independent : i.pcIndependent := by
        cases ni <;> first | rfl | (rename_i f;cases f <;> rfl)
      have pc := (body_step_pc _ _ _ independent step).1
      apply Eq.trans _ (silent ni step)
      apply ih (s := v) (xs := xs) _ (fun _ a => quiet _ (List.mem_cons_of_mem _ a))
        (Nat.le_of_succ_le_succ le) rest
      intro j hj
      rw [pc,Nat.add_assoc,Nat.add_comm 1 j]
      exact h (j+1) (by simpa)

structure SafeCode (im : Array Word) (entry : Nat) : Prop where
  high : EncodedAt im entry [.chi pdmAddr 0]
  hold : ∃ hi lo, EncodedAt im (entry+2) (timerWords hi lo)
  tail : EncodedAt im (entry+6) (List.replicate 3 (.nop .next))

theorem protection {p : IR.RwgProtection} {im : Array Word} {fn : BitVec 20}
    (installed : Installed caps im fn a b load)
    (code : SafeCode im fn.toNat) (ready : Ready s) (dest : fn.toNat < ichCapacity)
    (cont : s.pc+1 < ichCapacity) (call : im[s.pc]? = some (encode (.clo ptrAddr fn .pause)))
    (initial : p.holds s.ext.board)
    (openOk : p.holds (set s.ext.board a)) (closeOk : p.holds (set s.ext.board b))
    {j} (le : j ≤ 11) (run : runImage im j s = some u) :
    p.holds u.ext.board := by
  obtain ⟨x,y,v,hx,cx,bx,hy,cy,by',hv,bv,ret,xpc,ypc⟩ := installed s ready cont call
  let start := jumpState s fn.toNat
  have jump : runImage im 1 s = some start := fetchOne s start _ call ready.bound
    (call_step s fn ready.toQuiet (by simp [highForPtr,ready.clean]) dest)
  by_cases q : j = 0
  · subst j;change some s = _ at run;cases run;exact initial
  by_cases small : j < 3
  · rw [show j = 1+(j-1) by omega,runImage_add,jump,Option.bind_some] at run
    have eq := segment (s := start) code.high (by simp; exact .pdm) (by simp;omega) run
    rw [eq];exact initial
  rw [show j = 3+(j-3) by omega,runImage_add,hx,Option.bind_some] at run
  by_cases mid : j < 7
  · obtain ⟨hi,lo,d⟩ := code.hold
    rw [← xpc] at d
    have eq := segment d (by simp [timerWords];exact ⟨.tim _,.timer _,.fused⟩)
      (by simp [timerWords];omega) run
    rwa [eq,bx]
  rw [show j-3 = 4+(j-7) by omega,runImage_add,hy,Option.bind_some] at run
  by_cases last : j = 11
  · subst j
    rw [show 11-7 = 4 by rfl,hv] at run
    cases run
    rw [bv,by',bx];exact closeOk
  have tail := code.tail
  rw [← ypc] at tail
  have eq := segment tail (by simp; exact .nop _) (by change j-7 ≤ 3;omega) run
  rw [eq,by',bx];exact closeOk

end Call.Gate
end RTMQ.Lowering
