import RTMQ.Checker.CsrFrame
import RTMQ.Checker.Scan.Loop
namespace RTMQ.Lowering.Scan
open RTMQ.Spec
variable {s : State} {im : Array Word}

def init (k : Nat) := [Instr.glo 36 200,.nop .next,.glo 37 (BitVec.ofNat 20 (k+1)),.nop .next]

theorem enter (h : Ready s) (ip : s.pc = 200) (k : Nat) (fit : k+1 < 4096)
    (code : Located im 200 (init k)) (out : s.ext.board.dio.getD 0 0 &&& 1 = 0)
    (past : ∀ e ∈ s.ext.board.trace.head?, e.cycle < s.wallClock+4) :
    ∃ u d, runImage im 4 s = some u ∧ Entry u d 200 (s.wallClock+4) k ∧
      d.scratch = s.ext.scratch ∧ history d = history (view s) ∧ Preserved (view s) d := by
  let n := BitVec.ofNat 20 (k+1)
  have e : n.signExtend 32 = BitVec.ofNat 32 (k+1) := by
    have off : n.msb = false := by rw [BitVec.msb_eq_decide];simp [n];omega
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_signExtend,off]
    simp [n];omega
  have action := (glo (d := view s) 36 200 (by decide)).seq (glo 37 n (by decide))
  obtain ⟨u,run,a⟩ := (action.atTime s.wallClock).fetch code (by rfl) (by change 204 < ichCapacity;decide)
    (s := s) ⟨h,ip,rfl,rfl⟩
  refine ⟨u,_,run,⟨a,?_,?_,out,past⟩,rfl,?_,started _ _ _⟩
  · simp +ground [get_put,addr]
  · simp +ground only [get_put,addr,↓reduceIte];exact e
  · rw [hist_put,hist_put]

def loaded (s : State) (rows : Rows) (k : Nat) :=
  ∀ j, j ≤ k → (rows j).valid s.ext.scratch (200+4*j)

structure Valid (s : State) : Prop extends ready : Ready s where
  ip : s.pc = 200
  low : s.ext.board.ttl &&& 1 = 0
  out : s.ext.board.dio.getD 0 0 &&& 1 = 0
  past : ∀ e ∈ s.ext.board.trace.head?, e.cycle < s.wallClock+4

def clean (im : Array Word) (s : State) (n : Nat) :=
  ∀ j < n, ∃ v i, runImage im j s = some v ∧ (im[v.pc]?.bind decode) = some i ∧
    CsrFrame.target i ≠ some faiAddr ∧ CsrFrame.target i ≠ some macAddr ∧
    CsrFrame.target i ≠ some bplAddr

def certified (im : Array Word) (s : State) (rows : Rows) (n : Nat) :=
  let expectedExit := expected rows n (s.wallClock+4) (history (view s))
  ∃ u, runImage im (4+66*n) s = some u ∧ Ready u ∧ u.pc = 271 ∧
    u.wallClock = expectedExit.1 ∧ history (view u) = expectedExit.2 ∧
    u.ext.scratch = s.ext.scratch ∧ (view u).get 36 = BitVec.ofNat 32 (200+4*n) ∧ (view u).get 37 = 0 ∧
    Preserved (view s) (view u) ∧ u.ext.board.ttl = s.ext.board.ttl ∧ clean im s (4+66*n)

theorem launched (h : Valid s) (k : Nat) (fit : k+1 < 4096)
    (code : Located im 200 (init k)) (body : layout im)
    (rows : Rows) (ok : loaded s rows k) :
    certified im s rows (rowsRun s.ext.scratch[15] (k+1)) := by
  obtain ⟨u,d,r,a,mem,frame,outer⟩ := enter h.ready h.ip k fit code h.out h.past
  have slots : Slots rows d 200 k := by unfold Slots;rw [mem];exact ok
  have done := scan a body slots (by omega)
  rw [mem] at done
  obtain ⟨v,e,q,y,endTrace,same,ptr,c,inner⟩ := done
  have clock := y.time
  rw [frame] at clock endTrace
  have whole : runImage im (4+66*rowsRun s.ext.scratch[15] (k+1)) s = some v := by
    rw [runImage_add,r,Option.bind_some];exact q
  refine ⟨v,whole,y.ready,y.ip,clock,
    by rw [y.data];exact endTrace,
    show (view v).scratch = _ by rw [y.data,same,mem],
    by rw [y.data,ptr],by rw [y.data,c],by rw [y.data];exact outer.trans inner,?_,
    fun _ lt => CsrFrame.master whole lt⟩
  change (history (view v)).board.ttl = _
  rw [y.data,endTrace,restores _ _ _ _ h.low]
  rfl

end RTMQ.Lowering.Scan
