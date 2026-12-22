import RTMQ.Checker.Scan.Preservation
namespace RTMQ.Lowering.Scan
open RTMQ.Spec

/-- Source observations, in cycles relative to entry at the first row.
The public input is a duration. The decrement belongs to the timer ABI. -/
structure Slot where
  width : Nat
  job : Word
  epoch : Word

def Slot.valid (a : Slot) (ram : Vector Word 16384) (p : Nat) :=
  12 ≤ a.width ∧ a.width ≤ 10000 ∧ p+3 < 16384 ∧
  ram.getD (p+1) 0 = BitVec.ofNat 32 (a.width-1) ∧ ram.getD (p+2) 0 = a.job ∧
  ram.getD (p+3) 0 = a.epoch

abbrev Rows := Nat → Slot

def expected (rows : Rows) (n : Nat) (t : Nat) (h : History) : Nat × History :=
  match n with
  | 0 => (t,h)
  | k+1 =>
    let a := rows 0
    expected (fun i => rows (i+1)) k (t+a.width+(if k = 0 then 363 else 366))
      (h.event t a.width a.job a.epoch)

theorem restores (rows : Rows) (n t : Nat) (h : History) (low : h.board.ttl &&& 1 = 0) :
    (expected rows n t h).2.board.ttl = h.board.ttl := by
  induction n generalizing rows t h with
  | zero => rfl
  | succ k ih =>
    rw [expected]
    rw [ih,History.restores _ _ _ _ _ low]
    rw [History.restores _ _ _ _ _ low,low]

def rowsRun (stop : Word) (n : Nat) := if stop == 0 then n else 1

variable {im : Array Word} {s : State} {d : Data} {p t k : Nat} {rows : Rows}

structure Entry (s : State) (d : Data) (p t k : Nat) : Prop extends start : AtPc s 204 t d where
  ptr : d.get 36 = BitVec.ofNat 32 p
  count : d.get 37 = BitVec.ofNat 32 (k+1)
  output : d.board.dio.getD 0 0 &&& 1 = 0
  past : ∀ e ∈ d.board.trace.head?, e.cycle < t

def Slots (rows : Rows) (d : Data) (p k : Nat) :=
  ∀ j, j ≤ k → (rows j).valid d.scratch (p+4*j)

theorem sub (k : Nat) :
    BitVec.ofNat 32 (k+1) - 1 = BitVec.ofNat 32 k := by
  rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel ..

theorem iterate (a : Entry s d p t k) (program : layout im) (slots : Slots rows d p k)
    (fit : k+1 < 2^32) :
    let r := rows 0
    let go := k != 0 && d.scratch[15] == 0
    let finish := t+r.width+(if go then 366 else 363)
    ∃ u e, runImage im 66 s = some u ∧
      AtPc u (next go) finish e ∧
      e.get 36 = BitVec.ofNat 32 (p+4) ∧
      e.get 37 = left (BitVec.ofNat 32 k) d.scratch[15] ∧
      e.scratch = d.scratch ∧
      Preserved d e ∧ history e = (history d).event t r.width r.job r.epoch := by
  obtain ⟨lo,hi,room,timer,run,tag⟩ := slots 0 (by omega)
  let w := BitVec.ofNat 32 ((rows 0).width-1)
  have eq : w.toNat = (rows 0).width-1 := by
    simp [w,Nat.mod_eq_of_lt (show (rows 0).width-1 < 2^32 by omega)]
  have valid : timMinLoad ≤ w.toNat := by rw [eq];unfold timMinLoad;omega
  obtain ⟨u,h,start⟩ := iteration program a.start a.ptr room a.output a.past timer valid a.count run tag
  have go : again d (BitVec.ofNat 32 (k+1)) = (k != 0 && d.scratch[15] == 0) := by
    have small : (BitVec.ofNat 32 k).toNat = k :=
      Nat.mod_eq_of_lt (by omega)
    have ne : (BitVec.ofNat 32 k == 0) = (k == 0) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq,beq_iff_eq]
      constructor
      · intro h;rw [← small,h];rfl
      · rintro rfl;rfl
    unfold again left
    rw [sub]
    split <;> simp_all only [bne,Bool.and_true,Bool.and_false,beq_self_eq_true,Bool.not_true]
  obtain ⟨ptr,ct,ram⟩ := progressFrame d p t w (BitVec.ofNat 32 (k+1)) (rows 0).job (rows 0).epoch
  rw [sub] at ct
  refine ⟨u,_,h,?_,ptr,ct,ram,protected_cells _ _ _ _ _ _ _,?_⟩
  · rw [go,eq] at start
    have time (b : Bool) : t+((rows 0).width-1)+347+(if b then 20 else 17) =
        t+(rows 0).width+(if b then 366 else 363) := by split <;> omega
    rw [time] at start
    exact start
  · rw [output,eq,Nat.sub_add_cancel (by omega)]

def completes (im : Array Word) (s : State) (d : Data) (p t n : Nat) (rows : Rows) :=
  let out := expected rows n t (history d)
  ∃ u e, runImage im (66*n) s = some u ∧ AtPc u 271 out.1 e ∧ history e = out.2 ∧
    e.scratch = d.scratch ∧ e.get 36 = BitVec.ofNat 32 (p+4*n) ∧ e.get 37 = 0 ∧ Preserved d e

theorem stopped (a : Entry s d p t k) (program : layout im) (slots : Slots rows d p k)
    (fit : k+1 < 2^32) (finish : k = 0 ∨ d.scratch[15] ≠ 0) :
    completes im s d p t 1 rows := by
  obtain ⟨u,e,h,q,ptr,count,ram,kept,board⟩ := iterate a program slots fit
  have no : (k != 0 && d.scratch[15] == 0) = false := by
    rcases finish with f|f
    · simp [f]
    · rw [show (d.scratch[15] == 0) = false by exact beq_eq_false_iff_ne.mpr f,Bool.and_false]
  rw [no] at q
  refine ⟨u,e,h,q,board,ram,ptr,?_,kept⟩
  rw [count]
  rcases finish with f|f
  · subst k;simp [left]
  · unfold left;rw [show (d.scratch[15] == 0) = false by exact beq_eq_false_iff_ne.mpr f];rfl

theorem loop (a : Entry s d p t k) (program : layout im) (slots : Slots rows d p k)
    (fit : k+1 < 2^32) (run : d.scratch[15] = 0) :
    completes im s d p t (k+1) rows := by
  induction k generalizing s d p t rows with
  | zero => exact stopped a program slots fit (.inl rfl)
  | succ k ih =>
    obtain ⟨u,e,h,q,ptr,count,ram,kept,board⟩ := iterate a program slots fit
    have yes : (k+1 != 0 && d.scratch[15] == 0) = true := by simp [run]
    rw [yes] at q
    let time := t+(rows 0).width+366
    have entry : Entry u e (p+4) time k := by
      refine ⟨q,ptr,by rw [count,run];rfl,?_,?_⟩
      have levels := congrArg History.board board
      simp only [history,History.event] at levels
      · rw [levels];exact a.output
      · have levels := congrArg History.board board
        simp only [history,History.event] at levels
        rw [levels]
        simp [time,Call.Pulse.drive];omega
    have tail : Slots (fun j => rows (j+1)) e (p+4) k := by
      intro j le
      rw [ram,show p+4+4*j = p+4*(j+1) by omega]
      exact slots _ (by omega)
    obtain ⟨z,f,r,endState,seen,same,addr,empty,rest⟩ := ih entry tail (by omega) (by rw [ram,run])
    have exp : expected rows (k+1+1) t (history d) =
        expected (fun j => rows (j+1)) (k+1) time (history e) := by
      rw [board,expected];rfl
    unfold completes
    rw [exp]
    refine ⟨z,f,?_,endState,seen,same.trans ram,?_,empty,kept.trans rest⟩
    · rw [show 66*(k+1+1) = 66+66*(k+1) by omega,runImage_add,h,Option.bind_some];exact r
    · rw [addr,show p+4+4*(k+1) = p+4*(k+1+1) by omega]

/-- The stop flag is the value in the stable input snapshot. This proof
does not assume a host interrupt can be delivered inside the loop. -/
theorem scan (a : Entry s d p t k) (program : layout im) (slots : Slots rows d p k)
    (fit : k+1 < 2^32) :
    completes im s d p t (rowsRun d.scratch[15] (k+1)) rows := by
  unfold rowsRun
  split
  · next ok => exact loop a program slots fit (eq_of_beq ok)
  · next no => exact stopped a program slots fit (.inr (fun e => no (beq_iff_eq.mpr e)))

end RTMQ.Lowering.Scan
