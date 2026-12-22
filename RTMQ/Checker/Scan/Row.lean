import RTMQ.Checker.Scan.Control
namespace RTMQ.Lowering.Scan
open RTMQ.Spec
variable {d : Data} {p : Nat}

def advance (r : Reg) := fetch r 36 ++ [Instr.alu .add 36 (.reg 36) (.imm 1),.nop .next]

def load (d : Data) (r : Reg) (p : Nat) := (d.put r (d.scratch.getD p 0)).put 36 (BitVec.ofNat 32 (p+1))

theorem get_put (d : Data) (r a : Reg) (w : Word) :
    (d.put r w).get a = if addr r = addr a then w else d.get a := by
  have hr : addr r < 4096 := by have := r.isLt;unfold addr;split <;> omega
  have ha : addr a < 4096 := by have := a.isLt;unfold addr;split <;> omega
  simp [Data.put,Data.get,Vector.set!,Vector.getD,Array.setIfInBounds,Array.getElem_set,hr,ha]

theorem advance_ok (r : Reg) (ok : 2 ≤ r.toNat) (other : addr r ≠ addr 36)
    (ptr : d.get 36 = BitVec.ofNat 32 p) (room : p < 16384) :
    Does (advance r) 13 d (load d r p) := by
  have n : (BitVec.ofNat 32 p).toNat = p := by simp [Nat.mod_eq_of_lt (show p < 2^32 by omega)]
  have a := scratch r 36 ok (by decide) ptr (by omega)
  have b : (d.put r (d.scratch[(BitVec.ofNat 32 p).toNat]'(by omega))).get 36 = BitVec.ofNat 32 p :=
    by simp only [get_put,other,↓reduceIte,ptr]
  have c := a.seq (alu .add 36 36 (.imm 1) (y := 1) (by decide) (by decide) b (by intros;rfl))
  simpa [advance,load,n,Vector.getD,room,aluValue,BitVec.ofNat_add] using c

def pull := advance 32 ++ advance 33 ++ advance 34 ++ advance 35

def row (d : Data) (p : Nat) := load (load (load (load d 32 p) 33 (p+1)) 34 (p+2)) 35 (p+3)
theorem pull_ok (ptr : d.get 36 = BitVec.ofNat 32 p) (room : p+3 < 16384) :
    Does pull 52 d (row d p) := by
  have a := advance_ok 32 (by decide) (by decide) ptr (by omega)
  have b := a.seq (advance_ok 33 (p := p+1) (by decide) (by decide) (by simp [load,get_put]) (by omega))
  have c := b.seq (advance_ok 34 (p := p+2) (by decide) (by decide) (by simp [load,get_put]) (by omega))
  exact c.seq (advance_ok 35 (p := p+3) (by decide) (by decide) (by simp [load,get_put]) (by omega))

def waveform := [Instr.clo rsmAddr 4 .next, .amk ttlAddr (.xp 1 0) (.imm 1) .next,
  timerLoadReg 33,timerHold,.amk ttlAddr (.xp 1 0) (.imm 0) .next] ++
  timerWords 0 248

def pulse (d : Data) (t width : Nat) := edit (edit d t 1 1) (t+width) 1 0

variable {t : Nat} {w : Word}

theorem wave (output : d.board.dio.getD 0 0 &&& 1 = 0)
    (past : ∀ e ∈ d.board.trace.head?, e.cycle < t)
    (timer : d.get 33 = w) (valid : timMinLoad ≤ w.toNat) :
    At waveform t (2+w.toNat+1+249) d (pulse d (t+1) (w.toNat+1)) := by
  have up := (enabled (d := d)).atTime t |>.seq (edge (a := .xp 1 0) (b := .imm 1)
    (v := 1) output (fun e he => Nat.lt_succ_of_lt (past e he)) (by decide) (fun _ => rfl) (fun _ => rfl))
  have hold := up.seq ((dynamic (d := edit d (t+1) 1 1) 33 (by decide) (w := w) timer valid).atTime _)
  have down := hold.seq (edge (m := 1) (v := 0) (a := .xp 1 0) (b := .imm 0)
    output (by simp [edit,Call.Pulse.drive];omega) (by decide) (fun _ => rfl) (fun _ => rfl))
  have endWait := down.seq ((fixed (hi := 0) (lo := 248) (by decide)).atTime _)
  unfold pulse
  rw [show t+1+(w.toNat+1) = t+(2+w.toNat) by omega]
  exact endWait

theorem local_row (ptr : d.get 36 = BitVec.ofNat 32 p) (room : p+3 < 16384)
    (output : d.board.dio.getD 0 0 &&& 1 = 0)
    (past : ∀ e ∈ d.board.trace.head?, e.cycle < t)
    (timer : d.scratch.getD (p+1) 0 = w) (valid : timMinLoad ≤ w.toNat) :
    At (pull ++ waveform) t (52+(2+w.toNat+1+249)) d (pulse (row d p) (t+53) (w.toNat+1)) := by
  apply ((pull_ok ptr room).atTime t).seq
  exact wave output (fun e he => by have := past e he;omega)
    (by simp +ground [row,load,get_put,addr];exact timer) valid

def decrement := [Instr.alu .sub 37 (.reg 37) (.imm 1),.nop .next,
  .glo 2 30,.nop .next,.glo 3 9,.nop .next]
def emit := stage 3 2 ++ stage 2 3 ++ stage 1 34 ++ stage 0 35

def progress (d : Data) (n : Word) := ((d.put 37 n).put 2 30).put 3 9

def logged (d : Data) (t : Nat) (run epoch : Word) :=
  (((d.stage t 3 30).stage (t+2) 2 9).stage (t+4) 1 run).stage (t+6) 0 epoch

theorem report {n run epoch : Word} (remaining : d.get 37 = n)
    (job : d.get 34 = run) (index : d.get 35 = epoch) :
    At (decrement ++ emit) t 14 d (logged (progress d (n-1)) (t+6) run epoch) := by
  have a := alu .sub 37 37 (.imm 1) (y := 1) (by decide) (by decide) remaining (by intros;rfl)
  have b : Does decrement 6 d (progress d (n-1)) :=
    (a.seq (glo 2 30 (by decide))).seq (glo 3 9 (by decide))
  have f : At (stage 3 2) (t+6) 2 (progress d (n-1)) _ := deposit 3 2 (w := 30) (by decide)
    (by simp +ground [progress,get_put,addr])
  have g := f.seq (deposit 2 3 (w := 9) (by decide) (by change (progress d (n-1)).get 3 = 9;simp +ground [progress,get_put,addr]))
  have j := g.seq (deposit 1 34 (w := run) (by decide)
    (by change (progress d (n-1)).get 34 = run;simp +ground [progress,get_put,addr];exact job))
  exact (b.atTime t).seq (j.seq (deposit 0 35 (w := epoch) (by decide)
    (by change (progress d (n-1)).get 35 = epoch;simp +ground [progress,get_put,addr];exact index)))

def poll := [Instr.glo 2 15,.nop .next] ++ fetch 3 2 ++
  [.alu .equ 3 (.reg 3) (.imm 0),.nop .next] ++ [.alu .and_ 37 (.reg 37) (.reg 3),.nop .next] ++
  [.alu .neq 29 (.reg 37) (.imm 0),.nop .next]

def left (n stop : Word) := if stop == 0 then n else 0

def polled (d : Data) (n stop : Word) :=
  ((((d.put 2 15).put 3 stop).put 3 (flag (stop == 0))).put 37 (left n stop)).put 29
    (flag (left n stop != 0))

theorem poll_ok {n stop : Word} (remaining : d.get 37 = n) (host : d.scratch[15] = stop) :
    Does poll 19 d (polled d n stop) := by
  let a := d.put 2 15
  let code := [Instr.glo 2 15,.nop .next] ++ fetch 3 2
  have b : Does code 13 d (a.put 3 stop) := by
    have seek := scratch (d := a) 3 2 (w := 15) (by decide) (by decide)
      (by simp +ground [a,get_put,addr]) (by decide)
    rw [← host];exact (glo 2 15 (by decide)).seq seek
  let c := (a.put 3 stop).put 3 (flag (stop == 0))
  have test : Does (code ++ [.alu .equ 3 (.reg 3) (.imm 0),.nop .next]) 15 d c :=
    b.seq (alu .equ 3 3 (.imm 0) (y := 0) (x := stop) (by decide) (by decide)
      (by simp +ground [get_put,addr]) (by intros;rfl))
  have a37 : c.get 37 = n := by simp +ground [c,a,get_put,addr];exact remaining
  have a3 : c.get 3 = flag (stop == 0) := by simp +ground [c,get_put,addr]
  have val : aluValue .and_ n (flag (stop == 0)) = left n stop := by
    unfold left flag
    split
    · exact BitVec.and_allOnes
    · simp [aluValue]
  have k := test.seq (alu .and_ 37 37 (.reg 3) (y := flag (stop == 0))
    (by decide) (by decide) a37 (by
      intro s h eq
      change readTcs s.toCoreState 3 = _
      rw [h.read (by decide),eq,a3]))
  rw [val] at k
  exact k.seq (alu .neq 29 37 (.imm 0) (x := left n stop) (y := 0) (by decide) (by decide)
    (by simp +ground [get_put,addr]) (by intros;rfl))

end RTMQ.Lowering.Scan
