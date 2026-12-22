import RTMQ.Checker.Scan.Row
namespace RTMQ.Lowering.Scan
open RTMQ.Spec
variable {im : Array Word} {d : Data} {s : State} {p t : Nat} {w n job epoch : Word}

def layout (im : Array Word) :=
  Located im 204 (pull ++ waveform) &&
  im[240]? == some (encode (.clo ptrAddr 241 .pause)) && Located im 241 (decrement ++ emit ++ poll) &&
  im[268]? == some (encode (conditionalWord 29 2)) &&
  im[269]? == some (encode (.clo ptrAddr 271 .pause)) &&
  im[270]? == some (encode (.clo ptrAddr 204 .pause))

def active (d : Data) (p t : Nat) (w : Word) :=
  pulse (row d p) (t+53) (w.toNat+1)

def recorded (d : Data) (t : Nat) (n job epoch : Word) :=
  logged (progress d (n-1)) (t+6) job epoch

def post (d : Data) (p t : Nat) (w n job epoch : Word) :=
  polled (recorded (active d p t w) (t+(52+(2+w.toNat+1+249))+10) n job epoch) (n-1) d.scratch[15]

theorem pulse_get (d : Data) (r : Reg) (t n : Nat) : (pulse d t n).get r = d.get r := rfl
theorem log_get (d : Data) (r : Reg) (t : Nat) : (logged d t job epoch).get r = d.get r := rfl
theorem load_data (d : Data) (r : Reg) (v : Word) : (d.put r v).scratch = d.scratch := rfl
theorem active_get (d : Data) (p t : Nat) (w : Word) (r : Reg) :
    (active d p t w).get r = (row d p).get r := pulse_get _ _ _ _

theorem summary (d : Data) (p t : Nat) (w : Word) :
    (active d p t w).get 37 = d.get 37 ∧
    (active d p t w).get 34 = d.scratch.getD (p+2) 0 ∧
    (active d p t w).get 35 = d.scratch.getD (p+3) 0 ∧
    (active d p t w).get 36 = BitVec.ofNat 32 (p+4) := by
  simp +ground [active_get,get_put,addr,row,load,load_data]

theorem log_data (d : Data) (t : Nat) (n job epoch : Word) :
    (recorded d t n job epoch).scratch = d.scratch := rfl
theorem same_data (d : Data) (t : Nat) (n : Nat) :
    (pulse d t n).scratch = d.scratch := rfl
theorem active_data (d : Data) (p t : Nat) (w : Word) :
    (active d p t w).scratch = d.scratch := by
  simp only [active,load_data,same_data,row,load]

theorem body (code : layout im) (a : AtPc s 204 t d)
    (ptr : d.get 36 = BitVec.ofNat 32 p) (room : p+3 < 16384)
    (output : d.board.dio.getD 0 0 &&& 1 = 0)
    (past : ∀ e ∈ d.board.trace.head?, e.cycle < t)
    (timer : d.scratch.getD (p+1) 0 = w) (valid : timMinLoad ≤ w.toNat)
    (count : d.get 37 = n) (run : d.scratch.getD (p+2) 0 = job)
    (tag : d.scratch.getD (p+3) 0 = epoch) :
    ∃ u, runImage im 64 s = some u ∧ AtPc u 268 (t+w.toNat+347) (post d p t w n job epoch) := by
  simp only [layout,Bool.and_eq_true,beq_iff_eq] at code
  obtain ⟨⟨⟨⟨⟨localCode,toNext⟩,reportCode⟩,_⟩,_⟩,_⟩ := code
  obtain ⟨u,f,h⟩ := (local_row ptr room output past timer valid).fetch localCode
    (by decide) (by decide) a
  obtain ⟨v,g,q⟩ := absoluteJump (pc := 240) 241 (by decide) toNext h
  let z := active d p t w
  let t' := t+(52+(2+w.toNat+1+249))+10
  obtain ⟨c,j,k,_⟩ := summary d p t w
  rw [count] at c
  rw [run] at j
  rw [tag] at k
  have e : (recorded z t' n job epoch).get 37 = n-1 := by
    unfold recorded
    rw [log_get]
    simp +ground [progress,get_put,addr]
  have host : (recorded z t' n job epoch).scratch[15] = d.scratch[15] := by
    simp only [log_data,z,active_data]
  have last := (report (t := t') c j k).seq ((poll_ok (stop := d.scratch[15]) e host).atTime _)
  obtain ⟨x,l,r⟩ := last.fetch reportCode (by decide) (by decide) q
  refine ⟨x,?_,?_⟩
  · change runImage im 36 s = some u at f
    rw [show 64 = 36+1+27 from rfl,runImage_add,runImage_add _ 36 1,f,Option.bind_some,g,Option.bind_some]
    exact l
  · rw [show t+w.toNat+347 = t'+(14+19) by unfold t';omega];exact r

def next (b : Bool) := if b then 204 else 271
theorem branch (code : layout im) (a : AtPc s 268 t d) (b : Bool) (v : d.get 29 = flag b) :
    ∃ u, runImage im 2 s = some u ∧
      AtPc u (next b) (t + (if b then 20 else 17)) d := by
  simp only [layout,Bool.and_eq_true,beq_iff_eq] at code
  obtain ⟨⟨⟨_,c⟩,le⟩,again⟩ := code
  obtain ⟨u,run,q⟩ := splitAt b v c a
  cases b
  · obtain ⟨x,h,r⟩ := absoluteJump (pc := 269) 271 (by decide) le q
    exact ⟨x,by rw [show 2 = 1+1 from rfl,runImage_add,run];exact h,r⟩
  · obtain ⟨x,h,r⟩ := absoluteJump (pc := 270) 204 (by decide) again q
    exact ⟨x,by rw [show 2 = 1+1 from rfl,runImage_add,run];exact h,r⟩

def again (d : Data) (n : Word) := left (n-1) d.scratch[15] != 0

def result (d : Data) (p t : Nat) (w n job epoch : Word) :=
  post d p t w n job epoch

theorem iteration (code : layout im) (a : AtPc s 204 t d)
    (ptr : d.get 36 = BitVec.ofNat 32 p) (room : p+3 < 16384)
    (output : d.board.dio.getD 0 0 &&& 1 = 0)
    (past : ∀ e ∈ d.board.trace.head?, e.cycle < t)
    (timer : d.scratch.getD (p+1) 0 = w) (valid : timMinLoad ≤ w.toNat)
    (count : d.get 37 = n) (run : d.scratch.getD (p+2) 0 = job)
    (tag : d.scratch.getD (p+3) 0 = epoch) :
    ∃ u, runImage im 66 s = some u ∧ AtPc u (next (again d n))
      (t+w.toNat+347+(if again d n then 20 else 17)) (result d p t w n job epoch) := by
  obtain ⟨u,f,q⟩ := body code a ptr room output past timer valid count run tag
  have v : (post d p t w n job epoch).get 29 = flag (again d n) := by
    unfold post polled
    rw [get_put];simp [again]
  obtain ⟨z,g,h⟩ := branch code q _ v
  exact ⟨z,by rw [show 66 = 64+2 from rfl,runImage_add,f];exact g,h⟩

end RTMQ.Lowering.Scan
