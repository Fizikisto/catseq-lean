import RTMQ.Checker.Scan.Timed
namespace RTMQ.Lowering.Scan
open RTMQ.Spec CoreDefs
variable {s : State} {t : Nat} {d : Data} {w : Word}

def outReg (r : Reg) := Instr.amk frmAddr (.reg 1) (.reg r) .next

theorem field_issue (h : Ready s) (r : Reg) (i : Fin 4)
    (read : readTcs s.toCoreState r = some w) (idx : bank s.toCoreState frmAddr = i.val) :
    issue s (outReg r) = some (Barrier.field s i w,false) := by
  have ones : readTcs s.toCoreState 1#8 = some (-1) := h.ones
  change (s.cursor.getD 13 0#8).toNat = i.val at idx
  have full (x : Word) : x &&& 4294967295#32 = x := BitVec.and_allOnes
  simp +ground [outReg,issue,ones,read,writeCsr,csrClass,csrValue,Peripherals.kind,
    Peripherals.get,cohGet,masked,commit,Peripherals.put,cohPut,frmMask,guard,Barrier.field,bank,idx,full,i.isLt]

def stage (i : Fin 4) (r : Reg) :=
  [Instr.sfs frmAddr (.direct (BitVec.ofNat 8 i.val)),outReg r]

def Data.stage (d : Data) (t : Nat) (i : Fin 4) (w : Word) :=
  let mask : Word := if i.val == 3 then 0x01F0FFFF else if i.val == 2 then 0x007FFFFF else -1
  let frm := d.frm.set! i.val (w &&& mask)
  {d with frm, sent := if i.val == 0 then (t+1,frm)::d.sent else d.sent}

theorem deposit (i : Fin 4) (r : Reg) (src : 2 ≤ r.toNat) (eq : d.get r = w) :
    At (stage i r) t 2 d (d.stage t i w) := by
  intro s h start clock room
  subst t
  change s.pc+2 < _ at room
  let n := BitVec.ofNat 8 i.val
  let v := finish s (Barrier.select s frmAddr n) (.sfs frmAddr (.direct n)) false
  obtain ⟨one,q⟩ := h.select frmAddr n (.inr rfl) (by omega)
  change Ready v at q
  have read := q.read src
  rw [show view v = d from start,eq] at read
  have go := field_issue q r i read (by
    simp +ground [v,n,finish,Barrier.select,bank,Vector.getD,Vector.set!,Nat.mod_eq_of_lt (show i.val < 256 by omega)])
  let u := finish v (Barrier.field v i w) (outReg r) false
  refine ⟨u,?_,h.next ⟨⟨⟨rfl,h.aligned,rfl,room⟩,h.idle⟩,h.enabled,
    by simp [u,v,finish,outReg,Barrier.field,Barrier.select,h.clear],rfl⟩ (by change s.wallClock ≤ s.wallClock+2;omega)
    rfl rfl rfl rfl,?_,rfl,rfl⟩
  · change (stepInstr s (.sfs frmAddr (.direct n))).bind _ = _
    rw [one,Option.bind_some]
    change (stepInstr v (outReg r)).bind _ = _
    rw [step_of_issue q.toIssueReady go,settle_idle u h.idle]
    rfl
  · rw [← start];rfl

variable {im : Array Word} {pc : Nat} {xs : List Instr} {dt : Nat} {e : Data}
def Located (im : Array Word) (pc : Nat) (xs : List Instr) :=
  (List.range xs.length).map (fun j => im[pc+j]?) == xs.map (fun i => some (encode i))

theorem encoded (a : Located im pc xs) : EncodedAt im pc xs := by
  intro j h
  have eq := congrArg (fun ys => ys[j]?) (eq_of_beq a)
  simpa [h] using eq

structure AtPc (s : State) (pc t : Nat) (d : Data) : Prop extends ready : Ready s where
  ip : s.pc = pc
  time : s.wallClock = t
  data : view s = d

theorem At.fetch (h : At xs t dt d e) (code : Located im pc xs)
    (fixed : xs.all Instr.pcIndependent) (fit : pc+xs.length < ichCapacity)
    (start : AtPc s pc t d) :
    ∃ u, runImage im xs.length s = some u ∧ AtPc u (pc+xs.length) (t+dt) e := by
  obtain ⟨u,run,q,result,ip,clock⟩ := h _ start.ready start.data start.time (start.ip.symm ▸ fit)
  exact ⟨u,runBody_fetch _ _ _ _ (by rw [start.ip];exact encoded code)
    (List.all_eq_true.mp fixed) (by rw [start.ip];omega) run, q,by rw [ip,start.ip],clock,result⟩

theorem absoluteJump (v : BitVec 20) (fit : v.toNat < ichCapacity)
    (word : im[pc]? = some (encode (.clo ptrAddr v .pause))) (start : AtPc s pc t d) :
    ∃ u, runImage im 1 s = some u ∧ AtPc u v.toNat (t+10) d := by
  have step := call_step s v start.toQuiet (by simp [highForPtr,start.clean]) fit
  have run := fetchOne (im := im) s _ _ (by rw [start.ip];exact word) start.bound step
  exact ⟨_,run,start.ready.next ⟨⟨⟨rfl,start.aligned,rfl,fit⟩,start.idle⟩,
    start.enabled,start.clear,rfl⟩ (Nat.le_add_right _ 10) rfl rfl rfl rfl,rfl,
    congrArg (· + 10) start.time,start.data⟩

def flag (b : Bool) : Word := if b then -1 else 0

theorem splitAt (b : Bool) (val : d.get 29 = flag b)
    (word : im[268]? = some (encode (conditionalWord 29 2))) (start : AtPc s 268 t d) :
    ∃ u, runImage im 1 s = some u ∧ AtPc u (if b then 270 else 269)
      (t + (if b then 10 else 7)) d := by
  have rd := start.read (r := 29) (by decide)
  rw [start.data,val] at rd
  have step := conditional_step s 29 2 (flag b) b 270 start.toIssueReady start.idle
    rd (by cases b <;> decide) (by rw [start.ip];decide) (by decide)
  have run := fetchOne (im := im) s _ _ (by rw [start.ip];exact word) start.bound step
  refine ⟨_,run,start.ready.next ⟨⟨⟨rfl,start.aligned,rfl,?_⟩,start.idle⟩,start.enabled,
    start.clear,rfl⟩ (Nat.le_add_right _ _) rfl rfl rfl rfl,?_,?_,start.data⟩
  · simp [afterBranch,start.ip];split <;> decide
  · simp [afterBranch,start.ip]
  · simp [afterBranch,start.time]

end RTMQ.Lowering.Scan
