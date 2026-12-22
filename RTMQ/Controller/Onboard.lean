import RTMQ.Contracts.RegisterWindow
import RTMQ.Machine.SpecLemmas
import RTMQ.Machine.Words

namespace RTMQ.Controller.Onboard
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

/-- One template per installation. The trusted loader assigns an exclusive
    identity to the full artifact. Epoch zero is never a binding. -/
structure Session where
  installation : Word
  generation : Word
  deriving DecidableEq, Repr

structure Ticket where
  version : Word := 2
  run : Word
  session : Session
  epoch : Word
  opcode : Word := 0
  count : Nat
  deriving DecidableEq, Repr

/-- Readback from one participant. Never substitute a command ACK. -/
structure Receipt where
  ticket : Ticket
  serial : Nat
  node : Nat
  ingress : List Word
  slot : List Word
  deriving DecidableEq

structure Request where
  ticket : Ticket
  vectors : List (Nat × List Word × List Word)
  deriving DecidableEq

def Request.expected (q : Request) (serial : Nat) :=
  q.vectors.map fun (i,xs,ys) => (⟨q.ticket,serial,i,xs,ys⟩ : Receipt)

def fresh (key : Session) (last : Nat) (q : Request) : Bool :=
  q.ticket.version == 2 && q.ticket.run != 0 && q.ticket.session == key && q.ticket.opcode == 0 &&
  q.ticket.epoch.toNat == last+1 && 0 < q.ticket.count && q.ticket.count < 2^32 &&
  !q.vectors.isEmpty && (q.vectors.map Prod.fst).Nodup

inductive Phase where
  | idle (last : Nat)
  | loading (q : Request) (serial : Nat)
  | running (q : Request) (serial : Nat)
  | blocked
  deriving DecidableEq

inductive Event where
  | prepare (q : Request)
  | commit (reports : List Receipt)
  | complete (reports : List Receipt) (stop : Bool)
  | abort

/-- Any unexpected event disarms the session. After abort, timeout or
    failed delivery the transport must drain and establish a new session. -/
def step (key : Session) : Phase → Event → Phase
  | .idle last, .prepare q => if fresh key last q then .loading q 0 else .blocked
  | .loading q n, .commit reports =>
    if reports = q.expected n then .running q n else .blocked
  | .running q n, .complete reports stop =>
    if reports = q.expected n then
      if stop || n+1 == q.ticket.count then .idle q.ticket.epoch.toNat else .loading q (n+1)
    else .blocked
  | _, _ => .blocked

theorem exact_commit {key phase e q n} (h : step key phase e = .running q n) :
    phase = .loading q n ∧ e = .commit (q.expected n) := by
  cases phase <;> cases e <;> simp [step] at h <;> split at h <;> simp_all
  split at h <;> contradiction

theorem fresh_prepare {key last q pending n}
    (ok : step key (.idle last) (.prepare q) = .loading pending n) :
    q = pending ∧ n = 0 ∧ q.ticket.session = key ∧ q.ticket.epoch.toNat = last+1 := by
  simp [step] at ok
  split at ok
  · rename_i h
    simp [fresh] at h
    grind
  · contradiction

theorem repeat_snapshot {key q n reports stop next j}
    (ok : step key (.running q n) (.complete reports stop) = .loading next j) :
    next = q ∧ j = n+1 ∧ reports = q.expected n ∧ stop = false := by
  simp [step] at ok
  split at ok <;> try contradiction
  split at ok <;> simp_all

theorem disarmed (key e) : step key .blocked e = .blocked := by cases e <;> rfl

theorem no_wrap (key q) : step key (.idle (2^32-1)) (.prepare q) = .blocked := by
  have h := q.ticket.epoch.isLt
  have bad : q.ticket.epoch.toNat ≠ 2^32-1+1 := by omega
  simp [step,fresh,bad]

def slotBase := 192
def window (i : Nat) := BitVec.ofNat 8 (fixedGprLimit+i)
def bridge (i : Nat) := BitVec.ofNat 8 (2+i)
def liveLimit := RegisterWindow.reservedBase.toNat - 2

def checkWidth (inputs timers : Nat) : Except String Unit := do
  unless inputs ≤ liveLimit && inputs + timers ≤ RegisterWindow.driverWidth do
    throw s!"TCS capacity exceeded ({inputs} inputs, {timers} timers)"

def copy (dst src : Reg) : Instr := .alu .bor dst (.reg src) (.imm 0)

def enter (n : Nat) :=
  [Instr.csr RegisterWindow.savedLink lnkAddr] ++
    (List.range n).map (fun i => copy (bridge i) (window i)) ++
    writeWord stkAddr (BitVec.ofNat 32 slotBase) ++ List.replicate stkReadGap (.nop .next) ++
    (List.range n).map (fun i => copy (window i) (bridge i)) ++ [.nop .next]

def leave := writeWord stkAddr 0 ++ List.replicate stkReadGap (.nop .next)

theorem no_alias {i : Nat} (h : i < liveLimit) :
    2 ≤ (bridge i).toNat ∧ (bridge i).toNat < RegisterWindow.reservedBase.toNat ∧
    (window i).toNat = 32+i ∧ (window i).toNat < slotBase ∧
    slotBase + (window i).toNat < tcsCapacity := by
  change i < 26 at h
  simp [bridge,window,BitVec.toNat_ofNat,fixedGprLimit,RegisterWindow.reservedBase,slotBase,tcsCapacity]
  omega

private theorem slot_index (u : CoreState) (i : Nat) (h : i < RegisterWindow.driverWidth)
    (base : u.stk = BitVec.ofNat 32 slotBase)
    (switched : u.stkReadReadyAt ≤ u.wallClock) :
    tcsIndex u (window i) false = some (slotBase+32+i) := by
  have addr : (window i).toNat = 32+i := (RegisterWindow.slot_bounds h).1
  have fit : slotBase+(32+i) < tcsCapacity := by
    change i < 120 at h
    unfold slotBase tcsCapacity
    omega
  simp [tcsIndex,addr,fixedGprLimit,switched,base,show (BitVec.ofNat 32 slotBase).toNat =
    slotBase from rfl,fit,Nat.add_assoc,guard]
  omega

/-- Readiness at any later use, including after returning from a nested
    call, provided the caller's physical cell and its deadline are preserved. -/
theorem read_slot (u : CoreState) (i : Nat) (h : i < RegisterWindow.driverWidth)
    (base : u.stk = BitVec.ofNat 32 slotBase)
    (switched : u.stkReadReadyAt ≤ u.wallClock)
    (ready : u.tcsReady.getD (slotBase+32+i) 0 ≤ u.wallClock) :
    readTcs u (window i) = some (u.tcsMem.getD (slotBase+32+i) 0) := by
  have addr : (window i).toNat = 32+i := (RegisterWindow.slot_bounds h).1
  have nz : window i ≠ 0#8 := by intro e; rw [e] at addr; change 0 = _ at addr; omega
  have no : window i ≠ 1#8 := by intro e; rw [e] at addr; change 1 = _ at addr; omega
  have idx := slot_index u i h base switched
  simp [readTcs,idx,nz,no,ready,guard]

/-- The supervisor reads through the active STK after all CALLs and
    compares the entire vector, including derived timers. -/
def readyValues (u : CoreState) (n : Nat) : Option (List Word) :=
  (List.range n).mapM fun j => readTcs u (window j)

theorem handoff {u : CoreState} {words : List Word}
    (ok : readyValues u words.length = some words)
    (i : Nat) (h : i < words.length) :
    readTcs u (window i) = some words[i] := by
  have aux (xs : List Nat) (ys : List Word)
      (checked : xs.mapM (fun j => readTcs u (window j)) = some ys)
      (j : Nat) (hj : j < ys.length) : ∃ a, xs[j]? = some a ∧ readTcs u (window a) = some ys[j] := by
    induction xs generalizing ys j with
    | nil => simp at checked; subst ys; contradiction
    | cons a xs ih =>
      rw [List.mapM_cons] at checked
      obtain ⟨w,hw,tail⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨ws,rest,eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      cases j with
      | zero => exact ⟨a,rfl,hw⟩
      | succ j => exact ih ws rest j (by simpa using hj)
  obtain ⟨a,ha,hv⟩ := aux _ _ ok i h
  simp [h] at ha
  subst a
  exact hv

/-- Extend the checked handoff to a later fetch. Prologue and CALLs
    finish before the readback. The timed region owns no slot writes. -/
theorem live_read {u v : CoreState} {words : List Word}
    (checked : readyValues u words.length = some words)
    (i : Nat) (h : i < words.length) (room : words.length ≤ RegisterWindow.driverWidth)
    (base : u.stk = BitVec.ofNat 32 slotBase) (same : v.stk = u.stk)
    (time : u.wallClock ≤ v.wallClock)
    (switch : v.stkReadReadyAt ≤ u.stkReadReadyAt)
    (data : v.tcsMem.getD (slotBase+32+i) 0 = u.tcsMem.getD (slotBase+32+i) 0)
    (deadlines : v.tcsReady.getD (slotBase+32+i) 0 = u.tcsReady.getD (slotBase+32+i) 0) :
    readTcs v (window i) = some words[i] := by
  have ok := handoff checked i h
  have small := Nat.lt_of_lt_of_le h room
  have addr : (window i).toNat = 32+i := (RegisterWindow.slot_bounds small).1
  have ge : ¬ (window i).toNat < fixedGprLimit := by rw [addr]; unfold fixedGprLimit; omega
  have clocks : u.stkReadReadyAt ≤ u.wallClock ∧
      u.tcsReady.getD (slotBase+32+i) 0 ≤ u.wallClock := by
    by_cases slow : u.stkReadReadyAt ≤ u.wallClock
    · refine ⟨slow,?_⟩
      have idx := slot_index u i small base slow
      by_cases late : u.tcsReady.getD (slotBase+32+i) 0 ≤ u.wallClock
      · exact late
      · have nz : window i ≠ 0#8 := by intro z; rw [z] at addr; simp at addr; omega
        have no : window i ≠ 1#8 := by intro z; rw [z] at addr; simp at addr; omega
        simp [readTcs,idx,late,guard,nz,no] at ok; contradiction
    · simp [readTcs,tcsIndex,ge,slow,guard] at ok; contradiction
  rw [read_slot u i small base clocks.1 clocks.2] at ok
  rw [read_slot v i small (same.trans base) (by omega) (by rw [deadlines]; omega),data]
  exact ok

/-- Transport sends an addressed instruction frame in PL0, PL1 order.
    Register 2 assembles GLO, 3 assembles GHI, 4 holds opcode bits. -/
def deposit (dst : Word) (src target : Reg) : List Instr :=
  [.sfs frmAddr (.direct 3)] ++ writeWord frmAddr dst ++
  [.sfs frmAddr (.direct 2)] ++ writeWord frmAddr 0x400000 ++
  [.alu .shl 2 (.reg src) (.imm 12),.alu .shr 3 (.reg src) (.imm 20),
   .alu .shr 2 (.reg 2) (.imm 12)] ++
  loadWord 4 (encode (.glo target 0)) ++ [.nop .next,.alu .bor 2 (.reg 2) (.reg 4)] ++
  loadWord 4 (encode (.ghi target 0)) ++ [.nop .next,.alu .bor 3 (.reg 3) (.reg 4),
   .sfs frmAddr (.direct 1),amkWriteSubfile frmAddr (.reg 2),
   .sfs frmAddr (.direct 0),amkWriteSubfile frmAddr (.reg 3)]

theorem deposit_words (r : Reg) (x : Word) :
    ((x <<< 12) >>> 12 ||| encode (.glo r 0)) = encode (.glo r (x.extractLsb' 0 20)) ∧
    (x >>> 20 ||| encode (.ghi r 0)) = encode (.ghi r (x.extractLsb' 20 12)) := by
  simp only [encode]
  constructor <;> apply BitVec.eq_of_getLsbD_eq_iff.mpr <;> intro i hi <;> simp
  · rw [BitVec.getLsbD_append (x := r ++ 2#4) (y := 0#20), BitVec.getLsbD_append (x := r ++ 2#4) (y := x.extractLsb' 0 20)]
    simp; grind
  · rw [BitVec.getLsbD_append (x := r ++ 320#12) (y := 0#12), BitVec.getLsbD_append (x := r ++ 320#12) (y := x.extractLsb' 20 12)]
    simp; grind

end RTMQ.Controller.Onboard
