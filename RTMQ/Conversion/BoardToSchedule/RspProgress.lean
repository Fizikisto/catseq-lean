import RTMQ.Conversion.BoardToSchedule.Peripheral
import RTMQ.Conversion.ScheduleToMachine.Literal

namespace RTMQ.Lowering.Rsp
open RTMQ.IR RTMQ.Spec

abbrev Machine := Straight.State RspState

/-- External DSP samples are inputs. The L0 model holds the two local
MUA results when their source is in literal mode. -/
def bus (x : RspState) (t : Nat) (v : Word) : BitVec 20 :=
  let src := v.extractLsb' 20 6
  if src == 0 then v.truncate 20
  else if src == 0x18 || src == 0x19 then
    let lane := x.lanes[src.toNat-0x18]!
    if lane.reg muaAddr >>> 28 == 0 then lane.muaHeld else x.dspInput t src
  else x.dspInput t src

def route (x : RspState) (t : Nat) (l : RspLane) (v : Word) : RspLane :=
  {l with route := v, parallelData := if v >>> 28 == 0 then
    ((bus x t v ^^^ 0x80000) >>> 4).truncate 16 else l.parallelData}

def latch (x : RspState) (t : Nat) (i : Fin 2) (a : ServoAnchor) : RspState :=
  let event : ObsEvent := ⟨t,a.addr,-1,a.value,some i.val⟩
  let lane := x.lanes[i]
  let changed := match a with
    | .route _ => route x t lane a.value
    | _ => {lane with gate := a.value, digitalLatch := false}
  {x with lanes := x.lanes.set! i.val changed, trace := event :: x.trace}

def Free (x : RspState) (t : Nat) := x.trace.head?.map ObsEvent.cycle ≠ some t

theorem route_put (x : RspState) (c : CoreState) (i : Fin 2) (v : Word)
    (sel : bank c rfgInpAddr = i.val) (ok : Free x c.wallClock) :
    BoardIO.put c x rfgInpAddr (-1) (ServoAnchor.route v).value =
      some (latch x c.wallClock i (.route v)) := by
  unfold Free at ok
  change bank c (rspSelector rfgInpAddr) = _ at sel
  have idm : (v &&& rspFieldMask rfgInpAddr) &&& rspFieldMask rfgInpAddr =
      v &&& rspFieldMask rfgInpAddr := by rw [BitVec.and_assoc,BitVec.and_self]

  simp (disch := decide) [BoardIO.put,recordCommit,ok,guard,Option.bind_eq_bind,
    Option.pure_def,latch,ServoAnchor.addr,ServoAnchor.value,rspSubfile]
  erw [sel,idm,Vector.getElem?_eq_getElem i.isLt]
  rw [Option.bind_some]
  rfl

theorem latch_put (x : RspState) (c : CoreState) (i : Fin 2) (a : ServoAnchor)
    (sel : bank c a.addr = i.val) (ok : Free x c.wallClock) :
    BoardIO.put c x a.addr (-1) a.value = some (latch x c.wallClock i a) := by
  cases a with
  | route v => exact route_put x c i v sel ok
  | start | disable | hold =>
    unfold Free at ok
    change bank c (rspSelector dgtCfgAddr) = _ at sel
    simp (disch := decide) [BoardIO.put,recordCommit,ok,guard,Option.bind_eq_bind,
      Option.pure_def,latch,ServoAnchor.addr,ServoAnchor.value,rspSubfile]
    erw [sel,Vector.getElem?_eq_getElem i.isLt,Option.bind_some]
    all_goals rfl

def dac (x : RspState) (t : Nat) (i : Fin 6) (v : BitVec 20) : RspState :=
  let w := v.zeroExtend 32
  let log := (⟨t,dacInpAddr,-1,w,some i.val⟩ : ObsEvent) :: x.trace
  if i.val < 2 then {x with dac := x.dac.set! i.val w, trace := log}
  else {x with dacBias := x.dacBias.set! (i.val-2) w, trace := log}

theorem dac_put (x : RspState) (c : CoreState) (i : Fin 6) (v : BitVec 20)
    (sel : bank c dacInpAddr = i.val) (ok : Free x c.wallClock) :
    BoardIO.put c x dacInpAddr (-1) (v.zeroExtend 32) = some (dac x c.wallClock i v) := by
  unfold Free at ok
  have mask : v.zeroExtend 32 &&& 0xfffff = v.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 20) (by simp; omega)
  simp (disch := decide) [BoardIO.put,recordCommit,ok,guard,Option.bind_eq_bind,
    Option.pure_def,dac]
  erw [sel,mask]
  simp [i.isLt]
  split <;> rfl

def flags (x : RspState) (t : Nat) (adc : Bool) (v : Word) : RspState :=
  if adc then
    let data := v &&& 0xfff00003
    {x with extAdc := data, trace := ⟨t,extAdcAddr,-1,data,none⟩ :: x.trace}
  else
    let data := v &&& 0x3fffffff
    {x with extDds := data &&& ~~~0x808, trace := ⟨t,extDdsAddr,-1,data,none⟩ :: x.trace}

theorem flags_put (x : RspState) (c : CoreState) (adc : Bool) (v : Word)
    (ok : Free x c.wallClock) :
    BoardIO.put c x (if adc then extAdcAddr else extDdsAddr) (-1) v =
      some (flags x c.wallClock adc v) := by
  unfold Free at ok
  cases adc <;> simp (disch := decide) [BoardIO.put,recordCommit,ok,guard,
    Option.bind_eq_bind,Option.pure_def,flags]
  all_goals rfl

/-- The clamped MUA result is a signed, fixed-point quantity. -/
def multiply (l : RspLane) (x : BitVec 20) : BitVec 20 :=
  let gain := l.reg 0x32
  let y := x.toInt * (gain.truncate 16).toInt / (2 ^ (gain.extractLsb' 16 4).toNat)
           + ((l.reg 0x33).truncate 20).toInt
  BitVec.ofInt 20 (max ((l.reg 0x34).truncate 20).toInt (min y ((l.reg 0x35).truncate 20).toInt))

def configure (x : RspState) (t : Nat) (l : RspLane) (reg : DspRegister) (v : Word) : RspLane :=
  let next := {l with regs := l.regs.set! (reg.addr.toNat-0x31) v}
  match reg with
  | .kernel => {l with kernel := l.kernel.push v}
  | .cnvControl => if v.getLsbD 17 then {next with kernel := #[]} else next
  | .preloadLow => {next with preload := (next.reg 0x3e).truncate 8 ++ v}
  | .muaInput => if v >>> 28 == 0 then
      {next with muaHeld := multiply next (bus x t v)} else next
  | _ => next

def setting (x : RspState) (t : Nat) (i : Fin 2) (d : DspSetting) : RspState :=
  let w := d.value &&& rspFieldMask d.reg.addr
  {x with lanes := x.lanes.set! i.val (configure x t x.lanes[i] d.reg w)
          configTrace := ⟨t,d.reg.addr,-1,w,some i.val⟩ :: x.configTrace}

private theorem field_addr (reg : DspRegister) :
    0x31 ≤ reg.addr ∧ reg.addr ≤ 0x3e ∧ rspSubfile reg.addr ∧
    rspSelector (rspSelector reg.addr) = rspSelector reg.addr ∧
    rspSubfile (rspSelector reg.addr) ∧ 0x18 ≤ rspSelector reg.addr := by
  cases reg <;> decide

theorem setting_put (x : RspState) (c : CoreState) (i : Fin 2) (d : DspSetting)
    (sel : bank c (rspSelector d.reg.addr) = i.val) :
    BoardIO.put c x d.reg.addr (-1) d.value = some (setting x c.wallClock i d) := by
  obtain ⟨lo,hi,sub,_⟩ := field_addr d.reg
  have ne (a : CsrAddr) (h : a < 0x31 ∨ a > 0x3e) : (d.reg.addr == a) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    rw [← eq] at h
    exact h.elim (Nat.not_lt_of_ge lo) (Nat.not_lt_of_ge hi)
  simp (disch := decide) [BoardIO.put,ne,sub,guard,Option.bind_eq_bind,
    Option.pure_def,sel,setting]
  rw [Vector.getElem?_eq_getElem i.isLt,Option.bind_some]
  obtain ⟨reg,v⟩ := d
  cases reg <;> rfl

def Selected (s : Machine) (a : CsrAddr) (i : Nat) := bank s.toCoreState a = i

theorem select_ready (s : Machine) (q : Straight.Ready s) (a : CsrAddr) (i : Nat)
    (small : i < 256) (lo : 0x18 ≤ a) (sub : rspSubfile a) (own : rspSelector a = a)
    (room : s.pc+1 < ichCapacity) :
    ∃ u, Straight.Transfer s u [selectBank a i] s.ext.board ∧ Selected u a i ∧
      u.cursor = s.cursor.set! a.toNat (BitVec.ofNat 8 i) := by
  obtain ⟨u,h,c⟩ := Straight.choose s q a (BitVec.ofNat 8 i) lo
    (by simp [BoardIO.kind,sub]) own room
  refine ⟨u,h,?_,c⟩
  simp [Selected,bank,c,Vector.getD,show a.toNat < 256 from a.isLt]
  omega

private theorem small_word {a : CsrAddr} (v : Word) (h : RspOp.compactLiteral a v) :
    0#12 ++ v.truncate 20 = v := by
  exact Straight.narrow_word v (eq_of_beq (Bool.and_eq_true_iff.mp h).2)

theorem compact_ready (s : Machine) (q : Straight.Ready s) (a : CsrAddr) (v : Word)
    (lo : 0x18 ≤ a) (sub : rspSubfile a) (i : Nat) (sel : Selected s (rspSelector a) i)
    {out : RspState}
    (put : ∀ c : CoreState, bank c (rspSelector a) = i →
      c.wallClock = s.wallClock + ((compactWrite a v).length-1) →
      BoardIO.put c s.ext.board a (-1) v = some out)
    (room : s.pc+(compactWrite a v).length < ichCapacity) :
    ∃ u, Straight.Transfer s u (compactWrite a v) out ∧ Selected u (rspSelector a) i := by
  have kind : BoardIO.kind s.ext.board a = some .subfile := by simp [BoardIO.kind,sub]
  have select (c : CoreState) (h : c.cursor = s.cursor) : bank c (rspSelector a) = i := by
    unfold bank
    rw [h]
    exact sel
  have keep (u : Machine) (h : u.cursor = s.cursor) : Selected u (rspSelector a) i := select u.toCoreState h
  unfold compactWrite at *
  by_cases small : RspOp.compactLiteral a v = true <;> simp only [small,↓reduceIte] at put room ⊢
  · obtain ⟨u,h,c⟩ := Straight.narrow s q a (v.truncate 20) lo kind (by decide)
      (out := out) (by simp (disch := decide) [retainedHigh,Peripherals.high,BoardIO.high,Straight.below lo]) (by
        rw [small_word v small]
        intro c eq t
        exact put c (select c eq) t) room
    exact ⟨u,h,keep u c⟩
  · obtain ⟨u,h,c⟩ := Straight.wide s q a v lo kind (by decide) kind
      (fun c eq => put c (select c eq)) room
    exact ⟨u,h,keep u c⟩

theorem latch_ready (s : Machine) (q : Straight.Ready s) (i : Fin 2) (a : ServoAnchor)
    (t : Nat) (time : t = s.wallClock + (compactWrite a.addr a.value).length)
    (ok : Free s.ext.board t)
    (room : s.pc+(1+(compactWrite a.addr a.value).length) < ichCapacity) :
    ∃ u, Straight.Transfer s u (selectBank a.addr i.val :: compactWrite a.addr a.value)
      (latch s.ext.board t i a) := by
  have lo : 0x18 ≤ a.addr := by cases a <;> simp only [ServoAnchor.addr] <;> decide
  have sub : rspSubfile a.addr := by cases a <;> simp only [ServoAnchor.addr] <;> decide
  have own : rspSelector a.addr = a.addr := by cases a <;> rfl
  obtain ⟨v,h,sel,_⟩ := select_ready s q a.addr i.val (by omega) lo sub own (by omega)
  have pc : v.pc = s.pc+1 := h.pc
  have clk : v.wallClock = s.wallClock+1 := h.clock
  have ne : 0 < (compactWrite a.addr a.value).length := by
    unfold compactWrite
    split <;> simp [writeWord]
  obtain ⟨u,k,_⟩ := compact_ready v h.ready a.addr a.value lo sub i.val (by rw [own]; exact sel)
    (out := latch s.ext.board t i a) (by
      intro c chosen clock
      rw [own] at chosen
      have eq : t = c.wallClock := by omega
      rw [h.board,eq]
      rw [eq] at ok
      exact latch_put _ _ _ _ chosen ok) (by omega)
  exact ⟨u,h.append k⟩

/-- Config atoms may be separated by unrelated work. An elided selector
requires the cursor left by the previous atom in the same DSP group. -/
def Owned (s : Machine) (i : Fin 2) (last : Option CsrAddr) :=
  ∀ a, last = some a → Selected s a i.val

theorem setting_ready (s : Machine) (q : Straight.Ready s) (i : Fin 2) (d : DspSetting)
    (last : Option CsrAddr) (prev : Owned s i last) (t : Nat)
    (time : t+1 = s.wallClock + (servoAtoms i last [d]).flatten.length)
    (room : s.pc + (servoAtoms i last [d]).flatten.length < ichCapacity) :
    ∃ u, Straight.Transfer s u (servoAtoms i last [d]).flatten (setting s.ext.board t i d) ∧
      Owned u i (some (rspSelector d.reg.addr)) := by
  obtain ⟨lo,_,sub,own,valid,ge⟩ := field_addr d.reg
  have low : 0x18 ≤ d.reg.addr := Nat.le_trans (by decide) lo
  let a := rspSelector d.reg.addr
  let words := compactWrite d.reg.addr d.value
  have ne : 0 < words.length := by
    unfold words compactWrite
    split <;> simp [writeWord]
  have write (v : Machine) (r : Straight.Ready v) (board : v.ext.board = s.ext.board)
      (selected : Selected v a i.val) (clock : t+1 = v.wallClock + words.length)
      (cap : v.pc + words.length < ichCapacity) :
      ∃ u, Straight.Transfer v u words (setting s.ext.board t i d) ∧ Owned u i (some a) := by
    obtain ⟨u,h,after⟩ := compact_ready v r d.reg.addr d.value low sub i.val selected
      (out := setting s.ext.board t i d) (by
        intro c chosen ct
        change c.wallClock = v.wallClock + (words.length-1) at ct
        rw [board,show t = c.wallClock by omega]
        exact setting_put _ _ _ _ chosen) cap
    exact ⟨u,h,fun _ eq => (Option.some.inj eq) ▸ after⟩
  simp only [servoAtoms,List.flatten_cons,List.flatten_nil,List.append_nil] at time room ⊢
  by_cases eq : last = some a
  · simp only [show last == some (rspSelector d.reg.addr) from beq_iff_eq.mpr eq,↓reduceIte]
      at time room ⊢
    exact write s q rfl (prev _ eq) time room
  · have no : (last == some (rspSelector d.reg.addr)) = false := beq_eq_false_iff_ne.mpr eq
    simp only [no,Bool.false_eq_true,ite_false,List.length_cons] at time room ⊢
    obtain ⟨v,h,sel,_⟩ := select_ready s q a i.val (by omega) ge valid own (by omega)
    have pc : v.pc = s.pc+1 := h.pc
    have clk : v.wallClock = s.wallClock+1 := h.clock
    unfold words at write
    obtain ⟨u,step,after⟩ := write v h.ready h.board sel (by omega) (by omega)
    exact ⟨u,h.append step,after⟩

def configureAll (i : Fin 2) (last : Option CsrAddr) (x : RspState) (t : Nat) :
    List DspSetting → RspState
  | [] => x
  | d::ds =>
    let next := t + (servoAtoms i last [d]).flatten.length
    configureAll i (some (rspSelector d.reg.addr)) (setting x (next-1) i d) next ds

theorem configureAll_trace (i : Fin 2) (last : Option CsrAddr) (x : RspState)
    (t : Nat) (ds : List DspSetting) : (configureAll i last x t ds).trace = x.trace := by
  induction ds generalizing x t last with
  | nil => rfl
  | cons d ds ih => rw [configureAll,ih]; rfl

theorem config_ready (s : Machine) (q : Straight.Ready s) (i : Fin 2) (ds : List DspSetting)
    (last : Option CsrAddr) (prev : Owned s i last)
    (room : s.pc + (servoAtoms i last ds).flatten.length < ichCapacity) :
    ∃ u, Straight.Transfer s u (servoAtoms i last ds).flatten
      (configureAll i last s.ext.board s.wallClock ds) := by
  induction ds generalizing s last with
  | nil =>
    exact ⟨s,⟨rfl,q,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,fun _ _ => ⟨rfl,rfl⟩⟩⟩
  | cons d ds ih =>
    let first := (servoAtoms i last [d]).flatten
    let tail := servoAtoms i (some (rspSelector d.reg.addr)) ds
    have seq : (servoAtoms i last (d::ds)).flatten = first ++ tail.flatten := by
      simp [first,tail,servoAtoms]
    have ne : 0 < first.length := by
      simp [first,servoAtoms,compactWrite]
      split <;> split <;> simp [writeWord]
    rw [seq,List.length_append] at room
    rw [seq,configureAll]
    obtain ⟨v,h,own⟩ := setting_ready s q i d last prev (s.wallClock+first.length-1)
      (by change _ = s.wallClock + first.length; omega)
      (by change s.pc + first.length < _; omega)
    obtain ⟨u,k⟩ := ih v h.ready _ own (by
      rw [h.pc,Nat.add_assoc]
      exact room)
    rw [h.board,h.clock] at k
    exact ⟨u,h.append k⟩

theorem servo_ready (s : Machine) (q : Straight.Ready s) (i : Fin 2) (a : ServoAnchor)
    (ds : List DspSetting) (t : Nat)
    (time : t = s.wallClock + (RspOp.servoPlan i a ds).prepare.length)
    (ok : Free s.ext.board t)
    (room : s.pc + (RspOp.servoPlan i a ds).words.length < ichCapacity) :
    ∃ u, Straight.Transfer s u (RspOp.servoPlan i a ds).words
      (latch (configureAll i none s.ext.board s.wallClock ds) t i a) := by
  have width := congrArg List.length (RspOp.servo_words i a ds)
  rw [PeripheralPlan.words,List.length_append,List.length_singleton,
    List.length_append,List.length_cons] at width
  rw [RspOp.servo_words,List.length_append,List.length_cons] at room
  rw [RspOp.servo_words]
  obtain ⟨v,h⟩ := config_ready s q i ds none (by intro _ eq; contradiction) (by omega)
  have free : Free v.ext.board t := by
    unfold Free
    rw [h.board,configureAll_trace]
    exact ok
  obtain ⟨u,k⟩ := latch_ready v h.ready i a t (by rw [h.clock]; omega) free (by rw [h.pc]; omega)
  rw [h.board] at k
  exact ⟨u,h.append k⟩

theorem dac_ready (s : Machine) (q : Straight.Ready s) (dst : Reg) (i : Fin 6) (v : BitVec 20)
    (ok : Free s.ext.board (s.wallClock+2)) (room : s.pc+3 < ichCapacity) :
    ∃ u, Straight.Transfer s u ((RspOp.dacInp i v).lower dst).words
      (dac s.ext.board (s.wallClock+2) i v) ∧
      u.cursor = s.cursor.set! dacInpAddr.toNat (BitVec.ofNat 8 i.val) := by
  obtain ⟨a,h,sel,chosen⟩ := select_ready s q dacInpAddr i.val (by omega) (by decide) rfl rfl (by omega)
  have pc : a.pc = s.pc+1 := h.pc
  have clk : a.wallClock = s.wallClock+1 := h.clock
  obtain ⟨u,k,keep⟩ := Straight.wide a h.ready dacInpAddr (v.zeroExtend 32) (by decide)
    (k := .subfile) rfl (by decide) rfl (out := dac s.ext.board (s.wallClock+2) i v) (by
      intro c cursor t
      rw [h.board,show s.wallClock+2 = c.wallClock by omega] at *
      exact dac_put _ _ _ _ (by unfold bank; rw [cursor]; exact sel) ok) (by omega)
  exact ⟨u,h.append k,keep.trans chosen⟩

theorem flags_ready (s : Machine) (q : Straight.Ready s) (dst : Reg) (adc : Bool) (v : Word)
    (ok : Free s.ext.board (s.wallClock+1)) (room : s.pc+2 < ichCapacity) :
    ∃ u, Straight.Transfer s u ((RspOp.control adc v).lower dst).words
      (flags s.ext.board (s.wallClock+1) adc v) ∧ u.cursor = s.cursor := by
  let a := if adc then extAdcAddr else extDdsAddr
  obtain ⟨u,h,keep⟩ := Straight.wide s q a v (by cases adc <;> decide)
    (k := .flag) (by cases adc <;> rfl) (by decide) (by cases adc <;> rfl) (out := flags s.ext.board (s.wallClock+1) adc v)
    (by
      intro c _ t
      rw [← t] at ok ⊢
      exact flags_put _ _ _ _ ok) room
  exact ⟨u,by cases adc <;> exact h,keep⟩

end RTMQ.Lowering.Rsp
