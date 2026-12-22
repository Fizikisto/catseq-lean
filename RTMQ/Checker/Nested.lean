import RTMQ.Checker.WindowCall
import RTMQ.Checker.Pulse

namespace RTMQ.Lowering.Call.Flag
open RTMQ.Spec RTMQ.IR CoreDefs Preparation Straight
variable {s u v : Master.State} {im : Array Word}
    {w : Nat → Prop} {m x : Word}

/-- The selected mask may be immediate or staged in the ABI scratch register.
Its preparation certifies the operand at issue and contributes its exact length. -/
structure Operand (k : BitVec 8) where
  code : List Instr
  bits : AmkMask
  correct : ∀ s : Master.State, Quiet s → s.pc + code.length < ichCapacity →
    ∃ t, Exec s t code (· = 18) ∧ maskValue t bits = some (k.signExtend 32)

def prepare (m : Word) (code : List Instr) : List Instr :=
  [.alu .neq 33 (.reg 2) (.imm 0),.nop .next,
   .alu .and_ 34 (.reg 33) (.imm (m.truncate 8)),.nop .next] ++
  code

def value (m x : Word) : Word := if x = 0 then 0 else m

theorem normalized (x : Word) (k : BitVec 8) :
    aluValue .and_ (aluValue .neq x 0) (k.signExtend 32) = value (k.signExtend 32) x := by
  by_cases h : x = 0#32 <;> simp [aluValue,value,h]
  exact BitVec.allOnes_and

theorem window {s : CoreState} {r : Reg} (lo : 32 ≤ r.toNat) {write : Bool}
    (ready : (if write then s.stkWriteReadyAt else s.stkReadReadyAt) ≤ s.wallClock)
    (room : s.stk.toNat+r.toNat < 4096) :
    tcsIndex s r write = some (s.stk.toNat+r.toNat) := by
  simp [tcsIndex,fixedGprLimit,Nat.not_lt.mpr lo,ready,room,tcsCapacity,guard]

theorem prepared {k : BitVec 8} (op : Operand k) (h : Quiet s) (fit : s.pc+4+op.code.length < ichCapacity)
    (space : s.stk.toNat+34 < 4096)
    (rd : s.stkReadReadyAt ≤ s.wallClock) (wr : s.stkWriteReadyAt ≤ s.wallClock)
    (arg : Cell s.toCoreState 2 x s.wallClock)
    (one : w (s.stk.toNat+33)) (two : w (s.stk.toNat+34)) (temp : w 18) :
    let m := k.signExtend 32
    ∃ u, Exec s u (prepare m op.code) w ∧ maskValue u op.bits = some m ∧
      Cell u.toCoreState (s.stk.toNat+34) (value m x) u.wallClock := by
  let a := stored s (s.stk.toNat+33) (aluValue .neq x 0)
  have left := arg.fixed (r := 2) (by decide) (by decide)
  have step : Exec s a [.alu .neq 33 (.reg 2) (.imm 0)] w :=
    Exec.alu h (by omega) _ _ _ left (l := x) (r := 0) rfl (by decide)
      (window (by decide) wr (by change s.stk.toNat+33 < 4096;omega)) one
  let b := afterNop a
  have wait1 := Exec.nop (w := w) step.ready (by change s.pc+2 < _;omega)
  have flag : Cell b.toCoreState (s.stk.toNat+33) (aluValue .neq x 0) b.wallClock :=
    stored_cell (s := s) (by omega)
  let m := k.signExtend 32
  let c := stored b (s.stk.toNat+34) (value m x)
  have norm : Exec b c [.alu .and_ 34 (.reg 33) (.imm k)] w := by
    unfold c m
    rw [← normalized]
    exact Exec.alu wait1.ready (by change s.pc+3 < _;omega) _ _ _ (r := k.signExtend 32)
      (flag.read (r := 33) (by decide)
        (window (by decide) (by change s.stkReadReadyAt ≤ s.wallClock+2;omega)
          (by change s.stk.toNat+33 < 4096;omega))) rfl (by decide)
      (window (by decide) (by change s.stkWriteReadyAt ≤ s.wallClock+2;omega) space) two
  let d := afterNop c
  have wait2 := Exec.nop (w := w) norm.ready (by change s.pc+4 < _;omega)
  obtain ⟨u,load,mask⟩ := op.correct d wait2.ready fit
  refine ⟨u,?_,mask,?_⟩
  · have eq : m.truncate 8 = k := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [m,BitVec.truncate,BitVec.getLsbD_setWidth,BitVec.getLsbD_signExtend]
      simp [hi,show i < 32 by omega]
    rw [prepare,eq]
    exact ((((step.append wait1).append norm).append wait2).append (load.widen (by rintro _ rfl;exact temp)))
  · have cell : Cell d.toCoreState (s.stk.toNat+34) (value m x) d.wallClock :=
      stored_cell (s := b) space
    exact load.preserve cell (by omega) (by rw [load.clock];omega)

def commit (bits : AmkMask) := Instr.amk ttlAddr bits (.reg 34) .next

def record (b : MasterState) (t : Nat) (m x : Word) : MasterState :=
  let level := masked b.ttl m (value m x)
  {b with ttl := level,trace := ⟨t,ttlAddr,m,level,none⟩ :: b.trace}

theorem drive {k : BitVec 8} (op : Operand k) (input : Pulse.Input (k.signExtend 32) s)
    (ne : k.signExtend 32 ≠ 0)
    (fit : s.pc+(4+op.code.length+1) < ichCapacity) (space : s.stk.toNat+34 < 4096)
    (rd : s.stkReadReadyAt ≤ s.wallClock) (wr : s.stkWriteReadyAt ≤ s.wallClock)
    (arg : Cell s.toCoreState 2 x s.wallClock)
    (one : w (s.stk.toNat+33)) (two : w (s.stk.toNat+34)) (temp : w 18)
    (prep : EncodedAt im s.pc (prepare (k.signExtend 32) op.code))
    (fire : im[s.pc+(4+op.code.length)]? = some (encode (commit op.bits))) :
    ∃ v, Path im s v (4+op.code.length+1) w ∧ v.pc = s.pc+(4+op.code.length+1) ∧ v.stk = s.stk ∧
      v.stkReadReadyAt ≤ v.wallClock ∧
      v.ext.board = record s.ext.board (s.wallClock+(4+op.code.length)) (k.signExtend 32) x := by
  obtain ⟨u,d,mask,src⟩ := prepared op input.core.toQuiet (by omega) space rd wr arg one two temp
  have path := Path.exec input.core d prep
  have time : u.wallClock = s.wallClock+(4+op.code.length) := by simpa [prepare,Nat.add_comm 4] using d.clock
  have loc : u.pc = s.pc+(4+op.code.length) := by simpa [prepare,Nat.add_comm 4] using d.pc
  have idx : tcsIndex u.toCoreState 34 false = some (s.stk.toNat+34) := by
    rw [← d.stack]
    exact window (by decide) (by change u.stkReadReadyAt ≤ _;rw [d.read,time];omega)
      (by change u.stk.toNat+34 < _;rw [d.stack];exact space)
  obtain ⟨v,act,bd⟩ := Body.edge (a := op.bits) (b := .reg 34) (value := value (k.signExtend 32) x)
    path.next (by rw [d.ext];exact input.direction)
    (by rw [d.ext,time];exact fun e h => Nat.lt_of_lt_of_le (input.past e h) (Nat.le_add_right ..))
    (by omega) ne mask (src.read (by decide) idx)
  have done : Path im u v 1 w := act.path
    (by intro j hj;obtain rfl : j = 0 := by simp at hj;omega
        rw [loc];exact fire) (by intro i hi;cases List.mem_singleton.mp hi;rfl)
  refine ⟨v,by simpa [prepare,Nat.add_comm 4] using path.thenDo done,by rw [act.pc,loc];simp [Nat.add_assoc],act.held.stack.trans d.stack,?_,?_⟩
  · rw [act.held.read,d.read,act.clock,time];omega
  · rw [bd,Master.write,d.ext,time];rfl

/-- Child and continuation may be placed independently. The child contract
is the only child input needed by callers of the nested provider. -/
structure Layout (im : Array Word) (outer child cont : BitVec 20) (f k : BitVec 8) (op : Operand k) : Prop where
  setup : EncodedAt im outer.toNat (setupCode f)
  call : im[outer.toNat+5]? = some (encode (.clo ptrAddr child .pause))
  jump : im[outer.toNat+6]? = some (encode (.clo ptrAddr cont .pause))
  prep : EncodedAt im cont.toNat (prepare (k.signExtend 32) op.code)
  write : im[cont.toNat+(4+op.code.length)]? = some (encode (commit op.bits))
  idle : EncodedAt im (cont.toNat+(4+op.code.length+1)) [.nop .next,.nop .next,.nop .next]
  finish : EncodedAt im (cont.toNat+(4+op.code.length+1)+3) (epilogWords f)
  routine : outer.toNat+6 < ichCapacity
  post : cont.toNat+(4+op.code.length+1)+5 < ichCapacity

variable {outer child cont : BitVec 20} {f k : BitVec 8} {op : Operand k}

/-- The child owns its return and ABI scratch plus private window space.
The kernel, caller frame and saved link are outside this set. -/
def scratch (base i : Nat) : Prop := (2 ≤ i ∧ i < 28) ∨ base+32 < i

def clobbers (base i : Nat) : Prop := i = base+32 ∨ scratch base i

/-- Pure here refers to board effects. This ABI allows computations and
nested calls, with their own timing and scratch. OPL is outside this
interface. The wrapper never consumes an OPL pipeline result. -/
def Pure (im : Array Word) (fn : BitVec 20) (d need : Nat) (spec : Word → Word) :=
  ∀ a : Master.State, ∀ x, Ready a → a.pc+1 < ichCapacity → a.stk.toNat+need < tcsCapacity →
    a.stkReadReadyAt ≤ a.wallClock → a.stkWriteReadyAt ≤ a.wallClock →
    Cell a.toCoreState 2 x a.wallClock →
    im[a.pc]? = some (encode (.clo ptrAddr fn .pause)) →
    ∃ b, Path im a b d (scratch a.stk.toNat) ∧ b.pc = a.pc+1 ∧ b.stk = a.stk ∧
      b.stkReadReadyAt ≤ b.wallClock ∧ b.stkWriteReadyAt ≤ b.wallClock ∧
      Cell b.toCoreState 2 (spec x) b.wallClock ∧ b.ext.board = a.ext.board

theorem pure_of_return {d : Nat} (contract : ∀ a : Master.State, Ready a →
    a.pc+1 < ichCapacity → im[a.pc]? = some (encode (.clo ptrAddr child .pause)) →
    ∃ b, Return im a b d ∧ b.ext.board = a.ext.board) :
    Pure im child d 0 id := by
  intro a x h pc _ r w cell word
  obtain ⟨b,ret,board⟩ := contract a h pc word
  refine ⟨b,ret.path,ret.resume,ret.frame.stack,?_,?_,?_,board⟩
  · rw [ret.frame.read,ret.clock];omega
  · rw [ret.frame.write,ret.clock];omega
  · unfold Cell
    rw [ret.frame.values,ret.frame.ready,ret.clock]
    exact ⟨cell.1,Nat.le_trans cell.2 (by omega)⟩

/-- An alternative leaf overwrites the return value, leaving the
return register ready by the end of RET. -/
theorem constant_leaf {v : Word}
    (room : child.toNat+2 < ichCapacity)
    (load : EncodedAt im child.toNat (loadWord 2 v))
    (ret : im[child.toNat+2]? = some (encode (.amk ptrAddr (.xp 2 0) (.csr lnkAddr) .pause))) :
    Pure im child 22 0 (fun _ => v) := by
  intro a x h pc _ rd wr _ word
  let b := jumpState a child.toNat
  let u := loaded b 2 v
  let last := jumpState u u.lnk.toNat
  let w := scratch a.stk.toNat
  have first := Path.jump (w := w) h (by omega : child.toNat < ichCapacity) word
  have mid : Path im b u 2 w :=
    Path.exec first.next (Exec.load first.next.toQuiet 2 v (by decide) (by decide)
      room (.inl ⟨by decide,by decide⟩)) load
  have back : u.lnk.toNat = a.pc+1 := by
    change (BitVec.ofNat 32 (a.pc+1)).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    unfold ichCapacity at pc;omega
  have bound : u.lnk.toNat < ichCapacity := back.symm ▸ pc
  have step := ret_link_step u mid.next.toQuiet mid.next.link bound
  have jump : Path im u last 10 w :=
    ⟨⟨1,fetchOne u last _ ret mid.next.bound step⟩,mid.next.jump bound,rfl,fun _ _ => ⟨rfl,rfl⟩,
      rfl,rfl,(Deadlines.jump u u.lnk.toNat).later (Nat.le_add_right ..)⟩
  have path := (first.thenDo mid).thenDo jump
  have live := loaded_cell (s := b) (r := 2) (v := v)
  refine ⟨last,path,back,rfl,?_,?_,?_,rfl⟩
  · rw [path.clock];exact Nat.le_trans rd (by omega)
  · rw [path.clock];exact Nat.le_trans wr (by omega)
  · refine ⟨live.1,?_⟩
    rw [path.clock]
    exact Nat.le_trans live.2 (by change a.wallClock+10+3 ≤ _;omega)

variable {spec : Word → Word} {d need : Nat}

theorem next {x : Word} (layout : Layout im outer child cont f k op)
    (contract : Pure im child d need spec) (small : f.toNat ≤ 127)
    (space : s.stk.toNat+f.toNat+max 34 need < 4096)
    (arg : Cell s.toCoreState 2 x (s.wallClock+10))
    (h : Ready s) (call : im[s.pc]? = some (encode (.clo ptrAddr outer .pause))) :
    let base := s.stk.toNat+f.toNat
    ∃ u, Path im s u (15+d+10) (clobbers base) ∧ u.pc = cont.toNat ∧
      u.stk = s.stk + f.signExtend 32 ∧ u.stk.toNat = base ∧
      u.stkReadReadyAt ≤ u.wallClock ∧ u.stkWriteReadyAt ≤ u.wallClock ∧
      Cell u.toCoreState 2 (spec x) u.wallClock ∧
      Cell u.toCoreState (base+32) (BitVec.ofNat 32 (s.pc+1)) u.wallClock ∧
      u.ext.board = s.ext.board := by
  let base := s.stk.toNat+f.toNat
  have fit := layout.routine
  have first := Path.jump (w := (· = base+32)) h (by omega : outer.toNat < ichCapacity) call
  obtain ⟨a,setup,entry⟩ := Path.enter (w := (· = base+32)) first.next (f := f)
    (by change outer.toNat+5 < _;omega) small
    (by change s.stk.toNat+f.toNat+32 < _;omega)
    (by rfl) layout.setup
  have pc : a.pc = outer.toNat+5 := entry.pc
  have before := first.thenDo setup
  have param : Cell a.toCoreState 2 x a.wallClock := by
    have eq := before.keep 2 (by omega)
    exact ⟨eq.1.trans arg.1,by rw [eq.2,before.clock];exact Nat.le_trans arg.2 (by omega)⟩
  obtain ⟨b,body,back,stk,rd,wr,out,board⟩ := contract a x setup.next (by omega)
    (by rw [entry.index];change s.stk.toNat+f.toNat+need < 4096;omega) entry.reading entry.writing param (by rw [pc];exact layout.call)
  have contOk := layout.post
  have jump := Path.jump (w := clobbers base) body.next (by omega : cont.toNat < ichCapacity)
    (by rw [back,pc];exact layout.jump : im[b.pc]? = _)
  let u := jumpState b cont.toNat
  have same : a.stk.toNat = base := entry.index
  have sub : Path im a b d (clobbers base) :=
    {body with keep := fun i no => body.keep i (by rw [same];exact fun e => no (.inr e))}
  have front : Path im s a 15 (clobbers base) :=
    {before with keep := fun i no => before.keep i (fun e => no (.inl e))}
  have all := (front.thenDo sub).thenDo jump
  have idx : u.stk.toNat = base := congrArg BitVec.toNat stk |>.trans entry.index
  refine ⟨u,all,rfl,stk.trans entry.stack,idx,?_,?_,?_,?_,board.trans entry.board⟩
  · exact Nat.le_trans rd (Nat.le_add_right ..)
  · exact Nat.le_trans wr (Nat.le_add_right ..)
  · exact ⟨out.1,Nat.le_trans out.2 (Nat.le_add_right ..)⟩
  have saved := entry.saved
  rw [same] at saved
  have keep := body.keep (base+32) (by rw [same];unfold scratch;omega)
  change Cell b.toCoreState _ _ (b.wallClock+10)
  unfold Cell
  rw [keep.1,keep.2,body.clock]
  exact ⟨saved.1,Nat.le_trans saved.2 (by omega)⟩

theorem padding (h : Ready s) (cap : s.pc+3 < ichCapacity)
    (words : EncodedAt im s.pc [.nop .next,.nop .next,.nop .next]) :
    ∃ v, Path im s v 3 w ∧ v.pc = s.pc+3 ∧ v.stk = s.stk ∧ v.ext = s.ext ∧
      v.stkReadReadyAt = s.stkReadReadyAt ∧ v.tcsMem = s.tcsMem ∧ v.tcsReady = s.tcsReady := by
  have d := Exec.nop (w := w) h.toQuiet (by omega)
  have g := Exec.nop (w := w) d.ready (by change s.pc+2 < _;omega)
  have t := Exec.nop (w := w) g.ready cap
  exact ⟨_,Path.exec h ((d.append g).append t) words,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Public return contract for the nested bit-to-Master service. Both the
wrapper frame and ABI scratch locations are included in the clobber set. -/
structure Result (im : Array Word) (s v : Master.State) (width shift d extra : Nat) (m x : Word) : Prop where
  path : Path im s v (15+d+10+(4+extra+1)+3+12) (clobbers (s.stk.toNat+shift))
  output : v.ext.board = record s.ext.board (s.wallClock+(29+d+extra)) m x
  pc : v.pc = s.pc+1
  clean : v.gloStaged = none
  stack : v.stk = s.stk
  canRead : v.stkReadReadyAt ≤ v.wallClock
  canWrite : v.stkWriteReadyAt ≤ v.wallClock
  kernel : kernelValues v = kernelValues s
  caller : CallerFrame s.stk.toNat width s v
  ready : Deadlines s v v.wallClock

theorem nested {width} (layout : Layout im outer child cont f k op)
    (contract : Pure im child d need spec)
    (apart : width ≤ f.toNat) (small : f.toNat ≤ 127)
    (space : s.stk.toNat+f.toNat+max 34 need < 4096) (ok : k.signExtend 32 ≠ 0)
    (arg : Cell s.toCoreState 2 x (s.wallClock+10))
    (h : Pulse.Input (k.signExtend 32) s) (ret : s.pc+1 < ichCapacity)
    (call : im[s.pc]? = some (encode (.clo ptrAddr outer .pause))) :
    ∃ v, Result im s v width f.toNat d op.code.length (k.signExtend 32) (spec x) := by
  obtain ⟨a,start,pos,stk,idx,read,write,cell,saved,board⟩ := next layout contract small space arg h.core call
  have input : Pulse.Input (k.signExtend 32) a :=
    ⟨start.next,by rw [board];exact h.direction,by
      rw [board,start.clock]
      exact fun e he => Nat.lt_of_lt_of_le (h.past e he) (Nat.le_add_right ..)⟩
  let base := s.stk.toNat+f.toNat
  let w := clobbers base
  have cap := layout.post
  let tmp := fun i => w i ∧ i ≠ base+32
  have edge := drive (w := tmp) op input ok (by omega) (by omega) read write cell
    (by unfold tmp w clobbers scratch base;omega) (by unfold tmp w clobbers scratch base;omega)
    (by unfold tmp w clobbers scratch;omega) (by rw [pos];exact layout.prep)
    (by rw [pos];exact layout.write)
  obtain ⟨b,act,pc,same,rd,out⟩ := edge
  obtain ⟨c,idle,tgt,stack,ext,r,mem,raw⟩ := padding (w := w) act.next
    (by omega) (by rw [pc,pos];exact layout.idle)
  have eq : c.stk.toNat = base := by rw [stack,same];exact idx
  have addr : (BitVec.ofNat 32 (s.pc+1)).toNat = s.pc+1 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt];unfold ichCapacity at ret;omega
  have link : Cell c.toCoreState (c.stk.toNat+32) (BitVec.ofNat 32 (s.pc+1)) c.wallClock := by
    unfold Cell
    rw [eq,mem,raw]
    have keep := act.keep (base+32) (by simp [tmp])
    rw [keep.1,keep.2,idle.clock,act.clock]
    exact ⟨saved.1,Nat.le_trans saved.2 (by omega)⟩
  obtain ⟨v,last,back,rest,readable,writable,state,clean,deadline⟩ := Path.leave
    idle.next (by omega) small (stack.trans (same.trans stk))
    (by rw [eq];unfold base;omega) (by rw [r,idle.clock];omega) link
    (by unfold w clobbers scratch;omega : w 5) (by rw [addr];exact ret)
    (by rw [tgt,pc,pos];exact layout.finish)
  have act' : Path im a b (4+op.code.length+1) w := { act with
    keep := fun i no => act.keep i (fun h => no h.1) }
  have front := (start.thenDo act').thenDo idle
  have path := front.thenDo last
  have frame := path.keep.frame (base := s.stk.toNat) (width := width)
    (by unfold clobbers scratch;intros;omega) (by unfold clobbers scratch;intros;omega)
  refine ⟨v,path,?_,back.trans addr,clean,rest,readable,writable,frame.1,frame.2,
    front.deadlines.trans deadline (by rw [last.clock];unfold csrGap;omega)⟩
  rw [state,ext,out,board,start.clock]
  congr 1 <;> omega

/-- The incoming word pair can end on the tick immediately preceding
CALL. GHI's RAW deadline is satisfied during transfer. -/
theorem client {width} (layout : Layout im outer child cont f k op)
    (contract : Pure im child d need spec)
    (apart : width ≤ f.toNat) (small : f.toNat ≤ 127)
    (space : s.stk.toNat+f.toNat+max 34 need < 4096) (ok : k.signExtend 32 ≠ 0)
    (h : Pulse.Input (k.signExtend 32) s) (ret : s.pc+3 < ichCapacity)
    (arg : EncodedAt im s.pc (literalArgWords [x]))
    (call : im[s.pc+2]? = some (encode (.clo ptrAddr outer .pause))) :
    ∃ v, (∃ n, runImage im n s = some v) ∧ v.wallClock = s.wallClock+(47+d+op.code.length) ∧
      v.pc = s.pc+3 ∧ v.ext.board = record s.ext.board (s.wallClock+(31+d+op.code.length)) (k.signExtend 32) (spec x) ∧
      v.stk = s.stk ∧ kernelValues v = kernelValues s ∧ CallerFrame s.stk.toNat width s v ∧
      Ready v ∧ v.stkReadReadyAt ≤ v.wallClock ∧ v.stkWriteReadyAt ≤ v.wallClock ∧
      Deadlines s v v.wallClock ∧ v.gloStaged = none ∧ v.ext.sent = s.ext.sent ∧
      v.cursor = s.cursor ∧ Preserves s v (clobbers (s.stk.toNat+f.toNat)) := by
  let u := loaded s 2 x
  have load := Exec.load (w := (· = 2)) h.core.toQuiet 2 x (by decide) (by decide) (by omega) rfl
  have pre : Path im s u 2 (· = 2) := Path.exec h.core load arg
  have input : Pulse.Input (k.signExtend 32) u := by
    refine ⟨pre.next,?_,?_⟩
    · rw [show u.ext = s.ext from load.ext];exact h.direction
    · rw [show u.ext = s.ext from load.ext,pre.clock]
      exact fun e he => Nat.lt_of_lt_of_le (h.past e he) (Nat.le_add_right ..)
  have ready : Cell u.toCoreState 2 x (u.wallClock+10) :=
    ⟨(loaded_cell (s := s) (r := 2) (v := x)).1,
      Nat.le_trans (loaded_cell (s := s) (r := 2) (v := x)).2 (by rw [pre.clock];omega)⟩
  obtain ⟨v,post⟩ := nested (s := u) layout contract apart small space ok ready input ret call
  obtain ⟨j,beginRun⟩ := pre.run
  obtain ⟨l,done⟩ := post.path.run
  have frame := pre.keep.frame (base := s.stk.toNat) (width := width)
    (by intros;omega) (by intros;omega)
  refine ⟨v,⟨j+l,by rw [runImage_add,beginRun];exact done⟩,?_,post.pc,
    ?_,post.stack,post.kernel.trans frame.1,?_,post.path.next,post.canRead,post.canWrite,
    pre.deadlines.trans post.ready (by rw [post.path.clock]; unfold csrGap;omega),
    post.clean,post.path.sent.trans pre.sent,post.path.cursor.trans pre.cursor,?_⟩
  · rw [post.path.clock,pre.clock];omega
  · rw [post.output,pre.clock]
    change record s.ext.board _ _ _ = _
    congr 1 <;> omega
  · intro i lo hi
    have a := frame.2 i lo hi
    have b := post.caller i lo hi
    exact ⟨b.1.trans a.1,b.2.trans a.2⟩
  · apply Preserves.trans (u := u) _ post.path.keep
    intro i no
    exact pre.keep i (by unfold clobbers scratch at no;omega)

end RTMQ.Lowering.Call.Flag
