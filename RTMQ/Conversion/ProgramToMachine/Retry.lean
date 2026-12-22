import RTMQ.Conversion.ProgramToMachine.Sampler
import RTMQ.Conversion.ProgramToMachine.RTProgramCompiler

namespace RTMQ.Lowering.Feedback
open RTMQ.Spec RTMQ.IR CoreDefs Preparation Call RTProgramCompiler

variable {s u : Master.State} {im : Array Word} {n : Nat} {b : Bool}

def privateRegs (i : Nat) := i = 28 ∨ i = 30 ∨ i = 31

theorem sub (n : Nat) :
    aluValue .sub (BitVec.ofNat 32 (n+1)) 1 = BitVec.ofNat 32 n := by
  simp [aluValue,BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem flag (n : Nat) (bound : n < 2^32) :
    aluValue .neq (BitVec.ofNat 32 n) 0 = flagWord (n != 0) := by
  have eq : BitVec.ofNat 32 n = 0#32 ↔ n = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound];simp
  simp [flagWord,aluValue,eq]

theorem footer (q : Quiet s) (room : s.pc+6 < ichCapacity) (bound : n+1 < 2^32)
    (count : Cell s.toCoreState 31 (BitVec.ofNat 32 (n+1)) s.wallClock)
    (answer : Cell s.toCoreState 29 (flagWord b) s.wallClock) :
    ∃ t, Exec s t footerWords privateRegs ∧
      Cell t.toCoreState 31 (BitVec.ofNat 32 n) t.wallClock ∧
      Cell t.toCoreState 30 (flagWord (!b && n != 0)) t.wallClock := by
  let a := stored s 31 (BitVec.ofNat 32 n)
  have dec : Exec s a [.alu .sub 31 (.reg 31) (.imm 1)] (fun i => i = 31) := by
    have t := Exec.alu (dst := 31) (w := fun i => i = 31) (i := 31) q (by omega)
      .sub (.reg 31) (.imm 1) (l := BitVec.ofNat 32 (n+1)) (r := 1)
      (count.fixed (r := 31) (by decide) (by decide)) rfl (by decide) rfl rfl
    rw [sub] at t
    exact t
  let x := stored a 30 (flagWord (!b))
  have inv : Exec a x [.alu .equ 30 (.reg 29) (.imm 0)] (fun i => i = 30) := by
    have h := dec.preserve (d := a.wallClock) answer (by decide) (Nat.le_succ _)
    have t := Exec.alu (dst := 30) (w := fun i => i = 30) (i := 30) dec.ready
      (by change s.pc+2 < _;omega) .equ (.reg 29) (.imm 0) (l := flagWord b) (r := 0)
      (h.fixed (r := 29) (by decide) (by decide)) rfl (by decide) rfl rfl
    rw [show aluValue .equ (flagWord b) 0 = flagWord (!b) from by cases b <;> decide] at t
    exact t
  have c : Cell x.toCoreState 31 (BitVec.ofNat 32 n) x.wallClock :=
    inv.preserve (stored_cell (s := s) (by decide)) (by decide) (Nat.le_refl _)
  let y := stored x 28 (flagWord (n != 0))
  have more : Exec x y [.alu .neq 28 (.reg 31) (.imm 0)] (fun i => i = 28) := by
    have t := Exec.alu (dst := 28) (w := fun i => i = 28) (i := 28) inv.ready
      (by change s.pc+3 < _;omega) .neq (.reg 31) (.imm 0) (l := BitVec.ofNat 32 n) (r := 0)
      (c.fixed (r := 31) (by decide) (by decide)) rfl (by decide) rfl rfl
    rw [flag n (by omega)] at t
    exact t
  let z := afterNop y
  have window := more.append (Exec.nop more.ready (by change s.pc+4 < _;omega))
  have lo : Cell z.toCoreState 30 (flagWord (!b)) z.wallClock :=
    window.preserve (stored_cell (s := a) (by decide)) (by decide) (Nat.le_succ _)
  have hi : Cell z.toCoreState 28 (flagWord (n != 0)) z.wallClock := stored_cell (s := x) (by decide)
  let t := stored z 30 (flagWord (!b && n != 0))
  have stop : Exec z t [.alu .and_ 30 (.reg 30) (.reg 28)] (fun i => i = 30) := by
    have h := Exec.alu (dst := 30) (w := fun i => i = 30) (i := 30) window.ready
      (by change s.pc+5 < _;omega) .and_ (.reg 30) (.reg 28)
      (l := flagWord (!b)) (r := flagWord (n != 0))
      (lo.fixed (r := 30) (by decide) (by decide))
      (hi.fixed (r := 28) (by decide) (by decide)) (by decide) rfl rfl
    have eq (p q : Bool) : aluValue .and_ (flagWord p) (flagWord q) = flagWord (p && q) := by
      cases p <;> cases q <;> decide
    rw [eq] at h
    exact h
  have last := stop.append (Exec.nop stop.ready room)
  have run := ((dec.widen (z := privateRegs) (fun _ e => .inr (.inr e))).append
    (inv.widen (fun _ e => .inr (.inl e)))).append
    ((window.widen (z := privateRegs) (fun _ e => .inl e)).append
      (last.widen (fun _ e => .inr (.inl e))))
  exact ⟨_,run,last.preserve (window.preserve (d := z.wallClock) c (by decide) (Nat.le_add_right x.wallClock 2))
    (by decide) (Nat.le_add_right z.wallClock 2),stored_cell (s := z) (by decide)⟩


variable {w : Nat → Prop} {off : BitVec 8} {reg : Reg} {dest : Nat}

theorem branch (q : Ready s) (room : s.pc+1 < ichCapacity)
    (addr : (BitVec.ofNat 32 s.pc + off.signExtend 32).toNat = dest) (fit : dest < ichCapacity)
    (word : im[s.pc]? = some (encode (conditionalWord reg off)))
    (read : readTcs s.toCoreState reg = some (flagWord b)) :
    Pass im s (afterBranch s dest b) (if b then 10 else 7) w := by
  have step := conditional_step s reg off (flagWord b) b dest q.toIssueReady q.idle
    read (by cases b <;> decide) addr fit
  have run := fetchOne s _ _ word q.bound step
  cases b
  · have later := Nat.le_add_right s.wallClock 7
    exact ⟨⟨⟨1,run⟩,⟨⟨⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,q.enabled,q.clear,rfl⟩,
      Nat.le_trans q.link later⟩,rfl,fun _ _ => ⟨rfl,rfl⟩,rfl,rfl,
        ⟨rfl,fun _ => Nat.le_max_left ..⟩⟩,rfl,rfl,rfl,fun h => Nat.le_trans h later⟩
  · exact ⟨⟨⟨1,run⟩,q.jump fit,rfl,fun _ _ => ⟨rfl,rfl⟩,rfl,rfl,
      (Deadlines.jump s dest).later (Nat.le_add_right ..)⟩,rfl,rfl,rfl,jump_gpio (d := dest)⟩

def align : List Instr := [.nop .next,.nop .next,.nop .next]

theorem equal_split (q : Ready s) (room : s.pc+4 < ichCapacity)
    (addr : (BitVec.ofNat 32 s.pc + off.signExtend 32).toNat = dest) (fit : dest < ichCapacity)
    (word : im[s.pc]? = some (encode (conditionalWord reg off))) (fill : EncodedAt im (s.pc+1) align)
    (read : readTcs s.toCoreState reg = some (flagWord b)) :
    ∃ v, Pass im s v 10 w ∧ v.pc = if b then dest else s.pc+4 := by
  have a := branch (w := w) q (by omega) addr fit word read
  cases b
  · have f := Exec.nop (w := w) a.next.toQuiet (by change s.pc+2 < _;omega)
    have g := Exec.nop (w := w) f.ready (by change s.pc+3 < _;omega)
    have h := Exec.nop (w := w) g.ready room
    have pad := Pass.exec a.next ((f.append g).append h) fill
    exact ⟨_,a.thenDo pad,rfl⟩
  · exact ⟨_,a,rfl⟩

def normalize : List Instr := [.alu .neq condReg (.reg 2) (.imm 0),.nop .next]

theorem normalize_run (q : Ready s) (room : s.pc+2 < ichCapacity)
    (word : EncodedAt im s.pc normalize) (x : Word)
    (result : Cell s.toCoreState 2 x s.wallClock) (own : w 29) :
    ∃ v, Pass im s v 2 w ∧ v.pc = s.pc+2 ∧ Cell v.toCoreState 29 (flagWord (x != 0)) v.wallClock := by
  have t := Exec.alu (dst := 29) q.toQuiet (by omega) .neq (.reg 2) (.imm 0)
    (l := x) (r := 0) (result.fixed (r := 2) (by decide) (by decide))
    rfl (by decide) rfl own
  have wait := Exec.nop (w := w) t.ready room
  exact ⟨_,Pass.exec q (t.append wait) word,rfl,stored_cell (s := s) (by decide)⟩
