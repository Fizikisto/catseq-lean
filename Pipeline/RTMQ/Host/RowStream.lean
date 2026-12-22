import RTMQ.Analysis.DeviceTrace
import RTMQ.Conversion.ScheduleToMachine.Literal
import Pipeline.RTMQ.Host.Packets

open CatSeq
namespace Pipeline.RTMQ.Host.Coherent
open Conversion.CatSeqToRTMQ.Host
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source IslandScheduler

variable {s : Schema} {r : Rig}

open ImageReplay CommitLog
variable {B : Type} [BoardIO B] [Logged B] [Observer B]

/-- Register and selector obligations surviving arbitrary timer gaps. -/
abbrev Live := Vector Reg 256 → Vector Word 4096 → Vector Nat 4096 → Prop

def Live.holds (a : Live) (v : Straight.State B) := a v.cursor v.tcsMem v.tcsReady

def free : Live := fun _ _ _ => True

def Action (time : Int) (words : List Instr) (x y : B) (a z : Live) (es : List Event) : Prop :=
  ∀ v : Straight.State B, Straight.Ready v → Fresh v → v.ext.board = x →
    (v.wallClock : Int) = time → a.holds v → v.pc + words.length < ichCapacity →
    ∃ u, Straight.Transfer v u words y ∧ Fresh u ∧ z.holds u ∧ bodyTrace words v = some (u,es)

def retains (lane : Fin 128) (c : Vector Reg 256) :=
  (c.getD fteAddr.toNat 0).toNat = lane.val

def AfterSelect (lane : Fin 128) (a z : Live) : Prop :=
  ∀ c m r, a c m r → ∀ d, retains lane d → z d m r

/-- A literal or a selected tone. Preserve the facts behind a row action
so the same derivation applies to a register-fed implementation. -/
inductive Form (cs : Captures s) (b : Binding s) (i : Item s) (t : Int) :
    {β : Type} → [_board : BoardIO β] → [_logged : Logged β] → [_obs : Observer β] → β → β → Live → Live → List Event → Prop where
  | fixed {β : Type} [BoardIO β] [Logged β] [Observer β] {x y : β} {a z es ws} (pay : i.1.payload = .words ws) :
      Form cs b i t x y a z es
  | tone {caps : RwgCaps} {x : RwgState caps} {a z : Live} (r : ToneRow)
      (form : ∀ work, recover cs i.1.context.calibratedIssueCycle.b i.1.payload = .ok work →
        RowForm b r work)
      (legal : Rwg.Legal caps r)
      (sel : r.narrowLiteral = false → r.select = false →
        ∀ u m ready, a u m ready → retains r.lane u)
      (advance : AfterSelect r.lane a z)
      (time : (x.portReady.getD (r.lane.val/32) 0 : Int) ≤ t) :
      Form cs b i t x (Rwg.setRow x r) a z []

structure Joined (x y : Item s) : Prop where
  early : x.1.start.b ≠ x.1.context.calibratedIssueCycle.b
  next : x.1.start.b + x.1.length = y.1.start.b
  due : x.1.context.calibratedIssueCycle.b = y.1.context.calibratedIssueCycle.b
  offset : x.2 = y.2
  words : ∃ u v, x.1.payload = .words u ∧ y.1.payload = .words v

inductive Effects (cs : Captures s) (b : Binding s) (zero : Int) (emit : Row → List Instr) :
    List (Item s) → B → Live → B → List Event → Prop where
  | done {x a} : Effects cs b zero emit [] x a x []
  | cons {i : Item s} {rest x y z a c es fs}
      (form : Form cs b i (zero + begins b i) x y a c es)
      (first : Action (zero + begins b i) (emit i.1) x y a c es)
      (tail : Effects cs b zero emit rest y c z fs) :
      Effects cs b zero emit (i :: rest) x a z (es ++ fs)

  | joined {i j : Item s} {rest x y z a c es fs}
      (pair : Joined i j)
      (adjacent : begins b i + i.1.length = begins b j)
      (first : Action (zero + begins b i) (emit i.1 ++ emit j.1) x y a c es)
      (tail : Effects cs b zero emit rest y c z fs) :
      Effects cs b zero emit (i :: j :: rest) x a z (es ++ fs)

private def Completes (zero arm finish : Int) (words : List Instr)
    (x y : B) (a : Live) (es : List Event) : Prop :=
  ∀ ⦃v : Straight.State B⦄, Straight.Ready v → Fresh v → v.ext.board = x →
    (v.wallClock : Int) = zero + arm → a.holds v → v.pc + words.length < ichCapacity →
    ∃ u, bodyTrace words v = some (u,es) ∧ Fresh u ∧ Straight.Ready u ∧
      u.pc = v.pc + words.length ∧ (u.wallClock : Int) = zero + finish ∧
      u.ext.board = y ∧ u.ext.sent = v.ext.sent ∧ Straight.Frame v u

private theorem Completes.step {zero arm finish time next : Int} {d : Nat} {words xs : List Instr}
    {x y z : B} {a c es fs} (delay : arm + d = time) (hi : d ≤ 2^32)
    (size : time + (words.length : Int) = next)
    (first : Action (zero + time) words x y a c es)
    (ih : Completes zero next finish xs y z c fs) :
    Completes zero arm finish (Gap.emit .fixed d ++ words ++ xs) x z a (es ++ fs) := by
  intro v ready fresh board clock live room
  simp only [List.length_append] at room
  obtain ⟨w,h,r,pc,t,e,l,cur,mem,avail,f⟩ := Straight.wait .fixed v ready d hi (by omega)
  have now : Fresh w := fresh.after e (by omega)
  have held : a.holds w := by unfold Live.holds; rw [cur,mem,avail]; exact live
  obtain ⟨j,step,fresh',live',obs⟩ := first w r now (e.trans board) (by omega) held (by omega)
  have jp := step.pc
  have jt := step.clock
  obtain ⟨u,run,up,uq,pc',t',endBoard,log,g⟩ :=
    ih step.ready fresh' step.board (by omega) live' (by omega)
  have wait := body_quiet h (congrArg Logged.log e) fresh (gap_clean .fixed d)
  exact ⟨u,body_append (body_append wait obs) run,up,uq,by
    simp only [List.length_append]; omega,t',endBoard,log.trans (step.sent.trans l),
    f.trans (step.frame.trans g)⟩

theorem RowStream.run {cs} {b : Binding s} {emit : Row → List Instr} {finish zero arm : Int}
    {items xs} {x y : B} {a es}
    (stream : RowStream b emit finish arm items xs)
    (eff : Effects cs b zero emit items x a y es)
    {v : Straight.State B} (ready : Straight.Ready v) (fresh : Fresh v)
    (board : v.ext.board = x) (clock : (v.wallClock : Int) = zero + arm)
    (live : a.holds v) (room : v.pc + xs.length < ichCapacity) :
    ∃ u, bodyTrace xs v = some (u,es) ∧ Fresh u ∧ Straight.Ready u ∧
      u.pc = v.pc + xs.length ∧ (u.wallClock : Int) = zero + finish ∧
      u.ext.board = y ∧ u.ext.sent = v.ext.sent ∧ Straight.Frame v u := by
  suffices done : Completes zero arm finish xs x y a es from done ready fresh board clock live room
  clear ready fresh board clock live room v
  induction eff generalizing arm xs with
  | done =>
    cases stream with
    | done delay hi =>
      intro v ready fresh board clock live room
      obtain ⟨u,h,r,pc,t,e,l,_,_,_,f⟩ := Straight.wait .fixed v ready _ hi room
      exact ⟨u,body_quiet h (congrArg Logged.log e) fresh (gap_clean _ _),
        fresh.after e (by omega),r,pc,by omega,e.trans board,l,f⟩
  | cons _ first _ ih =>
    cases stream with
    | cons delay hi width tail =>
      exact Completes.step delay hi (by rw [width]) first (ih tail)
  | @joined i j rest x y z a c es fs _ adjacent first _ ih =>
    cases stream with
    | cons delay hi width tail =>
      cases tail with
      | @cons _ d _ _ _ second _ len later =>
        have short : d = 0 := by omega
        subst d
        have go := Completes.step delay hi (by rw [List.length_append,width,len];omega)
            first (ih later)
        simp only [show Gap.emit .fixed 0 = [] from rfl,List.nil_append,List.append_assoc] at go ⊢
        exact go

/-- Shared producer evidence before choosing a literal or register-fed image. -/
inductive ScheduledRows {ρ : Rig} (b : Binding s) (a : Island ρ s)
    (i : BoardId ρ) (x y : B) (time : Nat) (es : List Event) : Prop where
  | rows {entry : BoardId ρ → BoardCarry ρ s}
      {commits : Std.TreeMap Nat (Packet ρ s)} {cs items tag}
      {emit : Row → List Instr}
      (placed : a.Placed entry i) (direct : (a.boards i).any (·.call.isSome) = false)
      (groups : PacketGroups commits cs items (a.boards i) tag)
      (anchors : ∀ z ∈ items, AtDeadline commits z.1 z.2)
      (images : ∀ z ∈ items, RowImage cs b z.1 (emit z.1))
      (eff : Effects cs b (origin a b time) emit items x free y es) :
      ScheduledRows b a i x y time es

theorem ScheduledRows.realize {caps : RwgCaps} {a : Island (rack caps) s}
    {i} {b : Binding s} {time : Nat} {x y : B} {es}
    (h : ScheduledRows b a i x y time es) :
    Realizes b a i (span a b) x y time es := by
  obtain ⟨placed,direct,groups,anchors,images,eff⟩ := h
  intro xs code v ready board clock fresh room
  have seq := ordered_rows code (a.deadlines i b (placed.ordinary direct)) groups anchors images
  obtain ⟨u,step,past,q,pc,t,out,log,f⟩ :=
    seq.run eff ready fresh board (by unfold origin; omega) trivial room
  refine ⟨u,step,past,q,pc,?_,out,log,f⟩
  have later := (body_log (body_run step)).1
  change u.wallClock = time + ((a.origin.eval b).cycles + (a.finish.eval b).cycles).toNat
  unfold origin at t
  omega

end Pipeline.RTMQ.Host.Coherent
