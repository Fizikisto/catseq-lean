import RTMQ.Checker.Reentry
import RTMQ.Checker.CsrFrame
import RTMQ.Checker.Gate
import RTMQ.Checker.Update
import Pipeline.RTMQ

open RTMQ.Spec RTMQ.Lowering

private theorem image_slice {im : Array Word} {pc : Nat} {ws : List Instr}
    (code : (List.range ws.length).map (fun j => im[pc+j]?) =
      ws.map (fun x => some (encode x))) : EncodedAt im pc ws := by
  intro j h
  have eq := congrArg (fun xs => xs[j]?) code
  simpa [h] using eq

namespace Tests.FixedService
open CatSeq RTMQ.IR
private abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩]⟩
private def pin : TtlOut rack := .master 0 rfl 8
rtdef highPulse := do pin.pulse (400·ns)
def run : ProgramM rack Unit := do
  wait 1·us
  call highPulse ()
private def raw := CatSeq.compile (.single (0 : BoardId rack)) run
private def image := raw.toOption.map (fun x => x.2.primary)
private def entry : Master.State := {ext.board := {}}
private def im := image.get (by decide +kernel)
private def localCode : Option (IsoBody .master) := do
  let (contract,s) ← highPulse.install.run {} |>.toOption
  let [member] := contract.family.members | none
  let (fn,_) ← (CompileM.registeredCode (rig := rack) 0 member.handle.id).run s |>.toOption
  fn.isoBody?

private def abi : Source.MasterPulse rack := ⟨`Lab.highPulse,0,rfl,8,10,100,124⟩
private def body := localCode.get (by decide +kernel)
private def before := (runImage im 5 entry).get (by decide +kernel)

private theorem placed : abi.Installed im 8 := by
  apply abi.local_refines body (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact image_slice (by decide +kernel)

open Straight
theorem fixed_typed :
    ∃ a : DomainArtifact (.single (0 : BoardId rack)), raw = .ok ((),a) ∧
      ∃ n u, runImage a.primary n entry = some u ∧ Stopped u ∧ u.wallClock = 368 ∧
        u.ext.board.ttl = 0 ∧ u.ext.board.trace =
          [⟨352,ttlAddr,256,0,none⟩,⟨252,ttlAddr,256,256,none⟩] := by
  have launch : runImage im 5 entry = some before := by exact (Option.some_get _).symm
  have imageOk : image = some im := by exact (Option.some_get _).symm
  unfold image at imageOk
  cases eq : raw with
  | error e => rw [eq] at imageOk;contradiction
  | ok p =>
    rw [eq] at imageOk
    have hi : p.2.primary = im := Option.some.inj imageOk
    refine ⟨p.2,rfl,?_⟩
    rw [hi]
    obtain ⟨v,ret,out⟩ := placed.run before 8 (by decide +kernel) (by decide +kernel)
    have pc : v.pc = 6 := by rw [ret.resume];decide +kernel
    obtain ⟨u,stop,done,_,clock,board,_⟩ := Straight.stop v ret.next.toQuiet ret.next.clean ret.next.clear (by rw [ret.next.enabled]; rfl)
      (by rw [pc];decide)
    obtain ⟨n,body⟩ := ret.fetched
    refine ⟨5+n+shutdown.length,u,?_,done,?_,?_,?_⟩
    · rw [runImage_add,runImage_add,launch,Option.bind_some,body,Option.bind_some]
      exact runBody_fetch shutdown _ _ _ (by rw [pc];exact image_slice (by decide +kernel))
        (by simp [shutdown,Instr.pcIndependent,Instr.nop,ptrAddr,rsmAddr])
        (by rw [pc];decide) stop
    · rw [clock,ret.clock];decide +kernel
    · rw [board,out];decide +kernel
    · rw [board,out];decide +kernel


end Tests.FixedService

namespace Tests.FixedGate
open CatSeq RTMQ.IR
private abbrev rack : Rig := ⟨#[⟨.rwg .f1,0,fun _ => 0⟩]⟩
private def rf : RfChan rack := .onPort 0 .f1 0
rtdef gate := do
  rf.on
  wait 1·us
  rf.off
private def test : ProgramM rack Unit := do
  wait 1·us
  call gate ()
rtdef update := do rf.set 2·MHz 0.1·FS
private def upd : ProgramM rack Unit := do
  wait 1·us
  call update ()

private def image (p : ProgramM rack Unit) :=
  (CatSeq.compile (.single (0 : BoardId rack)) p).toOption.map (fun x => x.2.primary)

private def localCode (f : Source.Callable rack [] []) : Option (IsoBody (.rwg .f1)) := do
  let (contract,s) ← f.install.run {} |>.toOption
  let [member] := contract.family.members | none
  let (fn,_) ← (CompileM.registeredCode (rig := rack) 0 member.handle.id).run s |>.toOption
  fn.isoBody?

private def gm := (image test).get (by decide +kernel)
private def gb := (localCode gate).get (by decide +kernel)
private def um := (image upd).get (by decide +kernel)
private def ub := (localCode update).get (by decide +kernel)
private def entry : Rwg.Machine .f1 := {ext.board := {}}
private def atCall := (runImage um 5 entry).get (by decide +kernel)
private def audited := checkLinkedCall um 8 ub atCall 0 (fun e _ => e.board.trace.map (fun x => (x.cycle,x.value)) == [(252,1)])
private def gateStart := (runImage gm 5 entry).get (by decide +kernel)
private def settings : Call.Update.Static := ⟨0,0xcccd,0x11000000,0x020c49ba,0x11000000⟩

theorem typed_update : Call.Update.Installed .f1 um 8 settings := by
  apply Call.Update.refines (body := ub) _ (by decide +kernel) _ (by decide +kernel) (by decide)
  · exact image_slice (by decide +kernel)
  · constructor <;> constructor <;> first | decide | unfold Rwg.Fits; decide | intro h; decide
  · decide +kernel

theorem call_admitted : Call.Update.Admissible atCall := by
  refine ⟨⟨⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,?_,?_,?_⟩,?_⟩,?_,?_,?_⟩
  all_goals first | decide +kernel | constructor <;> decide +kernel

theorem parametric_update :
    ∃ v, runImage um 21 entry = some v ∧ Call.Update.Post atCall v settings ∧
    v.wallClock = 276 ∧ v.ext.board.trace.map (fun e => (e.cycle,e.value)) = [(252,1)] ∧
    v.ext.board.strobeReady[0] = 266 ∧ v.ext.board.portReady[0] = 266 := by
  obtain ⟨v,run,post⟩ := typed_update atCall call_admitted (by decide +kernel)
  have start : runImage um 5 entry = some atCall := (Option.some_get _).symm
  refine ⟨v,?_,post,?_,?_,?_⟩
  · rw [show 21 = 5+16 from rfl,runImage_add,start,Option.bind_some,run]
  · rw [post.time];decide +kernel
  · rw [post.output];decide +kernel
  · obtain ⟨st,tone⟩ := post.window call_admitted 0
    change v.ext.board.strobeReady[(0 : Fin 4)] = 266 ∧ v.ext.board.portReady[(0 : Fin 4)] = 266
    rw [st,tone]
    decide +kernel

theorem update_summary :
    ub.summary.tone[0].firstNeed = some 11 ∧ ub.summary.strobe[0].firstNeed = some 20 ∧
    ub.summary.tone[0].lastRelease = some 34 ∧ ub.summary.strobe[0].lastRelease = some 34 := by
  decide +kernel

theorem timed_strobe :
    ∃ v, runImage um 21 entry = some v ∧ v.wallClock = 276 ∧
      v.ext.board.trace.map (fun e => (e.cycle,e.value)) = [(252,1)] ∧
      ∀ n : Nat, (v.ext.board.strobeReady[0] ≤ n ∧ v.ext.board.portReady[0] ≤ n) ↔ 266 ≤ n := by
  let c := audited.get (by decide +kernel)
  obtain ⟨run,_,_,window⟩ := Call.Gate.after_update (commit := 20) c 0
    (by decide +kernel) (by decide +kernel)
  have start : runImage um 5 entry = some atCall := (Option.some_get _).symm
  have size : ub.prefixWords.length = 14 := by decide +kernel
  rw [size] at run
  refine ⟨c.exit,?_,?_,?_,?_⟩
  · rw [show 21 = 5+16 from rfl,runImage_add,start,Option.bind_some];exact run
  · rw [c.clock];decide +kernel
  · exact eq_of_beq c.result
  · intro n
    refine (window n).trans ?_
    simp [show atCall.ext.board.strobeReady[(0 : Fin 4)] = 0 by decide +kernel,
      show atCall.ext.board.portReady[(0 : Fin 4)] = 0 by decide +kernel,
      show atCall.wallClock = 232 by decide +kernel]

theorem gate_placed : Call.Gate.Installed .f1 gm 8 0x1110 0x1111 248 := by
  apply Call.Gate.refines (body := gb) (hi := 0) (lo := 248)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  exact image_slice (by decide +kernel)

theorem gate_order :
    ∃ x y v, runImage gm 8 entry = some x ∧ runImage gm 4 x = some y ∧ runImage gm 4 y = some v ∧
      x.wallClock = 253 ∧ x.ext.board.pdm = 0x1110 ∧ y.wallClock = 503 ∧ y.ext.board.pdm = 0x1111 ∧
      v.ext.board = gateStart.ext.board ∧ v.wallClock = 516 ∧ Call.Return gm gateStart v 275 := by
  have h : Call.Ready gateStart := by
    refine ⟨⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,?_,?_,?_⟩,?_⟩ <;> first | decide +kernel | unfold linkReadable;decide +kernel
  have start : runImage gm 5 entry = some gateStart := (Option.some_get _).symm
  obtain ⟨x,y,v,one,t,opened,two,l,closed,done,out,ret,_⟩ := gate_placed gateStart h
    (by decide +kernel) (by decide +kernel)
  refine ⟨x,y,v,?_,two,done,?_,?_,?_,?_,?_,?_,ret⟩
  · rw [show 8 = 5+3 from rfl,runImage_add,start,Option.bind_some];exact one
  · rw [t];decide +kernel
  · rw [opened];rfl
  · rw [l];decide +kernel
  · rw [closed];rfl
  · rw [out,closed,opened]
    change {gateStart.ext.board with pdm := 0x1111} = _
    have h : gateStart.ext.board.pdm = 0x1111 := by decide +kernel
    rw [← h]
  · rw [ret.clock];decide +kernel

/-- Reusing the installed function does not assume the initial history,
frequencies of dormant tones or the time at which the controller calls it. -/
theorem idle_gate (s : Rwg.Machine .f1) (entry : (IdleBoard.audit {} (.rwg .f1) s).isOk)
    (ready : Call.Ready s) (pc : s.pc = gateStart.pc) :
    ∃ v, Call.Return gm s v 275 ∧ v.ext.board = s.ext.board ∧
      (IdleBoard.audit {} (.rwg .f1) v).isOk := by
  have mask : s.ext.board.pdm = 0x1111 := (EntryState.audit_mask _ _ entry).1
  obtain ⟨_,_,v,_,_,_,ret,_,_,_,_,_,same,ok⟩ :=
    gate_placed.idle {} entry ready mask (by rw [pc];decide +kernel)
      (by rw [pc];decide +kernel) rfl
  exact ⟨v,ret,same,ok⟩

theorem reset_gate : (IdleBoard.audit {} (.rwg .f1) gateStart).isOk := by decide +kernel

namespace Protected
private def lock : RfChan rack := .onPort 0 .f1 1
rtdef gate := do
  lock.on
  rf.on
  wait 1·us
  rf.off
private def test : ProgramM rack Unit := do
  wait 1·us
  call gate ()
private def gm := (image test).get (by decide +kernel)

private def gb := (localCode gate).get (by decide +kernel)
private def policy : RwgProtection := {openPorts := [1], floors := [(32,10)]}
private def inv : IdleBoard := {
  pdm := 0x1101, protection := policy,
  nominal := fun j => if j == 32 then some (0,12) else none}
private def seed : Rwg.Machine .f1 :=
  let b : RwgState .f1 := {pdm := 0x1101}
  let tones := b.tones.set 7 (b.tones[7].set 32 12)
  {ext.board := {b with tones,captured := Vector.ofFn fun i => some (Vector.ofFn fun j => tones[j][i])}}

theorem placed : Call.Gate.Installed .f1 gm 8 0x1100 0x1101 248 := by
  apply Call.Gate.refines (body := gb) (hi := 0) (lo := 248)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  exact image_slice (by decide +kernel)

theorem valid {s : Rwg.Machine .f1} (h : (inv.audit (.rwg .f1) s).isOk)
    (q : Call.Ready s) (pc : s.pc = 5) :
    (∃ v, Call.Return gm s v 275 ∧ v.ext.board = s.ext.board ∧ (inv.audit (.rwg .f1) v).isOk) ∧
    ∀ j ≤ 11, ∀ u, runImage gm j s = some u → policy.holds u.ext.board := by
  obtain ⟨pdm,ok⟩ := EntryState.audit_mask _ _ h
  have openOk : policy.holds (Call.Gate.set s.ext.board 0x1100) :=
    Call.Gate.holds_set ok
      (by simp [policy,Call.Gate.set] <;> decide)
      (by simp [policy,Call.Gate.set] <;> decide)
  have closeOk : policy.holds (Call.Gate.set s.ext.board 0x1101) :=
    Call.Gate.holds_set ok
      (by simp [policy,Call.Gate.set] <;> decide)
      (by simp [policy,Call.Gate.set] <;> decide)
  have code : Call.Gate.SafeCode gm 8 := by
    refine ⟨image_slice ?_,⟨0,248,image_slice ?_⟩,image_slice ?_⟩ <;>
      decide +kernel
  have room : s.pc+1 < ichCapacity := by rw [pc];decide
  have call : gm[s.pc]? = some (encode (.clo ptrAddr 8 .pause)) := by rw [pc];decide +kernel
  obtain ⟨_,_,v,_,_,_,ret,_,_,_,_,_,same,exit⟩ := placed.idle inv h q pdm room call openOk
  exact ⟨⟨v,ret,same,exit⟩,fun _ le _ run =>
    Call.Gate.protection placed code q (by decide) room call ok openOk closeOk le run⟩

def start := (runImage gm 5 seed).get (by decide +kernel)
theorem actual : (inv.audit (.rwg .f1) start).isOk ∧ start.pc = 5 ∧
    Call.Ready start ∧ CsrFrame.clean gm false := by
  refine ⟨?_,?_,⟨⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,?_,?_,?_⟩,?_⟩,?_⟩ <;>
    first | decide +kernel | unfold linkReadable;decide +kernel


end Protected
end Tests.FixedGate
