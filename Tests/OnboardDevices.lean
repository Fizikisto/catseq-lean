import Pipeline.RTMQ

namespace Tests.OnboardDevices
open CatSeq CatSeq.Template CatSeq.Source Pipeline.RTMQ.Onboard
open RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard

private abbrev rig := pair .f16MSP
private def ch (i : Fin 4) : RfChan rig := .onPort 1 .f16MSP i
private def nodes : AddressMap rig := ⟨fun i => ⟨0,if i.val == 0 then 0 else 2⟩,by decide⟩
private def entry : Replay.Fleet rig
  | ⟨0,_⟩ => {ext.board := {}}
  | ⟨1,_⟩ => {ext.board.markOwned := 0}
private def idle : IdleInvariant rig := {board := fun _ => {pins := ⟨-1,0⟩}}
private def ticket : Ticket := {session := ⟨37,9⟩,run := 42,epoch := 1,count := 1}

variable {s : Schema} (f : Expr {schema := s} .frequency) (a : Expr {schema := s} .amplitude) (d : Time s)

private def dual : Builder rig {schema := s} Unit := do
  wait 1·us
  (ch 0).set f a
  (ch 1).set f a
  Build.add (.stage "dwell" (.wait d))
  (ch 0).set 0·MHz 0·FS
  (ch 1).set 0·MHz 0·FS
  wait 1·us

private def body : UserBlock rig {schema := s} :=
  .seq (.wait (.fixed 1·us))
    (.seq (.emit (.device (.rf (ch 0) (.set f a (.lit .zero) false))))
    (.seq (.emit (.device (.rf (ch 1) (.set f a (.lit .zero) false))))
    (.seq (.stage "dwell" (.seq (.wait d) (.wait (.fixed 0))))
    (.seq (.emit (.device (.rf (ch 0) (.set (.lit 0·MHz) (.lit 0·FS) (.lit .zero) false))))
    (.seq (.emit (.device (.rf (ch 1) (.set (.lit 0·MHz) (.lit 0·FS) (.lit .zero) false))))
    (.seq (.wait (.fixed 1·us)) (.wait (.fixed 0))))))))

private theorem shape : ∃ tree, (dual f a d).run = .ok ((),tree) ∧ tree.epochs = .last (body f a d) :=
  ⟨_,rfl,rfl⟩
private theorem supported (b : Binding s) : RigidRF ((body f a d).reference b 0 0) := by
  constructor
  · intro z hz
    simp [body,Block.reference] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp [CatSeq.Source.owner,Op.board,ch] <;> decide
  · intro z hz _
    simp [body,Block.reference] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> exact ⟨_,_,rfl⟩

theorem devices {inst : Installation rig s} {args} {shot : Shot inst}
    (made : compileTemplate 37 (releasePlan .f16MSP) nodes (dual f a d) = .ok ((),inst))
    (bind : inst.bind ticket args = .ok shot) :
    ExecutesDevices shot (body f a d) := by
  obtain ⟨_,built,epoch⟩ := shape f a d
  exact compileTemplate_devices built epoch made bind (supported f a d _)


private def verify (traces : Array (Array Replay.Trace)) (width : Nat) (ft ap : Word) :
    Except String Nat := do
  let #[#[m,r]] := traces | throw "missing two-board execution"
  let stop := 250+width
  unless m.start == r.start && m.elapsed == stop+250 && r.elapsed == stop+250 && m.events.isEmpty do
    throw "release or duration"
  let #[a,b,c,d,e,f] := r.events | throw "strobe multiplicity"
  let capture (event : ImageReplay.Event) (tick : Nat) (port : Fin 4) (freq amp : Word) :=
    event.cycle == tick && match event.output with
    | .capture i lanes => i == port && lanes.size == 16 &&
      lanes[0]!.getD 2 0 == freq && lanes[0]!.getD 7 0 == amp
    | _ => false
  unless a == ⟨250,.strobe 0x11⟩ && d == ⟨stop,.strobe 0x11⟩ &&
      capture b 250 0 ft ap && capture c 250 1 ft ap &&
      capture e stop 0 0 0 && capture f stop 1 0 0 do
    throw "register-fed two-port capture or return to zero"
  return m.start

def check : Except String Unit := do
  let s ← Schema.create [⟨"f",.frequency 0·MHz,.frequency 60·MHz⟩,
    ⟨"a",.amplitude 0·FS,.amplitude 0.5·FS⟩,⟨"d",.duration 1·us,.duration 3·us⟩]
  let f ← Expr.parameter {schema := s} "f" .frequency
  let a ← Expr.parameter {schema := s} "a" .amplitude
  let d ← Expr.parameter {schema := s} "d" .duration
  let (_,inst) ← compileTemplate 37 (releasePlan .f16MSP) nodes (dual f a (← d.toTime).val)
  let rf ← inst.image 1
  let has (addr : CsrAddr) := rf.plan.inputs.any fun
    | .rf dest _ => dest == addr
    | _ => false
  unless !rf.arms.isEmpty && has ft0Addr && has ap0Addr do throw "missing dynamic TIM or RF slot"
  let rt ← Replay.install inst ticket.session idle entry
  let (rt,result) := Replay.submit rt ticket
    [("f",.frequency 3·MHz),("a",.amplitude 0.125·FS),("d",.duration 1·us)]
  let (_,traces) ← result
  let first ← verify traces 250 0x03126e98 0x10000
  unless rt.phase == .idle 1 do throw "failed to return"
  let (rt,result) := Replay.submit rt {ticket with epoch := 2}
    [("f",.frequency 5·MHz),("a",.amplitude 0.25·FS),("d",.duration 2·us)]
  let (_,traces) ← result
  let second ← verify traces 500 0x051eb852 0x20000
  unless rt.phase == .idle 2 && first+750 < second do throw "stale release after rebinding"

end Tests.OnboardDevices
