import Pipeline.RTMQ

namespace Tests.HostDevices
open CatSeq CatSeq.Template CatSeq.Source Pipeline.RTMQ.Host
open RTMQ.IR RTMQ.Lowering RTMQ.Spec

private abbrev rig := Coherent.rack .f16MSP
private def wake : Coherent.Input := ⟨1000,0,0,0⟩
private def master : ImageReplay.Machine .master := {ext.board := {}}
private def worker : ImageReplay.Machine (.rwg .f16MSP) := {ext.board.pdm := 0x1111}
private def dsp : ImageReplay.Machine .rsp := {ext.board := {}}

private theorem launch : Coherent.Environment (caps := .f16MSP) wake 250 master worker dsp := by
  constructor
  · exact ⟨⟨⟨rfl,rfl,rfl,by decide⟩,rfl⟩,rfl,rfl,rfl,rfl⟩
  · exact ⟨⟨⟨rfl,rfl,rfl,by decide⟩,rfl⟩,rfl,rfl,rfl,rfl⟩
  · exact ⟨⟨⟨rfl,rfl,rfl,by decide⟩,rfl⟩,rfl,rfl,rfl,rfl⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · decide
  · decide
  · decide

section
open Coherent
private def rf : RfChan rig := .onPort 1 .f16MSP 0
private def sv : ServoOut rig := ⟨2,rfl,0,0x80000⟩
private def demo : Builder rig {schema := Schema.empty} Unit := do
  wait 1·us
  (Source.Inbox.mk (0 : BoardId rig) 13).arrived.await
  wait 1·us
  rf.set 1·MHz 0.125·FS
  sv.pidStart
  wait 1·us

private def switched : Builder rig {schema := Schema.empty} Unit := do
  wait 1·us
  (Source.Inbox.mk (0 : BoardId rig) 13).arrived.await
  wait 1·us
  rf.on
  sv.pidStart
  wait 1·us

private abbrev RegBlock := Region .f16MSP Schema.empty
private def preludeBlock : RegBlock := .seq (.wait (.fixed 1·us)) (.wait (.fixed 0))
private def programBlock (tone : ToneOp (Expr {schema := Schema.empty})) : RegBlock :=
  .seq (.wait (.fixed 1·us))
    (.seq (.emit (.device (.rf rf tone)))
      (.seq (.emit (.device (.servo sv .start [])))
        (.seq (.wait (.fixed 1·us)) (.wait (.fixed 0)))))

private theorem supportedDemo (op : ToneOp (Expr {schema := Schema.empty})) (b : Binding Schema.empty) : Supported {} ((programBlock op).reference b 0 0) := by
  constructor
  · intro z hz
    simp [programBlock,Block.reference] at hz
    rcases hz with rfl|rfl <;> simp [CatSeq.Source.owner,Op.board,rf,sv] <;> decide
  · intro z hz h
    simp [programBlock,Block.reference] at hz
    rcases hz with rfl|rfl
    · exact ⟨_,_,rfl⟩
    · cases Option.some.inj h
  · intro z hz h
    simp [programBlock,Block.reference] at hz
    rcases hz with rfl|rfl
    · cases Option.some.inj h
    exact ⟨_,_,rfl,.servo (by simp)⟩

private theorem empty : ∀ i : Fin 4, worker.ext.board.portReady[i] = 0 ∧ worker.ext.board.strobeReady[i] = 0 := by decide

private theorem delivery {old tree} {program : Builder rig {schema := Schema.empty} Unit}
    (built : program.run = .ok ((),tree)) {op}
    (epoch : tree.epochs = .sync preludeBlock (inbox .f16MSP) (.last (programBlock op)))
    (c : compileTemplate (fabric .f16MSP) program Schema.empty.lowerBinding = .ok ((),old))
    (event : Option Input) (valid : ∀ e ∈ event, 258 ≤ e.arrival) :
    Mail old Schema.empty.lowerBinding master worker dsp 250 (programBlock op) event := by
  apply compileTemplate_mail event built epoch rfl c launch.master launch.rwg launch.rsp
    launch.masterLog launch.rwgLog launch.rspLog
  intro e mem
  have reach := valid e mem
  have env : Environment (caps := .f16MSP) e 250 master worker dsp :=
    {launch with arrival := reach,rf := by change 252 ≤ e.arrival+e.release+1;omega,
                 servo := by change 252 ≤ e.arrival+e.release+1;omega}
  have start : RFEntry (caps := .f16MSP) worker.ext.board e.epoch :=
    ⟨rfl,rfl,rfl,rfl,by
      intro i;rw [(empty i).1,(empty i).2];exact ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  exact ⟨env,start,supportedDemo _ _⟩

theorem with_and_without_mail {old}
    (ok : compileTemplate (fabric .f16MSP) demo Schema.empty.lowerBinding = .ok ((),old))
    (event : Option Input) (valid : ∀ e ∈ event, 258 ≤ e.arrival) :
    Mail old Schema.empty.lowerBinding master worker dsp 250
      (programBlock (.set (.lit 1·MHz) (.lit 0.125·FS) (.lit .zero) false)) event :=
  delivery (program := demo) rfl rfl ok event valid

private def sample := compileTemplate (fabric .f16MSP) switched Schema.empty.lowerBinding

/-- A three-board, nonempty gate and servo continuation with a closed
    Lean witness of successful compilation for the optional delivery. -/
theorem all_mail :
    ∃ old, sample = .ok ((),old) ∧ ∀ event : Option Input, (∀ e ∈ event, 258 ≤ e.arrival) →
      Mail old Schema.empty.lowerBinding master worker dsp 250 (programBlock (.gate true)) event := by
  have ok : sample.isOk := by decide +kernel
  cases c : sample with
  | error => rw [c] at ok;contradiction
  | ok pair =>
    obtain ⟨⟨⟩,old⟩ := pair
    exact ⟨old,rfl,fun e h => delivery (program := switched) rfl rfl c e h⟩

end

private def program (s : Schema) : Except String (Builder rig {schema := s} Unit) := do
  let Γ : Source.Scope := {schema := s}
  let f ← Source.Expr.parameter Γ "f" .frequency
  let a ← Source.Expr.parameter Γ "a" .amplitude
  let d ← Source.Expr.parameter Γ "d" .duration
  let ch (i : Fin 4) : RfChan rig := .onPort 1 .f16MSP i
  let servo : ServoOut rig := ⟨2,rfl,0,0x80000⟩
  let dac : DacOut rig := ⟨2,rfl,1,0⟩
  let flags : RspControl rig := ⟨2,rfl⟩
  return do
    wait 1·us
    (Source.Inbox.mk (0 : BoardId rig) 13).arrived.await
    wait 1·us
    (ch 0).on
    (ch 1).on
    (ch 2).on
    (ch 3).on
    servo.pidConfig [⟨.kernel,5⟩] 0x11800000
    wait 1·us
    (ch 0).set f a 90·deg
    (ch 1).set 2·MHz 0.25·FS
    (ch 2).set 3·MHz 0.25·FS
    (ch 3).set 4·MHz 0.25·FS
    servo.pidStart
    Builder.waitFor d
    servo.pidHold
    (ch 0).rampFreqFor 12·MHz (.lit 2·us)
    -- Three ticks for SFS, CHI 0 and CLO before the next wait.
    servo.pidRelease
    wait 1·us
    dac.set (.lit 0x45678)
    (ch 0).rampAmpFor 0.375·FS (.lit 2·us)
    flags.setDds 3
    wait 1·us
    flags.setAdc 1
    (ch 0).off
    wait 1·us

private def checkRF (t : ImageReplay.Trace) : Except String Unit := do
  let mut seen := #[]
  let mut control := #[]
  for e in t.events do
    match e.output with
    | .capture port lanes =>
      unless lanes.size == 16 do throw "implemented lanes"
      let some rows := lanes[0]? | throw "missing carrier"
      seen := seen.push (e.cycle,port.val,rows[1],rows[2],rows[3],rows[6],rows[7],rows[8])
    | _ => control := control.push e
  unless control == #[
      ⟨1266,.pdm 0⟩,⟨1516,.strobe 0x1111⟩,⟨2266,.strobe 1⟩,⟨2766,.strobe 1⟩,
      ⟨3019,.strobe 1⟩,⟨3519,.strobe 1⟩,⟨3769,.pdm 1⟩] do throw "mask or gate"
  unless seen == #[
      (1516,0,0xf1000000,0x0624dd2f,0,0xf1000000,0x10000,0),
      (1516,1,0xf1000000,0x020c49ba,0,0xf1000000,0x20000,0),
      (1516,2,0xf1000000,0x03126e98,0,0xf1000000,0x20000,0),
      (1516,3,0xf1000000,0x04189375,0,0xf1000000,0x20000,0),
      (2266,0,0x33400000,0x0624dd2f,0x64a9cdc4,0,0x10000,0),
      (2766,0,0x31000000,0x0c49ba5e,0,0,0x10000,0),
      (3019,0,0,0x0c49ba5e,0,0x33200000,0x10000,0x20c4a),
      (3519,0,0,0x0c49ba5e,0,0x31000000,0x30000,0)] do throw "capture history"
  let seed : ImageReplay.Active.Axis := ⟨3,0,fun _ => some (0,42)⟩
  let active := ImageReplay.Active.run 0 0 ⟨seed,seed,none,0⟩ t.events.toList
  unless active.freq.loaded 1 == some (2766,0) && active.amp.loaded 1 == some (3519,0) &&
    active.freq.loaded 3 == some (1516,0) && active.amp.loaded 2 == some (1516,0) do
    throw "active history"

private def checkRsp (t : ImageReplay.Trace) : Except String Unit := do
  let mut commands := #[]
  for e in t.events do
    match e.output with
    | .route i w _ => commands := commands.push (e.cycle,i,true,w)
    | .gate i w _ => commands := commands.push (e.cycle,i,false,w)
    | _ => pure ()
  unless commands == #[(1266,0,true,0x11800000),(1516,0,false,1),(2266,0,false,0),
      (2766,0,false,0),(2769,0,true,0x80000)] &&
      t.events.extract 5 == #[⟨3019,.dac 1 0x45678⟩,⟨3519,.extDds 3⟩,⟨3769,.extAdc 1⟩] do
    throw "RSP digital history"

private def corrupt (im : Array Word) (old new : Word) : Except String (Array Word) := do
  let some _ := im.idxOf? old | throw s!"missing mutation site {old}"
  return im.map fun w => if w == old then new else w

private def run : Except String Unit := do
  let s ← Schema.create [⟨"d", .duration 1·us, .duration 10·us⟩,
    ⟨"f", .frequency 1·MHz, .frequency 8·MHz⟩,⟨"a", .amplitude 0.1·FS, .amplitude 0.3·FS⟩]
  let first ← s.bind [("d",.duration 1·us),("f",.frequency 2·MHz),("a",.amplitude 0.25·FS)]
  let b ← s.bind [("d",.duration 3·us),("f",.frequency 6·MHz),("a",.amplitude 0.125·FS)]
  let (_, shot) ← compileTemplate (Coherent.fabric .f16MSP) (← program s) first
  let im := Coherent.imagesOf shot b
  let mut m := master
  for _ in [:(im 0).size] do
    if m.holdAt.isSome then
      let some u := wake.inject m | throw "Master mailbox"
      m := u
    let some next := fetchStep (im 0) m | throw s!"Master failure {m.pc}"
    m := next
  let frames := m.ext.sent.reverse
  unless frames.length == 2 && m.holdAt.isSome do throw "Master frame count or shutdown"
  let resume {k : BoardKind} (i : Nat) (u : ImageReplay.Machine k) : Except String (Option (ImageReplay.Machine k)) := do
    if i == 2 then return none
    let some frame := frames[i]? | throw "missing frame"
    let some v := ProgramCFG.deliverFrame 7 65535 Coherent.route frame u | throw "wake"
    return some v
  let r ← ImageReplay.replay (.rwg .f16MSP) (im 1) worker (im 1).size (resume (k := .rwg .f16MSP))
  let p ← ImageReplay.replay .rsp (im 2) dsp (im 2).size (resume (k := .rsp))
  checkRF r
  checkRsp p
  unless r.parkedAt == 4037 && p.parkedAt == 4037 do throw "shutdown"
  -- Each mutation must still run, so a decoder error is never a passing negative test.
  -- Suppress the last FT1 pair, leaving the preceding nonzero slope staged.
  let some pos := (im 1).idxOf? 0x25800310 | throw "missing FT stop"
  let stale := (im 1).mapIdx fun i w =>
    if i > pos && (w == 0x27800000 || w == 0x27900000) then encode (.nop .next) else w
  let staleRun ← ImageReplay.replay (.rwg .f16MSP) stale worker stale.size (resume (k := .rwg .f16MSP))
  unless staleRun.events.any (fun e => match e.output with
    | .capture 0 lanes => e.cycle == 2766 && lanes[0]![3] == 0x64a9cdc4
    | _ => false) && !(checkRF staleRun).isOk do throw "stale preload"
  for (name,before,after) in [
      ("missing RLD1",0x25800310,0x25800110),
      ("wrong lane",0x25880020,0x25880021), ("extra capture",0x21d11001,0x21d70607)] do
    let bad ← corrupt (im 1) before after
    let t ← ImageReplay.replay (.rwg .f16MSP) bad worker bad.size (resume (k := .rwg .f16MSP))
    if (checkRF t).isOk then throw s!"accepted {name}"
  let bad ← corrupt (im 2) 0x1f800118 0x1f800108
  let t ← ImageReplay.replay .rsp bad dsp bad.size (resume (k := .rsp))
  if (checkRsp t).isOk then throw "accepted altered RSP route"

/-- The Host subset emits unmarked strobes and static/linear controls.
Exercise the wider machine semantics directly, including repeated sampling
of an already staged sibling and a mark outside the new write mask. -/
private def machine : Except String Unit := do
  let stage (lane : Fin 128) (order : Fin 4) : RwgOp :=
    .rwgStage lane {
      fte := RwgControl.control order 2,ape := RwgControl.control order 3,
      ft0 := 10,ft1 := 11,ft2 := 12,ft3 := 13,ap0 := 20,ap1 := 21,ap2 := 22,ap3 := 23}
  let mut xs := []
  for op in [stage 0 2,stage 1 3,.rwgCommit 1 0 3 1] do
    let some plan := op.lower .f16MSP 0 | throw "higher order control"
    xs := xs ++ plan.prepare ++ [plan.issue]
  let t := xs.length-1
  let some again := (RwgOp.rwgCommit 1 0 1 0).lower .f16MSP 0 | throw "second mark"
  xs := xs ++ List.replicate (13-again.prepare.length) (.nop .next) ++ again.prepare ++
    [again.issue,.nop .hold]
  let im := (xs.map encode).toArray
  let entry : ImageReplay.Machine (.rwg .f16MSP) := {ext.board.marks := 4}
  let log ← ImageReplay.replay (.rwg .f16MSP) im entry im.size
  unless log.events.size == 4 && log.events[0]? == some ⟨t,.strobe 0x50001⟩ &&
      log.events[2]? == some ⟨t+14,.strobe 0x40001⟩ do throw s!"mark {repr (log.events.map (·.cycle))}"
  let seed : ImageReplay.Active.Axis := ⟨0,0,fun _ => none⟩
  let live (i : Fin 32) := ImageReplay.Active.run 0 i ⟨seed,seed,none,0⟩ log.events.toList
  unless (live 0).freq.order == 2 && (live 0).amp.order == 2 &&
      (live 0).freq.loaded 2 == some (t+14,12) && (live 0).amp.loaded 3 == none &&
      (live 1).freq.order == 3 && (live 1).amp.order == 3 &&
      (live 1).freq.loaded 3 == some (t+14,13) && (live 1).amp.loaded 3 == some (t+14,23) do
    throw "sibling re-capture"

def check : IO Unit := IO.ofExcept do
  discard <| compileTemplate (Coherent.fabric .f16MSP) demo Schema.empty.lowerBinding
  machine
  run
end Tests.HostDevices