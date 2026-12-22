import Tests.HostMaster
import Pipeline.RTMQ.Onboard.Master

namespace Tests.OnboardMaster
open CatSeq CatSeq.Source CatSeq.Template CatSeq.Observation
open Pipeline.RTMQ.Onboard RTMQ.IR RTMQ.Spec RTMQ.Lowering RTMQ.Controller.Onboard
open Tests.HostMaster

/-- A patch to either packet invalidates the inline witness even if its
issue time and the default register image still agree. -/
example {c : Syscall.WidthCall rack widths} {high low : Packet rack widths}
    (patched : high.immediate = none ∨ low.immediate = none) : ¬ PulsePlacement c high low := by
  intro h
  rcases patched with a | a
  · rw [h.up] at a
    contradiction
  · rw [h.down] at a
    contradiction

def nodes : AddressMap rack := ⟨fun _ => ⟨0,0⟩,by decide⟩

def ticket : Ticket := {session := ⟨37,9⟩,run := 42,epoch := 1,count := 1}

def compiled := compileTemplate 37 fabric nodes exposure

def prepared (n : Nat) := do
  let (_,inst) ← compiled
  let shot ← inst.bind ticket [("ticks",.duration ⟨n⟩)]
  let im ← inst.image 0
  return (im,shot.binding)

example : (prepared 231).isOk = true := by rfl'

theorem eligible (b : Binding widths) : Mono.Supported exposure b 4 := by
  have lo := (range b).1
  have ht : 0 < w b := by unfold w; omega
  have active := source b width (by omega)
  have eq : width.eval b = ⟨w b⟩ := by unfold w;rw [Int.toNat_of_nonneg (by omega)]
  rw [eq] at active
  obtain ⟨_,valid,_⟩ := exit_ok (w b) ht
  exact ⟨(),treeOf width,epochOf width,region ⟨w b⟩,edits (w b),by rfl',by rfl',
    .seq (.offset .edge) (.seq .pulse (.seq .edge .wait)),active,
    by rw [valid];rfl,groups _,by simp [Mono.Chronological,edits];omega⟩

theorem path {inst : Installation rack widths} {shot : Shot inst} {args}
    (ok : compiled = .ok ((),inst)) (requested : inst.bind ticket args = .ok shot) (entry : Nat) :
    ∃ im v, inst.image 0 = .ok im ∧
      Dispatch im (deposited (im.plan.payload shot.binding) 4 entry) v shot.binding ∧
      ∀ base, v.wallClock+holdArmCycles ≤ base+2 → ∃ z,
        Result im v z (base+2) (base+503+w shot.binding) z.ext.board
          (observed (expected base (w shot.binding))) := by
  obtain ⟨im,tab,img,_,pc,_,small,run⟩ := compileTemplate_master (eligible shot.binding) ok requested
  have reach := reachable pc (im.plan.payload shot.binding)
    (by simpa [Plan.payload] using small) 4 entry
  obtain ⟨v,prep,release⟩ := run _ rfl rfl reach
  refine ⟨im,v,img,prep,?_⟩
  intro base after
  obtain ⟨exp,z,same,_,_,res,_⟩ := release (base+2) after
  change masterExposure exposure shot.binding {} 0 (.resume (base+2) 0) 4 = _ at same
  have result := exposure_reference base shot.binding
  have eq : masterExposure exposure shot.binding {} 0 (.shot base) 4 =
      masterExposure exposure shot.binding {} 0 (.resume (base+2) 0) 4 := by
    unfold masterExposure
    simp only [projectMaster,clock,Start.ready,Nat.add_zero]
  rw [← eq,result] at same
  cases same
  exact ⟨_,res⟩


private def prepareImage (im : Image widths) (start : Master.State) :
    Except String Master.State := do
  let mut v := start
  for _ in [:im.words.size+1] do
    if v.holdAt.isSome then
      unless v.pc == im.ready do throw "unexpected hold"
      return v
    let some w := fetchStep im.words v | throw "preparation failed"
    v := w
  throw "no prepared hold"

private def dispatch (im : Image widths) (payload : List Word) (old : Word) :=
  let u := deposited payload 4 0
  prepareImage im {u with tcsMem := u.tcsMem.set! (slotBase+33) old}

private def complete (im : Image widths) (v : Master.State) : Except String Master.State := do
  let some u := resumeAt v (v.wallClock+holdArmCycles) | throw "launch failed"
  let some w := runImage im.words (im.finish-im.start) u | throw "payload failed"
  let mut z := w
  for _ in [:im.words.size+1] do
    if z.holdAt.isSome then
      unless z.pc == 2 && z.wallClock == w.wallClock+28 do throw "wrong return"
      return z
    let some q := fetchStep im.words z | throw "return failed"
    z := q
  throw "missed park"

private def record (im : Image widths) (v : Master.State) (t : Nat) :
    Except String (List ImageReplay.Event) := do
  let some u := resumeAt v t | throw "premature launch"
  let some (w,events) := ImageReplay.fetchTrace im.words (im.finish-im.start) u |
    throw "payload fetch failed"
  unless w.pc == im.finish do throw "payload missed exit"
  return events

/-- One image, two bindings. Each mutation must independently defeat the
corresponding guarantee, even when the length of the code stays constant. -/
def check : Except String Unit := do
  let (_,inst) ← compiled
  let im ← inst.image 0
  let first ← inst.bind ticket [("ticks",.duration ⟨231⟩)]
  let fresh ← inst.bind {ticket with epoch := 2} [("ticks",.duration ⟨732⟩)]
  let u ← dispatch im (im.plan.payload first.binding) 731
  let z ← complete im u
  let some wake := resumeAt z (z.wallClock+1) | throw "park release failed"
  let some r := fetchStep im.words wake | throw "second hold missing"
  let next := deposit r (im.plan.payload fresh.binding)
  let some call := resumeAt next (r.wallClock+1) | throw "second CALL failed"
  let v ← prepareImage im call
  let final ← complete im v
  unless final.ext.board.ttl == 4 &&
      Pipeline.RTMQ.Host.observed (Master.view final) ==
        observed (expected (u.wallClock+holdArmCycles-2) 231) ++
        observed (expected (v.wallClock+holdArmCycles-2) 732) do
    throw "lost latch or history across rebind"
  let some oldSlot := readyValues u.toCoreState 2 | throw "old slot missing"
  let some slot := readyValues v.toCoreState 2 | throw "new slot missing"
  unless oldSlot == [231,230] && slot == [732,731] do throw "stale slot survived preparation"
  let t := v.wallClock+holdArmCycles
  if (record im v (t-2)).isOk then throw "unarmed release accepted"
  let planned := observed (expected (t-2) 732)
  unless (← record im v t) == planned do throw "positive control failed"
  let shifted ← record im v (t+1)
  unless shifted != planned && shifted == observed (expected (t-1) 732) do
    throw "launch origin drift unnoticed"
  let wrong := {v with tcsMem := v.tcsMem.set! (slotBase+33) 730}
  let corrupt ← record im wrong t
  unless corrupt != planned && corrupt == observed (expected (t-2) 731) do
    throw "wrong TIM word unnoticed"
  let q := fresh.request
  let [actual] := q.expected 0 | throw "bad fixture"
  let submit (xs : List Word) :=
    step ticket.session (.loading q 0) (.commit [{actual with slot := xs}])
  unless submit slot == .running q 0 && submit oldSlot == .blocked &&
      submit [732,230] == .blocked && submit [732,730] == .blocked do
    throw "stale receipt accepted"

end Tests.OnboardMaster
