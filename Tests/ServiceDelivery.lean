import Tests.ServiceLink
namespace Tests.ServiceLink
open CatSeq DeploymentPlan RTMQ RTMQ.IR RTMQ.Spec RTMQ.Lowering Deployment Observation
open Assembly.ClockData Assembly.FlexSelect

def body {E : Type} : Source.Build rack (Source.arguments []) E Unit := DA8Out.commitAfter 3·us [(dac,.lit 123)]

theorem source : step 123 = Source.define "step" [] body ∧
    dacWrites body (5000+2+2) = some [a] ∧ dacWrites body (10750+2+2) = some [b] :=
  ⟨rfl,by decide +kernel⟩

/-- The first +2 is the Master launch origin. The second is release delay
on an otherwise ideal wire. Returning to hold strictly precedes release. -/
def fitsSlot (x : Slot) (latch armedAt : Nat) :=
  x.calibration.earliest ≤ 2 ∧ 2 ≤ x.calibration.latest ∧
  x.start + x.origin = x.target ∧ latch = 2+x.start+x.origin+2+x.duration ∧
  2+x.target+x.duration ≤ latch+x.calibration.allowEarly ∧
  latch ≤ 2+x.target+x.duration+x.calibration.allowLate ∧
  armedAt = 2+x.start+quarter+2+x.rearm ∧ armedAt < 2+x.release

theorem aligned : ∃ x y, obj.finalEpoch.map (fun e => e.frames.map slot) = some [x,y] ∧
    fitsSlot x a.tick.toNat 5832 ∧ fitsSlot y b.tick.toNat 11582 := by
  rw [slots]
  refine ⟨_,_,rfl,?_⟩
  unfold fitsSlot
  decide +kernel

theorem waiting_frame {s : Receiver.State} {t : Nat} {xs : List (DacWrite rack)}
    (atRest : ready s t xs) {v} (silent : Listening s v) :
    Armed v (t+1) false ∧ v.pc = 20 ∧ shown v = some xs := by
  obtain ⟨pc,last,_,held,rsm,clear,_,_,timer,tags,idle,hist⟩ := atRest
  have start : Armed s (t+1) false :=
    ⟨held,clear,by rw [pc];decide,last,rsm,timer,tags,drained_idle idle⟩
  obtain ⟨next,npc,_,_,_,trace,_⟩ := silent.frame start
  exact ⟨next,npc.trans pc,by unfold shown;rw [trace];exact hist⟩

def mainRow : Readback rack :=
  ⟨0,plan.addresses.resolve 0,4,images.identity,caller,none⟩
def flexRow : Readback rack :=
  ⟨2,plan.addresses.resolve 2,4,images.identity,fw,some armed⟩

/-- No GPIO signal is inferred from a receipt. Only the two clock
arrivals are presented to the event detector, with the full data waveform
available for sampling. No skew, injected traffic or board reset. -/
def Delivered (input : Nat → Word) (s : NodeState MasterExt) :=
  ∀ t, input t = levels (pins s) t

def flexSteps (input : Nat → Word) : Prop :=
  ∃ w s w' u,
    Spec.Flex.gpioArrival (connect input) 3671 2 = some w ∧
    Iter (Spec.Flex.fetch fw) 614 w = some s ∧ ready s 5832 [a] ∧
    Spec.Flex.gpioArrival s 9421 2 = some w' ∧
    Iter (Spec.Flex.fetch fw) 614 w' = some u ∧ ready u 11582 [a,b] ∧
    (∀ j ≤ 614, ∃ v, Iter (Spec.Flex.fetch fw) j w = some v ∧ good v) ∧
    (∀ j ≤ 614, ∃ v, Iter (Spec.Flex.fetch fw) j w' = some v ∧ later v)

theorem receives : flexSteps (levels wireTrace) := by
  obtain ⟨w,wake,h⟩ := dispatch.get
  obtain ⟨s,hs,_,ok⟩ := h.atStep 614 (Nat.le_refl _)
  obtain ⟨ready₁,next⟩ := ok rfl
  obtain ⟨v,edge,k⟩ := next.get
  obtain ⟨u,hu,_,ready₂⟩ := k.atStep 614 (Nat.le_refl _)
  refine ⟨w,s,v,u,wake,hs,ready₁,edge,hu,ready₂ rfl,?_,?_⟩
  · intro j le
    obtain ⟨z,eq,g,_⟩ := h.atStep j le
    exact ⟨z,eq,g⟩
  · intro j le
    obtain ⟨z,eq,g,_⟩ := k.atStep j le
    exact ⟨z,eq,g⟩

theorem readback {r : Rig} {p : DeploymentPlan r} {i : Images p} {g : Nat} {rows}
    {ad : Admitted i g} (ok : i.admit g rows = .ok ad) : ad.observed = rows := by
  simp only [Images.admit] at ok
  split at ok
  · split at ok
    · cases ok
      rfl
    · contradiction
  · contradiction

theorem stale (id : String) (h : id ≠ images.identity) :
    images.accepts 4 {flexRow with deployment := id} = false := by
  have ne : (id == images.identity) = false := beq_eq_false_iff_ne.mpr h
  simp only [Images.accepts,ne,Bool.and_false,Bool.false_and]

theorem installation :
    [mainRow,flexRow].map (·.board) =
      plan.primary.members ++ images.channels.map (·.receiver.entry.board) ∧
    images.accepts 4 mainRow ∧ images.accepts 4 flexRow := by
  simp only [Images.accepts,mainRow,flexRow,beq_self_eq_true]
  decide +kernel

theorem granted : ∃ ad, images.admit 4 [mainRow,flexRow] = .ok ad := by
  obtain ⟨order,h₁,h₂⟩ := installation
  simp only [Images.admit,dite_eq_left order,List.all_cons,h₁,h₂,List.all_nil,Bool.and_self]
  exact ⟨_,rfl⟩

theorem incomplete (ad : Admitted images 4) :
    ad.observed ≠ [mainRow] ∧ ad.observed ≠ [flexRow,mainRow] := by
  have order := ad.complete.trans installation.1.symm
  constructor
  · intro h
    rw [h] at order
    contradiction
  · intro h
    rw [h] at order
    have eq := congrArg (fun l => (l.map Fin.val).head?) order
    exact (by decide : (some (2 : Nat)) ≠ some 0) eq

-- Readback reasoning depends on the two published images and their
-- installation order. It need not unfold the publisher or the interpreter.
private theorem pairFields {images : Images plan} {caller fw : Array Word}
    (installed : images.primary = [(0,caller)] ∧
      images.channels.map (fun c => (c.receiver.entry.board,c.receiver.entry.image.words,c.receiver.armedPc)) =
        [(2,fw,20)])
    (order : [0,2] = plan.primary.members ++ images.channels.map (·.receiver.entry.board))
    {m r : Readback rack} (ad : Admitted images 4)
    (observed : ad.observed = [m,r]) :
    m.board = 0 ∧ m.words = caller ∧ m.armed = none ∧
    r.board = 2 ∧ r.words = fw ∧ r.address = plan.addresses.resolve 2 ∧ r.generation = 4 ∧
    r.deployment = images.identity ∧ ∃ u, r.armed = some u ∧ u.rsm = 128 ∧
      u.ext.node.deadline = none ∧ u.lastIchPc < Spec.Flex.ichLimit := by
  have boards := ad.complete.trans order.symm
  rw [observed] at boards
  have equality : [m.board,r.board] = [0,2] := boards
  obtain ⟨left,tail⟩ := List.cons.inj equality
  have right := (List.cons.inj tail).1
  have hm := (Images.accepted_fields (ad.checked m (by rw [observed];exact .head _))).2.2.2
  obtain ⟨gen,digest,address,hr⟩ := Images.accepted_fields
    (ad.checked r (by rw [observed];exact .tail _ (.head _)))
  rw [installed.1,left] at hm
  rw [installed.1,right] at hr
  rw [right] at address
  have words : caller = m.words ∧ m.armed = none := hm
  change ∃ ch ∈ images.channels, ch.receiver.entry.board = 2 ∧ r.words = ch.receiver.entry.image.words ∧ _ at hr
  obtain ⟨ch,mem,_,arr,a⟩ := hr
  have present := List.mem_map_of_mem
    (f := fun c : DeploymentPlan.Channel rack => (c.receiver.entry.board,c.receiver.entry.image.words,c.receiver.armedPc)) mem
  rw [installed.2,List.mem_singleton] at present
  exact ⟨left,words.1.symm,words.2,right,arr.trans (congrArg (fun p => p.2.1) present),address,gen,digest,a⟩

/-- Any candidate readback that changes a board, primary or receiver
word, generation, address, identity or one of these arm conditions
cannot be an admitted pair, even if it copies the public identifier. -/
theorem required {m r : Readback rack} (ad : Admitted images 4)
    (observed : ad.observed = [m,r]) :
    m.board = 0 ∧ m.words = caller ∧ m.armed = none ∧
    r.board = 2 ∧ r.words = fw ∧ r.address = plan.addresses.resolve 2 ∧ r.generation = 4 ∧
    r.deployment = images.identity ∧ ∃ u, r.armed = some u ∧ u.rsm = 128 ∧
      u.ext.node.deadline = none ∧ u.lastIchPc < Spec.Flex.ichLimit := by
  exact pairFields installed installation.1 ad observed

private theorem finished {S : Type} {f : S → Option S} {p q : S → Prop} {n : Nat} {s u : S}
    (run : During f p q n s) (last : Iter f n s = some u) : q u := by
  obtain ⟨z,hz,_,done⟩ := run.atStep n (Nat.le_refl _)
  exact Option.some.inj (hz.symm.trans last) ▸ done rfl

private theorem startup : base = some armed ∧ ready armed 26 [] := by
  have started : base = some armed := (Option.some_get _).symm
  refine ⟨started,?_⟩
  unfold base at started
  exact finished (q := fun s => ready s 26 []) (u := armed) boot started

/-- We explicitly model Master reset and Flex cold boot on the same
zero-offset grid. Readback admission alone does not establish the full
cold state, physical synchronization, or delivery. -/
theorem repeated :
    images.accepts 4 mainRow ∧ images.accepts 4 flexRow ∧
    base = some armed ∧ ready armed 26 [] ∧
    (∀ j ≤ 247, ∃ s, runImage caller j reset = some s ∧ safe s) ∧
    ∃ s, runImage caller 247 reset = some s ∧ endMaster s ∧
      ∀ input, Delivered input s → flexSteps input := by
  refine ⟨installation.2.1,installation.2.2,startup.1,startup.2,?_,?_⟩
  · intro j le
    obtain ⟨s,eq,path,_⟩ := master.atStep j le
    exact ⟨s,by rw [runImage_eq_iter];exact eq,path⟩
  · obtain ⟨s,eq,_,ok⟩ := master.atStep 247 (Nat.le_refl _)
    have done := ok rfl
    refine ⟨s,by rw [runImage_eq_iter];exact eq,done,?_⟩
    intro input delivery
    have h : input = levels wireTrace := by
      funext t
      rw [delivery t,done.2.2.2.2]
    rw [h]
    exact receives

/-- Flip one data symbol while preserving the first clock. -/
def damaged (t : Nat) := levels wireTrace t ^^^ (if 3781 ≤ t && t < 3851 then 2 else 0)

theorem malformed :
    Has (Spec.Flex.gpioArrival (connect damaged) 3671 2)
      (During (Spec.Flex.fetch fw) (fun s => shown s = some [])
        (fun u => u.pc = 505 ∧ u.holdAt.isSome ∧ u.rsm = 0) 476) := by decide +kernel

/-- The receiver does not reject a physically late wake. The output
really is late and cannot be covered by the admitted three-tick bound. -/
theorem late :
    Placement.bounds.latest < 4 ∧ 5000 + 2 + 750 + Placement.bounds.allowLate < 5756 ∧
    Has ((Spec.Flex.gpioArrival (connect (levels wireTrace)) 3671 4).bind
      (Iter (Spec.Flex.fetch fw) 614)) (fun u => ready u 5834 [⟨2,0,5756,123⟩]) := by
  decide +kernel

def check : Except String Unit := do
  let actual ← code
  let linked ← actual.bind []
  let readback := [mainRow,flexRow]
  discard (linked.admit 4 readback)
  for bad in [{flexRow with deployment := "stale"}, {flexRow with generation := 3}, {flexRow with address := mainRow.address},
      {flexRow with words := caller}, {flexRow with words := fw.pop},
      {flexRow with armed := some {armed with rsm := 0}},
      {flexRow with armed := some {armed with ext.node.deadline := some 30}},
      {flexRow with armed := some {armed with lastIchPc := Spec.Flex.ichLimit}}] do
    if (images.admit 4 [mainRow,bad]).isOk then throw "incorrect receiver accepted"
  if (images.admit 4 [{mainRow with words := caller.pop},flexRow]).isOk then
    throw "partial caller accepted"

end Tests.ServiceLink
