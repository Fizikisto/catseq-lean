import RTMQ.Conversion.ProgramToMachine.RTProgramCompiler
import RTMQ.Profile.Address
import Pipeline.RTMQ.Onboard.Layout
import RTMQ.Conversion.ControlToMachine.Barrier
import RTMQ.Linking.Relocation

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
variable {r : Rig} {s : Schema}

/-- Check the actual linked PC and both encoded words before exposing an
    image. A register AMK in isolation is never evidence for a hold. -/
structure LinkedArm (s : Schema) (im : Array Word) where
  use : Arm s
  pc : Nat
  room : pc+1 < ichCapacity
  code : EncodedAt im pc [use.instr,timerHold]

def placeArm (im : Array Word) (a : Arm s) (pc : Nat) :
    Except String (LinkedArm s im) := do
  if h : pc+1 < ichCapacity ∧ im[pc]? = some (encode a.instr) ∧
      im[pc+1]? = some (encode timerHold) then
    return ⟨a,pc,h.1,by
      intro i hi
      change i < 2 at hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact h.2.1
      · exact h.2.2⟩
  else throw s!"invalid dynamic timer at PC {pc}"

theorem LinkedArm.resume [BoardIO B] {im : Array Word} (a : LinkedArm s im)
    (b : Binding s) (u : NodeState (CohExt B)) (pc : u.pc = a.pc)
    (origin : Int) (atArm : (u.wallClock : Int) = origin + (a.use.arm.eval b).cycles)
    (ready : IssueReady u) (idle : u.ext.deadline = none)
    (clear : u.pendingResume = false)
    (read : readTcs u.toCoreState (window a.use.slot) = some (a.use.timer.result b)) :
    ∃ v, runImage im 2 u = some v ∧ v.pc = u.pc+2 ∧ v.holdAt = none ∧
      (v.wallClock : Int) = origin + (a.use.nextFetch.eval b).cycles ∧
      v.fetchAt = v.wallClock ∧ v.ext.deadline = none := by
  have room : u.pc+1 < ichCapacity := pc.symm ▸ a.room
  obtain ⟨v,_,_,_,_,_,h,rest⟩ := resume_at_fetch _ _ b _ a.use.exact u _ origin atArm ready room idle clear read
  refine ⟨v,runBody_fetch [a.use.instr,timerHold] im u v ?_ ?_ ?_ h,rest⟩
  · rw [pc]; exact a.code
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · change u.pc+2 ≤ ichCapacity
    omega

structure Image (s : Schema) where
  plan : Plan s
  words : Array Word
  arms : Array (LinkedArm s words)
  start : Nat
  finish : Nat
  ready : Nat
  cuts : Array (Nat × Nat)

/-- Every participant owns a distinct addressed destination. The wake
    broadcast is reserved for synchronized releases. -/
structure Installation (r : Rig) (s : Schema) where
  private mk ::
  identity : Word
  fabric : SyncFabric r
  addresses : AddressMap r
  schedule : Schedule r s
  images : List (BoardId r × Image s)

/-- Scalar clocks describe the initial island. Subsequent origins are event-dependent. -/
def Installation.island (inst : Installation r s) : Island r s :=
  match inst.schedule.epochs with
  | .last a | .sync a .. => a

def Installation.image (inst : Installation r s) (i : BoardId r) : Except String (Image s) :=
  match inst.images.lookup i with
  | some x => pure x
  | none => throw "inactive Onboard board"

def header (t : Ticket) (serial node count : Nat) : List Word :=
  [t.version,t.session.installation,t.session.generation,t.run,t.epoch,t.opcode,
    BitVec.ofNat 32 t.count,BitVec.ofNat 32 serial,BitVec.ofNat 32 node,BitVec.ofNat 32 count]

private def headerSize := (header ⟨2,0,⟨0,0⟩,0,0,0⟩ 0 0 0).length

def distribution (fab : SyncFabric r) (addresses : AddressMap r)
    (ps : List (BoardId r × Plan s)) : Except String (List Instr) := do
  let mut code := []
  let mut offset := 0
  for (i,p) in ps do
    let n := p.inputs.size + headerSize
    unless offset+n ≤ RTMQ.RegisterWindow.driverWidth do throw "Master ingress exceeds driver TCS"
    if i != fab.leader then
      for j in [:n] do
        code := code ++ deposit (BitVec.ofNat 32 (addresses.resolve i).node.val) (window (offset+j)) (window j)
    offset := offset+n
  return code

def relocate (bs : Array LinkBlock) (base : Nat) :=
  bs.map fun b => {b with term := b.term.relocate base}

def moves (n : Nat) (regs : List Reg) :=
  (regs.zipIdx n).map fun (src,j) => copy (BitVec.ofNat 8 (argAddress j)) src

def resultCopy (inputs : Nat) : Nat → List Instr
  | 0 => []
  | j+1 => [copy (window (inputs+j)) (argReg 0)]

def prologue (inputs : Nat) (send : List Instr) : Array LinkBlock := #[
  ⟨[lowRsm 0],.barrierHold 1⟩,⟨send,.barrierHold 2⟩,
  ⟨[],.call 4 3⟩,⟨[],.jumpAbs 0⟩,⟨enter inputs,.fallthrough 5⟩]

def timerBlock (lib : RTLibrary k slotBase) (inputs base : Nat)
    (item : (RTFunc k × List Reg) × Nat) : Except String LinkBlock := do
  let ((_,args),j) := item
  let some (dest,sig) := lib.callTarget? j | throw "missing arithmetic CALL"
  unless sig.inputs.val == args.length && sig.outputs == 1 && sig.leaf && sig.iso.isSome do
    throw "timer CALL lacks a leaf timing contract"
  return ⟨resultCopy inputs j ++ moves 0 args,.call dest (base+j+1)⟩

def assembled (p : Plan s) (send : List Instr) (calls barrier library : Array LinkBlock) :=
  let ready := 6+calls.size
  let start := ready+barrier.size
  let blocks := (prologue p.inputs.size send ++ calls).push
    ⟨resultCopy p.inputs.size calls.size ++ [runningRsm],.barrierHold ready⟩
  let blocks := blocks ++ relocate barrier ready ++ relocate p.blocks start
  let blocks := blocks.push ⟨leave,.retReg RTMQ.RegisterWindow.savedLink⟩
  blocks ++ relocate p.service start ++ library

structure Relocatable (s : Schema) where
  private mk ::
  plan : Plan s
  blocks : Array LinkBlock
  start : Nat
  finish : Nat
  ready : Nat

def Relocatable.link (obj : Relocatable s) : Except String (Image s) := do
  let some (tab,words) := linkProgram obj.blocks | throw "Onboard link failed"
  let pc (j : Nat) := (tab.entryPc[j]?).elim (.error "missing symbol" : Except String Nat) .ok
  let arms ← obj.plan.arms.mapM fun (a : Arm s) => do placeArm words a (← pc (obj.start+a.block))
  let start ← pc obj.start
  let finish ← pc obj.finish
  let ready ← pc obj.ready
  let cuts ← obj.plan.cuts.mapM fun (x,y) => do return (← pc (obj.start+x),← pc (obj.start+y))
  return ⟨obj.plan,words,arms,start,finish,ready,cuts⟩

def prepareMember (fab : SyncFabric r) (i : BoardId r) (p : Plan s) (send : List Instr) :
    Except String (Relocatable s) := do
  let barrier ← Barrier.domain fab i .initial .wake
  let fs ← p.timers.mapM (arithmetic r.boards[i].kind p)
  -- park, fan-out, slot CALL, return to park, prologue, timer CALLs,
  -- prepared hold, wake barrier, timed body, epilogue, library
  let ready := 6+fs.size
  let start := ready+barrier.size
  let finish := start+p.blocks.size
  let some lib := compileRTFunc (fs.map Prod.fst) (finish+1+p.service.size) slotBase (p.inputs.size+fs.size)
    | throw "timer CALL allocation failed"
  let calls ← fs.zipIdx.mapM (timerBlock lib p.inputs.size (prologue p.inputs.size send).size)
  return ⟨p,assembled p send calls barrier lib.blocks,start,finish,ready⟩

def compileMember (fab : SyncFabric r) (i : BoardId r) (p : Plan s) (send : List Instr) :
    Except String (Image s) := do
  (← prepareMember fab i p send).link

def checkTargets (fab : SyncFabric r) (a : Island r s) : Except String Unit := do
  for i in List.finRange r.boards.size do
    if !fab.participates i then
      unless (a.boards i).isEmpty do throw "inactive Onboard target"
      continue
    match r.boards[i].kind with
    | .master | .rwg _ => pure ()
    | _ => throw s!"board {i.val}: unsupported Onboard target"
    for row in a.reservations i do
      if let .invoke c .. := row then
        unless c.profile.board == fab.leader do throw "syscall requires the active Master"

def checkDomain (fab : SyncFabric r) (addresses : AddressMap r)
    (a : Island r s) : Except String Unit := do
  unless decide (r.boards[fab.leader].kind = .master) do throw "Onboard requires Master"
  checkTargets fab a
  unless fab.members.all (addresses.sameBus fab.leader) do throw "participant on another bus"
  if let .coordinated bus := fab then
    if addresses.aliasesNode fab.leader bus.destination then
      throw "aliased broadcast destination"
    for (_,route) in bus.receivers do
      unless route.link == .rtlink && route.receiverLag == 0 && route.senderLead == 0 do throw "unsupported release route"
  pure ()

def checkEpochs (fab : SyncFabric r) (addresses : AddressMap r) :
    Epochs r (Island r s) → Except String Unit
  | .last a => checkDomain fab addresses a
  | .sync a cut rest => do
    checkDomain fab addresses a
    if let .coordinated bus := fab then
      if let .message box := cut then
        if box.id == bus.tag.val then throw "mailbox aliases the wake tag"
    checkEpochs fab addresses rest

/-- The loader reserves a fresh identity for the whole typed artifact,
    including the schedule, codecs, routes, addresses and executable. -/
def compileDomain (identity : Word) (fab : SyncFabric r) (addresses : AddressMap r)
    (schedule : Schedule r s) :
    Except String (Installation r s) := do
  checkEpochs fab addresses schedule.epochs
  let ctx (i : BoardId r) (e : String) := s!"board {i.val}: {e}"
  let plans ← fab.members.mapM fun i => do
    return (i,← (layoutEpochs fab schedule.epochs i).mapError (ctx i))
  let code ← distribution fab addresses plans
  let images ← plans.mapM fun (i,p) => do
    return (i,← (compileMember fab i p (if i == fab.leader then code else [])).mapError (ctx i))
  return ⟨identity,fab,addresses,schedule,images⟩

def domainOf (fab : BroadcastPlan r) : Except String (SyncFabric r) :=
  if h : fab.destination.toNat < 65536 then
    let routes := Barrier.receivers fab
    if routes.isEmpty then pure (.single fab.master) else
      SyncFabric.ofRoutes fab.master routes ⟨fab.destination.toNat,h⟩ fab.tag fab.pulsePin
  else throw "invalid destination"

def compile (identity : Word) (fab : BroadcastPlan r) (addresses : AddressMap r)
    (schedule : Schedule r s) : Except String (Installation r s) := do
  compileDomain identity (← domainOf fab) addresses schedule

/-- Build the same structured source as Host once, before any binding. -/
def compileTemplate (identity : Word) (fab : BroadcastPlan r) (addresses : AddressMap r)
    (program : Builder r {schema := s} α) : Except String (α × Installation r s) := do
  let (result,schedule) ← Builder.prepare program fab.master fab.masterKind
  return (result,← compile identity fab addresses schedule)

structure Shot (inst : Installation r s) where
  private mk ::
  ticket : Ticket
  binding : Binding s
  positions : List (String × LogicalPosition)
  cursor : Duration
  origin : Duration
  duration : Duration
  vectors : List (Nat × List Word × List Word)

def Shot.request {inst : Installation r s} (shot : Shot inst) : Request :=
  ⟨shot.ticket,shot.vectors⟩

def Installation.bind (inst : Installation r s) (ticket : Ticket)
    (args : List (String × Template.Value)) : Except String (Shot inst) := do
  unless ticket.session.installation == inst.identity do throw "wrong template identity"
  let b ← s.bind args
  let vs := inst.images.map fun (i,im) =>
    let p := im.plan
    let xs := p.payload b
    (i.val,xs,xs ++ p.timers.toList.map (·.result b))
  let stamps := positions 0 (inst.schedule.bind b)
  let origin := inst.island.origin.eval b
  return ⟨ticket,b,stamps,inst.island.trace.cursor.eval b,origin,origin + inst.island.finish.eval b,vs⟩

private theorem keyed {α β : Type} {xs : List α} {ys : List (BoardId r × β)}
    (key : α → BoardId r) {f : α → Except String (BoardId r × β)}
    (spec : α → β → Prop)
    (produced : xs.mapM f = .ok ys)
    (keep : ∀ x y, f x = .ok y → y.1 = key x ∧ spec x y.2) :
    ys.map Prod.fst = xs.map key ∧ ∀ y ∈ ys, ∃ x ∈ xs, y.1 = key x ∧ spec x y.2 := by
  induction xs generalizing ys with
  | nil =>
    change Except.ok [] = _ at produced
    cases produced
    simp
  | cons x xs ih =>
    rw [List.mapM_cons] at produced
    obtain ⟨y,ok,rest⟩ := Block.bind_ok produced
    obtain ⟨tail,run,eq⟩ := Block.bind_ok rest
    cases eq
    obtain ⟨keys,all⟩ := ih run
    obtain ⟨eq,proof⟩ := keep x y ok
    refine ⟨by simp [keys,eq],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact ⟨x,.head _,eq,proof⟩
    obtain ⟨u,hu,a⟩ := all z h
    exact ⟨u,.tail _ hu,a⟩

private theorem unlabel {v : Except String α} {f : String → String} {y}
    (h : v.mapError f = .ok y) : v = .ok y := by
  cases v <;> cases h
  rfl


structure PlacedEpochs (fab : SyncFabric r) (es : Epochs r (Island r s)) (inst : Installation r s) : Prop where
  domain : inst.fabric = fab
  admission : checkEpochs fab inst.addresses es = .ok ()
  chain : inst.schedule.epochs = es
  members : inst.images.map Prod.fst = fab.members
  built : ∃ plans code, plans.map Prod.fst = fab.members ∧
    distribution fab inst.addresses plans = .ok code ∧
    ∀ y ∈ inst.images, ∃ p, (y.1,p) ∈ plans ∧ layoutEpochs fab es y.1 = .ok p ∧
      compileMember fab y.1 p (if y.1 == fab.leader then code else []) = .ok y.2

abbrev Installed (fab : SyncFabric r) (a : Island r s) (inst : Installation r s) :=
  PlacedEpochs fab (.last a) inst

theorem PlacedEpochs.island {fab : SyncFabric r} {a : Island r s} {inst : Installation r s}
    (d : Installed fab a inst) : inst.island = a := by rw [Installation.island,d.chain]

theorem installed_domain {id : Word} {fab : SyncFabric r} {addr : AddressMap r}
    {schedule : Schedule r s} {inst : Installation r s}
    (ok : compileDomain id fab addr schedule = .ok inst) :
    inst.identity = id ∧ inst.addresses = addr ∧ inst.schedule = schedule ∧
      PlacedEpochs fab schedule.epochs inst := by
  unfold compileDomain at ok
  obtain ⟨_,admission,ok⟩ := Block.bind_ok ok
  obtain ⟨plans,built,ok⟩ := Block.bind_ok ok
  obtain ⟨code,fanout,ok⟩ := Block.bind_ok ok
  obtain ⟨images,out,eq⟩ := Block.bind_ok ok
  cases eq
  obtain ⟨pk,entry⟩ := keyed _root_.id (fun i p => layoutEpochs fab schedule.epochs i = .ok p) built (by
    intro x y eq
    obtain ⟨z,h,rest⟩ := Block.bind_ok eq
    cases rest
    exact ⟨rfl,unlabel h⟩)
  rw [List.map_id] at pk
  obtain ⟨ik,linked⟩ := keyed Prod.fst (fun q im =>
      compileMember fab q.1 q.2 (if q.1 == fab.leader then code else []) = .ok im) out (by
    rintro ⟨i,p⟩ y eq
    obtain ⟨z,h,rest⟩ := Block.bind_ok eq
    cases rest
    exact ⟨rfl,unlabel h⟩)
  refine ⟨rfl,rfl,rfl,rfl,admission,rfl,ik.trans pk,plans,code,pk,fanout,?_⟩
  intro y hy
  obtain ⟨⟨i,p⟩,mem,hk,run⟩ := linked y hy
  obtain ⟨j,_,same,src⟩ := entry _ mem
  change i = j at same
  change y.1 = i at hk
  subst j i
  exact ⟨p,mem,src,run⟩

variable {id : Word} {addr : AddressMap r} {schedule : Schedule r s}
    {a : Island r s} {inst : Installation r s}

private theorem unit_loop {xs : List α}
    {f : α → PUnit → Except String (ForInStep PUnit)}
    (h : forIn xs PUnit.unit f = .ok y)
    (noBreak : ∀ i, f i PUnit.unit ≠ .ok (.done PUnit.unit)) :
    ∀ x ∈ xs, f x PUnit.unit = .ok (.yield PUnit.unit) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨v,first,rest⟩ := Block.bind_ok h
    cases v with
    | done => exact False.elim (noBreak _ first)
    | yield =>
      intro i mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact first
      · exact ih rest i later

theorem Installed.no_target {fab : SyncFabric r} (d : Installed fab a inst) (i : BoardId r)
    (absent : fab.participates i = false) : a.boards i = [] := by
  have check : checkDomain fab inst.addresses a = .ok () := d.admission
  unfold checkDomain at check
  dsimp only at check
  have master : decide (r.boards[fab.leader].kind = .master) = true := by
    apply Classical.byContradiction
    intro h
    rw [ite_eq_right h] at check
    contradiction
  rw [ite_eq_left master] at check
  obtain ⟨_,targets,_⟩ := Block.bind_ok check
  unfold checkTargets at targets
  obtain ⟨_,loop,_⟩ := Block.bind_ok targets
  have each := unit_loop loop (by
    intro j eq
    split at eq
    · split at eq <;> cases eq
    · split at eq
      all_goals
        obtain ⟨_,_,eq⟩ := Block.bind_ok eq
        try obtain ⟨_,_,eq⟩ := Block.bind_ok eq
        cases eq)
  specialize each i (by simp)
  simp [absent] at each
  split at each
  · assumption
  · cases each

theorem Installed.no_reservation {fab : SyncFabric r} (d : Installed fab a inst) (i : BoardId r)
    (absent : fab.participates i = false) {entry} (placed : a.Placed entry i) :
    a.reservations i = [] := by
  have empty := d.no_target i absent
  rw [placed.ordinary (by rw [empty]; rfl),empty];rfl

theorem Installed.first {fab : SyncFabric r} (d : Installed fab a inst) :
    ∃ im rest, inst.images = (fab.leader,im) :: rest := by
  have head : fab.members.head? = some fab.leader := by cases fab <;> rfl
  rw [← d.members,List.head?_map] at head
  cases h : inst.images with
  | nil => rw [h] at head; contradiction
  | cons y ys =>
    rw [h] at head
    exact ⟨y.2,ys,by rw [← (Option.some.inj head : y.1 = fab.leader)]⟩

theorem Installed.inactive {fab : SyncFabric r} (d : Installed fab a inst) (i : BoardId r)
    (absent : fab.participates i = false) :
    inst.image i = .error "inactive Onboard board" := by
  have h : inst.images.lookup i = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    simp only [bne_iff_ne]
    intro eq
    have mem : i ∈ fab.members := d.members ▸ List.mem_map.mpr ⟨p,hp,eq.symm⟩
    exact Bool.noConfusion (absent.symm.trans ((fab.mem_members i).mp mem))
  unfold Installation.image
  rw [h]
  rfl

theorem Installed.active {fab : SyncFabric r} (d : Installed fab a inst) (i : BoardId r)
    (here : fab.participates i) :
    ∃ im, inst.image i = .ok im ∧ (i,im) ∈ inst.images := by
  have mem := (fab.mem_members i).mpr here
  rw [← d.members] at mem
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
  unfold Installation.image
  cases h : inst.images.lookup i with
  | none =>
    have bad := List.lookup_eq_none_iff.mp h p hp
    simp [eq] at bad
  | some im =>
    obtain ⟨xs,ys,split,_⟩ := List.lookup_eq_some_iff.mp h
    exact ⟨im,rfl,by rw [split]; simp⟩

theorem installed {fab : BroadcastPlan r} (ok : compile id fab addr schedule = .ok inst) :
    inst.identity = id ∧ inst.addresses = addr ∧ domainOf fab = .ok inst.fabric ∧
      inst.schedule = schedule ∧ PlacedEpochs inst.fabric schedule.epochs inst := by
  unfold compile at ok
  obtain ⟨domain,chosen,built⟩ := Block.bind_ok ok
  obtain ⟨tag,addresses,last,proof⟩ := installed_domain built
  exact ⟨tag,addresses,by rw [proof.domain,chosen],last,by rw [proof.domain];exact proof⟩

theorem installed_template {fab : BroadcastPlan r} {p : Builder r {schema := s} α} {v}
    (ok : compileTemplate id fab addr p = .ok (v,inst)) :
    inst.identity = id ∧ inst.addresses = addr ∧ domainOf fab = .ok inst.fabric ∧
    ∃ tree q, p.run = .ok (v,tree) ∧
      Program.compile fab.master fab.masterKind tree.epochs = .ok q ∧
      inst.schedule = q ∧ PlacedEpochs inst.fabric q.epochs inst := by
  unfold compileTemplate at ok
  obtain ⟨⟨out,q⟩,made,tail⟩ := Block.bind_ok ok
  obtain ⟨_,compiled,result⟩ := Block.bind_ok tail
  cases result
  obtain ⟨tag,adr,domain,last,proof⟩ := installed compiled
  unfold Builder.prepare at made
  obtain ⟨⟨z,tree⟩,built,done⟩ := Block.bind_ok made
  obtain ⟨_,planned,eq⟩ := Block.bind_ok done
  cases eq
  exact ⟨tag,adr,domain,_,_,built,planned,last,proof⟩

def Plan.values (p : Plan s) (b : Binding s) := p.payload b ++ p.timers.toList.map (·.result b)

theorem bind_complete {t : Ticket} {args} {b : Binding s}
    (id : t.session.installation = inst.identity) (valid : s.bind args = .ok b) :
    ∃ shot : Shot inst, inst.bind t args = .ok shot ∧ shot.binding = b := by
  simp only [Installation.bind,id,beq_self_eq_true,↓reduceIte]
  simp [valid,bind,Except.bind,pure,Except.pure]

theorem bound {t : Ticket} {args} {shot : Shot inst}
    (ok : inst.bind t args = .ok shot) :
    t.session.installation = inst.identity ∧ shot.ticket = t ∧ s.bind args = .ok shot.binding ∧
    shot.vectors = inst.images.map (fun (i,im) =>
      (i.val,im.plan.payload shot.binding,im.plan.values shot.binding)) ∧
    shot.origin = inst.island.origin.eval shot.binding ∧
    shot.cursor = inst.island.trace.cursor.eval shot.binding ∧
    shot.duration = shot.origin + inst.island.finish.eval shot.binding := by
  unfold Installation.bind at ok
  split at ok <;> try contradiction
  obtain ⟨b,hb,eq⟩ := Block.bind_ok ok
  cases eq
  exact ⟨eq_of_beq (by assumption),rfl,hb,rfl,rfl,rfl,rfl⟩

/-- Binding preserves every source epoch and its local stamps. Neither
wakes nor repeat serials are inputs to the symbolic schedule. -/
theorem template_timeline {fab : BroadcastPlan r} {p : Builder r {schema := s} α} {v}
    (ok : compileTemplate id fab addr p = .ok (v,inst))
    {ticket args} {shot : Shot inst} (loaded : inst.bind ticket args = .ok shot) :
    ∃ tree, p.run = .ok (v,tree) ∧
      ((inst.schedule.bind shot.binding).map BoundIsland.trace = tree.timeline shot.binding 0 0) ∧
      shot.positions = positions 0 (inst.schedule.bind shot.binding) ∧ shot.ticket = ticket := by
  obtain ⟨_,_,_,tree,q,built,planned,eq,_⟩ := installed_template ok
  refine ⟨tree,built,?_,?_,(bound loaded).2.1⟩
  · rw [eq]
    exact Program.compile_timeline tree planned _
  · unfold Installation.bind at loaded
    split at loaded <;> try contradiction
    obtain ⟨_,_,h⟩ := Block.bind_ok loaded
    cases h
    rfl

/-- A complete snapshot at any epoch entrance supplies each prepared
timer, independent of the previous arrival times. -/
theorem Plan.timer_ready (p : Plan s) (b : Binding s) (u : CoreState)
    (ready : readyValues u (p.values b).length = some (p.values b))
    (j : Fin p.timers.size) :
    readTcs u (window (p.inputs.size+j.val)) = some (p.timers[j].result b) ∧
    ((p.timers[j].result b).toNat : Int) = (p.timers[j].delay.eval b).cycles := by
  refine ⟨?_,(p.timers[j].exact b).2⟩
  have h := handoff ready (p.inputs.size+j.val) (by simp [Plan.values,Plan.payload])
  simpa [Plan.values,Plan.payload,List.getElem_append_right] using h

end Pipeline.RTMQ.Onboard
