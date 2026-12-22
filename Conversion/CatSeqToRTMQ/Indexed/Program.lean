import Conversion.CatSeqToRTMQ.Indexed.Rwg
import Conversion.CatSeqToRTMQ.Func.Operands
import RTMQ.Analysis.LocalObservation

namespace CatSeq.CompileM
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

open RTMQ Internal RTProgramCompiler

private def gpioEffects (i : BoardId rig) (k : BoardKind) (mask : Word) : List (WireEndpoint rig) :=
  (List.range (gpioPinCount k)).filterMap fun p =>
    let hit := match k with
      | .rsp => mask &&& (0x30 <<< (8*p)) != 0
      | _ => mask.getLsbD p
    if hit then some (.output i p) else none

private def boardEffects (i : BoardId rig) : (k : BoardKind) → BoardOp k → List (WireEndpoint rig)
  | .master, .ttlWrite mask _ => gpioEffects i .master mask
  | .rwg caps, .ttlWrite mask _ => gpioEffects i (.rwg caps) (mask.zeroExtend 32)
  | .rsp, .extDio mask _ => gpioEffects i .rsp mask
  | .rwg _, .rwgStage idx _ => [.generator i idx]
  | .rwg _, .rwgCommit _ _ marks _ => (List.finRange 4).filterMap fun p =>
    if marks.getLsbD p.val then some (.output i p.val) else none
  | .rsp, .extAdc _ => [.output i 38]
  | .rsp, .extDds _ => [.output i 39]
  | .rsp, .servo ch .. => [.servo i ch]
  | .rsp, .dacInp ch _ => [.output i (32+ch.val)]
  | _, _ => []

private def inferredEffects (i : BoardId rig) (fs : Array (RTFunc rig.boards[i].kind))
    (root : Nat) (known : Nat → List (WireEndpoint rig)) := Id.run do
  let mut pending := #[root]
  let mut endpoints : List (WireEndpoint rig) := []
  for n in [:fs.size] do
    let some id := pending[n]? | break
    let some fn := fs[id]? | break
    endpoints := known id ++ endpoints
    for block in fn.blocks do
      for stmt in block.body do
        match stmt with
        | .writeRwgToneData spec => endpoints := .generator i spec.sbg :: endpoints
        | .writeGpioReg mask _ => endpoints := gpioEffects i rig.boards[i].kind mask ++ endpoints
        | .writeRspDacReg ch _ => endpoints := .output i (32 + ch.val) :: endpoints
        | .stageRows rows =>
          for w in rows do endpoints := .generator i w.lane :: endpoints
        | .peripheralPart op _ _ .issue | .peripheral op _ => endpoints := boardEffects i _ op ++ endpoints
        | _ => pure ()
    for child in RTFuncCallees fn do
      unless pending.contains child do pending := pending.push child
  return endpoints

def defSubroutine (i : BoardId rig) (fn : RTFunc rig.boards[i].kind)
    (clobbers : List (WireEndpoint rig) := []) :
    CompileM rig (Subroutine rig) := do
  let s ← get
  let env := s.env i
  let id := env.functions.size
  let updated := {env with functions := env.functions.push fn}
  let library ← match h : compileRTFunc updated.functions 0 env.entryStk env.callerWidth with
    | none => throw "invalid subroutine library"
    | some lib => pure (⟨lib,h⟩ : CachedLibrary updated)
  let clobbers := (clobbers ++ inferredEffects i updated.functions id (s.effects i)).eraseDups
  let service ← liftM (LocalService.extract i updated library id clobbers)
  set {s with env := fun j => if h : i = j then h ▸ updated else s.env j,
              compiled := fun j => by
                by_cases h : i = j
                · subst j
                  simp only [↓reduceDIte]
                  exact some library
                · simp only [h, ↓reduceDIte]
                  exact s.compiled j,
              services := fun j n => if i == j && id == n then some service else s.services j n}
  return ⟨i, id, clobbers, []⟩

/-- Provider-side code for region alignment and publication. A preloaded
    library alone does not authorize calls without a service registration. -/
def registeredCode (i : BoardId rig) (id : Nat) : CompileM rig (FuncCode rig.boards[i].kind) := do
  let s ← get
  let codes ← match s.compiled i with
    | some lib => pure lib.val.functions
    | none => do
      let cfg := s.env i
      match h : compileRTFunc cfg.functions 0 cfg.entryStk cfg.callerWidth with
      | none => throw "invalid subroutine library"
      | some lib =>
        let code : CachedLibrary cfg := ⟨lib,h⟩
        set {s with compiled := fun j => if he : i = j then he ▸ some code else s.compiled j}
        pure lib.functions
  let some code := codes[id]? | throw "unregistered subroutine"
  return code

def Subroutine.service (callee : Subroutine rig) : CompileM rig (LocalService rig) := do
  let some service := (← get).services callee.board callee.id | throw "unregistered subroutine"
  return service

/-- Re-establish PDM selectors with protected-port admission. -/
private def publishPdm (i : BoardId rig) (c : CallBoundary) (v : Word)
    (ports : List (Fin 4)) : CompileM rig Unit := do
  for p in ports do
    let e := WireEndpoint.rwgPdm i p
    require (!(← get).rf.resident.contains e || c.preservesOpen[p])
      "subroutine switches a protected RF port"
    let src := v.extractLsb' (4*p.val) 3
    update e fun w => {w with pdmSource := some src}

/-- A declared effect keeps the provider's ordered PDM observations when available. -/
def projectedEffect (contract source : Option Observation.LocalEffect) : Option Observation.LocalEffect :=
  match contract, source with
    | none, none => none
    | none, some source => some source
    | some effect, none => some effect  -- live inputs require an explicit contract
    | some effect, some source => some fun t obs =>
      let out := effect t obs
      match (source t obs).rf with
      | none => out
      | some src => {out with rf := out.rf.map fun rf =>
          {rf with pdm := src.pdm, pdmRev := src.pdmRev}}

private def runContract (callee : Subroutine rig) (args : List Word)
    (contract : Option Observation.LocalEffect) (pdmInput : Word × Word)
    (sourceEnd : Option Anchor)
    (projection : Option {m : RTDefinition.Member rig // m.handle = callee}) : CompileM rig Unit := do
  let i := callee.board
  let service ← callee.service
  let sig := service.signature
  let some iso := sig.iso | throw "subroutine must have a fixed duration"
  require (args.length == sig.inputs.val) "wrong subroutine argument count"
  for p in callee.protectedPorts do protectPort i p (.keepNominal .zero none)
  let c := iso.boundary
  -- The provider already fixed the placement of every observable edge.
  let some projected := projectedEffect contract (service.observe.bind (· args))
    | throw "no deterministic local observation for these arguments"
  site i 0 (.callIso callee.id args projected) (boundary := c) (occupancy := iso.roundtrip sig.leaf) (pdmInput := pdmInput)
  let bounds := projection.elim [] (·.val.ampBounds)
  modify fun s => {s with rf.uses := s.rf.uses.called i c.preservesOpen service.clobbers bounds}
  match sourceEnd with
  | some cursor => modify fun s => {s with cursor}
  | none => Core.wait ⟨iso.roundtrip sig.leaf⟩
  invalidate (service.clobbers.filter fun ep => !(ep matches .servo ..)) (SbgLatch.keys i c.phaseArmed)
  commitServo i c.servoWrites (projection.elim [] (·.val.requests))
  if let some v := c.finalPdm then
    publishPdm i c v (List.finRange 4)

def runIsoSubroutine (callee : Subroutine rig) (args : List Word := [])
    (effect : Nat → IslandObservation → IslandObservation := fun _ s => s)
    (pdmInput : Word × Word := (0,0)) : CompileM rig Unit :=
  runContract callee args (some effect) pdmInput none none

/-- A rigid CALL with a source-derived observation for register-valued local operations. -/
def runLocalSubroutine (callee : Subroutine rig) (args : List Word := [])
    (pdmInput : Word × Word := (0,0))
    (projection : Option ({m : RTDefinition.Member rig // m.handle = callee} × Anchor) := none) :
    CompileM rig Unit :=
  runContract callee args none pdmInput (projection.map Prod.snd) (projection.map Prod.fst)

abbrev callSubroutine {rig} := @runIsoSubroutine rig

variable {r : Rig} {s t : SeqState r} {e : WireEndpoint r}

private theorem bind_run {α β : Type} {x : CompileM r α} {f : α → CompileM r β} {v}
    (ok : (x >>= f).run s = .ok (v,t)) :
    ∃ y u, x.run s = .ok (y,u) ∧ (f y).run u = .ok (v,t) := by
  change ((x.run s).bind fun p => (f p.1).run p.2) = _ at ok
  cases h : x.run s with
  | error _ => rw [h] at ok; contradiction
  | ok a => rw [h] at ok;exact ⟨a.1,a.2,rfl,ok⟩

private theorem bind_of_run {α β : Type} {x : CompileM r α} {f : α → CompileM r β} {v y u}
    (a : x.run s = .ok (y,u)) (b : (f y).run u = .ok (v,t)) :
    (x >>= f).run s = .ok (v,t) := by
  change ((x.run s).bind fun p => (f p.1).run p.2) = _
  rw [a];exact b

private theorem wire_ok (ok : (wire e).run s = .ok (a,t)) : t = s ∧ a = (s.shadow.lookup e).getD {} := by
  unfold wire at ok
  obtain ⟨_,_,get,hw⟩ := bind_run ok
  cases get
  obtain ⟨_,_,check,hw⟩ := bind_run hw
  change ((checkAccess s.latest Anchor.before s.cursor e).bind fun a => Except.ok (a,_)) = _ at check
  cases h : checkAccess s.latest Anchor.before s.cursor e <;> rw [h] at check
  · contradiction
  cases check;cases hw;exact ⟨rfl,rfl⟩

private theorem update_ok {f} (ok : (update e f).run s = .ok ((),t)) :
    t.shadow = s.shadow.insert e (f ((s.shadow.lookup e).getD {})) ∧
      t.cursor = s.cursor ∧ t.sites = s.sites ∧ t.rf.resident = s.rf.resident := by
  unfold update at ok
  obtain ⟨w,u,hw,ok⟩ := bind_run ok
  obtain ⟨rfl,rfl⟩ := wire_ok hw
  cases ok
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Physical aliases of a clobbered tone lose the whole shadow, including
the SBG selection and cached coefficients. Retain reset hazards separately. -/
private theorem invalidated {xs : List (WireEndpoint r)} {armed : List Nat}
    (ok : (invalidate xs armed).run s = .ok ((),t)) :
    t.cursor = s.cursor ∧ t.sites = s.sites ∧ t.rf.resident = s.rf.resident ∧
    ∀ j, t.shadow.lookup j =
      if j.physicalKey ∈ xs.map WireEndpoint.physicalKey then some (WireState.invalidated armed j.physicalKey) else s.shadow.lookup j := by
  induction xs generalizing s with
  | nil =>
    cases ok
    exact ⟨rfl,rfl,rfl,by simp⟩
  | cons e xs ih =>
    change (update e (fun _ => WireState.invalidated armed e.physicalKey) >>= fun _ => invalidate xs armed).run s = _ at ok
    obtain ⟨_,u,h,k⟩ := bind_run ok
    obtain ⟨insert,cc,ss,hp⟩ := update_ok h
    obtain ⟨cursor,sites,tp,lookup⟩ := ih k
    refine ⟨cursor.trans cc,sites.trans ss,tp.trans hp,?_⟩
    intro j
    rw [lookup,insert,List.map_cons]
    by_cases eq : e.physicalKey = j.physicalKey
    · have same (m : RigShadow r) : m.lookup j = m.lookup e := by
        unfold EndpointMap.lookup
        rw [eq]
      simp [same,EndpointMap.lookup_insert,eq]
    · simp [EndpointMap.lookup_insert_ne _ _ _ _ eq,Ne.symm eq]


private theorem require_ok {cond : Bool} {msg} (ok : (CompileM.require cond msg).run s = .ok ((),t)) :
    cond = true ∧ t = s := by
  unfold CompileM.require at ok
  split at ok
  · cases ok;exact ⟨by assumption,rfl⟩
  · contradiction

private theorem servo_ok {i : BoardId r} {xs}
    (ok : (applyServo i xs).run s = .ok ((),t)) :
    t.cursor = s.cursor ∧ t.sites = s.sites ∧ t.rf.resident = s.rf.resident ∧
    ServoSteps i s.shadow xs t.shadow ∧
    ∀ j, (∀ ch, (WireEndpoint.servo i ch).physicalKey ≠ j.physicalKey) →
      t.shadow.lookup j = s.shadow.lookup j := by
  induction xs generalizing s with
  | nil => cases ok;exact ⟨rfl,rfl,rfl,.nil _,fun _ _ => rfl⟩
  | cons x xs ih =>
    unfold applyServo at ok
    simp only [List.forIn_cons] at ok
    obtain ⟨y,u,h,g⟩ := bind_run ok
    cases g
    obtain ⟨_,mid,step,rest⟩ := bind_run h
    obtain ⟨_,s₁,v,s2⟩ := bind_run step
    obtain ⟨_,s₂,g1,s3⟩ := bind_run s2
    obtain ⟨_,s₃,edit,s4⟩ := bind_run s3
    cases s4
    obtain ⟨e1,read⟩ := wire_ok v
    obtain ⟨ready,e2⟩ := require_ok g1
    subst s₂ s₁
    obtain ⟨map,clock,sites,pp⟩ := update_ok edit
    obtain ⟨c,z,pt,steps,tail⟩ := ih (s := mid) (by
      unfold applyServo
      exact bind_of_run rest rfl)
    refine ⟨c.trans clock,z.trans sites,pt.trans pp,?_,fun j ne => by rw [tail _ ne,map,EndpointMap.lookup_insert_ne _ _ _ _ (ne _)]⟩
    rw [map] at steps
    subst_vars
    exact .step _ rfl ready steps

private theorem committed {i : BoardId r} {xs requests}
    (ok : (commitServo i xs requests).run s = .ok ((),t)) :
    t.cursor = s.cursor ∧ t.sites = s.sites ∧ t.rf.resident = s.rf.resident ∧
    ServoSteps i s.shadow xs t.shadow ∧
    ∀ j, (∀ ch, (WireEndpoint.servo i ch).physicalKey ≠ j.physicalKey) →
      t.shadow.lookup j = s.shadow.lookup j := by
  change (recordFeedback s i xs requests).bind _ = _ at ok
  cases eq : recordFeedback s i xs requests with
  | error => rw [eq] at ok; contradiction
  | ok log =>
    rw [eq] at ok
    exact servo_ok (s := {s with feedback := log}) ok

private theorem publish_ok {i : BoardId r} {c v ports}
    (ok : (publishPdm i c v ports).run s = .ok ((),t)) :
    t.cursor = s.cursor ∧ t.sites = s.sites ∧ t.rf.resident = s.rf.resident ∧
      (∀ p ∈ ports, s.rf.resident.contains (.rwgPdm i p) → c.preservesOpen[p] = true) ∧
      (∀ j, (∀ p ∈ ports, (WireEndpoint.rwgPdm i p).physicalKey ≠ j.physicalKey) →
        t.shadow.lookup j = s.shadow.lookup j) ∧
      (∀ p ∈ ports, (t.shadow.lookup (.rwgPdm i p)).bind WireState.pdmSource =
        some (v.extractLsb' (4*p.val) 3)) := by
  induction ports generalizing s with
  | nil => cases ok;exact ⟨rfl,rfl,rfl,by simp,fun _ _ => rfl,by simp⟩
  | cons p ports ih =>
    unfold publishPdm at ok
    simp only [List.forIn_cons] at ok
    obtain ⟨_,_,h,g⟩ := bind_run ok
    cases g
    obtain ⟨_,mid,step,rest⟩ := bind_run h
    obtain ⟨_,_,get,r1⟩ := bind_run step
    obtain ⟨_,u,g1,r2⟩ := bind_run r1
    obtain ⟨_,_,edit,r3⟩ := bind_run r2
    cases r3
    obtain ⟨admitPort,e1⟩ := require_ok g1
    subst u
    cases get
    obtain ⟨map,clock,sites,pp⟩ := update_ok edit
    obtain ⟨c,z,pt,allowed,tail,written⟩ := ih (s := mid) (by
      unfold publishPdm;exact bind_of_run rest rfl)
    refine ⟨c.trans clock,z.trans sites,pt.trans pp,?_,?_,?_⟩
    · intro q h mem
      rcases List.mem_cons.mp h with rfl | rest
      · simpa [mem] using admitPort
      · exact allowed _ rest (pp ▸ mem)
    · intro j ne
      rw [tail _ (fun q h => ne q (by simp [h])),map,EndpointMap.lookup_insert_ne _ _ _ _ (ne p (by simp))]
    · intro q h
      by_cases inTail : q ∈ ports
      · exact written q inTail
      obtain rfl := (List.mem_cons.mp h).resolve_right inTail
      have apart : ∀ j ∈ ports, (WireEndpoint.rwgPdm i j).physicalKey ≠
          (WireEndpoint.rwgPdm i q).physicalKey := by
        intro j hj eq
        cases WireEndpoint.key_injective (x := .rwgPdm i j) (y := .rwgPdm i q) eq
        contradiction
      rw [tail _ apart,map,EndpointMap.lookup_insert]
      rfl


private theorem seed {i : BoardId r} {p}
    (ok : (protectPort i p (.keepNominal .zero none)).run s = .ok ((),t)) :
    t.cursor = s.cursor ∧ t.sites = s.sites ∧ t.label = s.label ∧
    (∀ e, s.rf.resident.contains e → t.rf.resident.contains e) ∧
    (∀ e, (s.shadow.lookup e = none → ¬s.rf.resident.contains e → ∀ q ∈ [p], (WireEndpoint.rwgPdm i q).physicalKey ≠ e.physicalKey) →
      t.shadow.lookup e = s.shadow.lookup e) ∧
    (∀ q ∈ [p], t.rf.resident.contains (.rwgPdm i q)) := by
  unfold protectPort at ok
  simp only [show (RfSafetyMode.keepNominal .zero none == .muteOnStop) = false from rfl,
    Bool.false_eq_true, ite_false] at ok
  obtain ⟨_,_,get,h⟩ := bind_run ok
  cases get
  split at h
  · rename_i hit
    cases h
    exact ⟨rfl,rfl,rfl,fun _ h => h,fun _ _ => rfl,by simpa using hit⟩
  split at h <;> obtain ⟨_,_,guard,done⟩ := bind_run h <;> cases done <;>
    cases (require_ok guard).2
  all_goals
    refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
    · intro e mem
      by_cases eq : (WireEndpoint.rwgPdm i p).physicalKey = e.physicalKey
      · simp [← eq,EndpointMap.contains,EndpointMap.insert,EndpointIndex.find_put]
      · simpa [EndpointMap.contains,EndpointMap.insert,EndpointIndex.find_put_ne _ _ _ _ eq] using mem
    · intro e ne
      dsimp
      split
      · rfl
      · rename_i absent
        apply EndpointMap.lookup_insert_ne
        intro eq
        apply ne _ _ p (by simp) eq
        · unfold EndpointMap.lookup at *
          rw [← eq]
          simpa using absent
        · unfold EndpointMap.contains
          rw [← eq]
          assumption
    · simp [EndpointMap.contains,EndpointMap.insert,EndpointIndex.find_put]

private theorem ports_ok {i : BoardId r} {ports : List (Fin 4)} {z : PUnit}
    (ok : (forIn ports PUnit.unit (fun p _ => do
      protectPort i p (.keepNominal .zero none)
      pure (.yield PUnit.unit)) : CompileM r PUnit).run s = .ok (z,t)) :
    t.cursor = s.cursor ∧ t.sites = s.sites ∧ t.label = s.label ∧
    (∀ e, s.rf.resident.contains e → t.rf.resident.contains e) ∧
    (∀ e, (s.shadow.lookup e = none → ¬s.rf.resident.contains e → ∀ q ∈ ports, (WireEndpoint.rwgPdm i q).physicalKey ≠ e.physicalKey) →
      t.shadow.lookup e = s.shadow.lookup e) ∧
    (∀ q ∈ ports, t.rf.resident.contains (.rwgPdm i q)) := by
  induction ports generalizing s with
  | nil => cases ok;exact ⟨rfl,rfl,rfl,fun _ h => h,fun _ _ => rfl,by simp⟩
  | cons p ports ih =>
    simp only [List.forIn_cons] at ok
    obtain ⟨_,mid,step,rest⟩ := bind_run ok
    obtain ⟨_,_,guard,g⟩ := bind_run step
    cases g
    obtain ⟨a,b,c,grow,keep,single⟩ := seed guard
    obtain ⟨d,e,f,more,frame,all⟩ := ih (s := mid) rest
    refine ⟨d.trans a,e.trans b,f.trans c,fun j hit => more _ (grow j hit),?_,?_⟩
    · intro j ne
      have same := keep j (by
        intro h untouched
        simpa using ne h untouched p (by simp))
      rw [frame j (by
        intro h un q hq
        exact ne (same ▸ h) (fun hit => un (grow j hit)) q (by simp [hq])),same]
    · intro j h
      rcases List.mem_cons.mp h with rfl | tail
      · exact more _ (single j (by simp))
      · exact all _ tail


private theorem final_ok {i : BoardId r} {c : CallBoundary}
    (ok : (match c.finalPdm with
      | some v => publishPdm i c v (List.finRange 4)
      | _ => pure () : CompileM r Unit).run s = .ok ((),t)) :
    t.cursor = s.cursor ∧ t.sites = s.sites ∧ t.rf.resident = s.rf.resident ∧
      (∀ j, (c.finalPdm = none ∨ ∀ p, (WireEndpoint.rwgPdm i p).physicalKey ≠ j.physicalKey) →
        t.shadow.lookup j = s.shadow.lookup j) ∧
      (∀ v, c.finalPdm = some v → ∀ p,
        (s.rf.resident.contains (.rwgPdm i p) → c.preservesOpen[p] = true) ∧
        (t.shadow.lookup (.rwgPdm i p)).bind WireState.pdmSource = some (v.extractLsb' (4*p.val) 3)) := by
  split at ok
  · rename_i value eq
    obtain ⟨c1,c2,pt,allowed,tail,fill⟩ := publish_ok ok
    refine ⟨c1,c2,pt,fun j ne => tail j (fun p _ => (ne.resolve_left (by simp [eq])) p),?_⟩
    intro v h p
    cases Option.some.inj (eq.symm.trans h)
    exact ⟨allowed p (by simp),fill p (by simp)⟩
  · cases ok
    exact ⟨rfl,rfl,rfl,fun _ _ => rfl,by intro v e;grind⟩

abbrev Drops (service : LocalService r) (e : WireEndpoint r) :=
  e.physicalKey ∈ (service.clobbers.filter fun ep => !(ep matches .servo ..)).map WireEndpoint.physicalKey

structure Published (s t : SeqState r) (callee : Subroutine r) (args : List Word)
    (input : Word × Word) (stop : Option Anchor) (contract : Option Observation.LocalEffect) : Prop where
  effect : ∃ service iso effect,
    s.services callee.board callee.id = some service ∧
    service.signature.iso = some iso ∧ service.signature.inputs.val = args.length ∧
    projectedEffect contract (service.observe.bind (· args)) = some effect ∧
    t.sites callee.board =
      ⟨s.cursor,0,.callIso callee.id args effect,s.label,none,fun _ => false,
        iso.boundary,iso.roundtrip service.signature.leaf,input,0⟩ :: s.sites callee.board ∧
    (∀ j, callee.board ≠ j → t.sites j = s.sites j) ∧
    t.cursor = stop.getD ⟨s.cursor.b+iso.roundtrip service.signature.leaf⟩ ∧
    (∀ e, (∀ ch, (WireEndpoint.servo callee.board ch).physicalKey ≠ e.physicalKey) →
      (s.shadow.lookup e = none → ¬s.rf.resident.contains e →
        ∀ p ∈ callee.protectedPorts, (WireEndpoint.rwgPdm callee.board p).physicalKey ≠ e.physicalKey) →
      (iso.boundary.finalPdm = none ∨
        ∀ p, (WireEndpoint.rwgPdm callee.board p).physicalKey ≠ e.physicalKey) →
      t.shadow.lookup e = if Drops service e then some (WireState.invalidated
        (SbgLatch.keys callee.board iso.boundary.phaseArmed) e.physicalKey) else s.shadow.lookup e) ∧
    (∀ e, Drops service e →
      (∀ ch, (WireEndpoint.servo callee.board ch).physicalKey ≠ e.physicalKey) →
      (iso.boundary.finalPdm = none ∨
        ∀ p, (WireEndpoint.rwgPdm callee.board p).physicalKey ≠ e.physicalKey) →
      t.shadow.lookup e = some (WireState.invalidated
        (SbgLatch.keys callee.board iso.boundary.phaseArmed) e.physicalKey)) ∧
    (∃ before after, ServoSteps callee.board before iso.boundary.servoWrites after ∧
      ∀ ch, before.lookup (.servo callee.board ch) = s.shadow.lookup (.servo callee.board ch) ∧
        t.shadow.lookup (.servo callee.board ch) = after.lookup (.servo callee.board ch)) ∧
    (∀ v, iso.boundary.finalPdm = some v → ∀ p,
      ((s.rf.resident.contains (.rwgPdm callee.board p) ∨ p ∈ callee.protectedPorts) →
        iso.boundary.preservesOpen[p] = true) ∧
      (t.shadow.lookup (.rwgPdm callee.board p)).bind WireState.pdmSource =
        some (v.extractLsb' (4*p.val) 3))

private theorem apart {i : BoardId r} {p ch} :
    (WireEndpoint.rwgPdm i p).physicalKey ≠ (WireEndpoint.servo i ch).physicalKey := by
  simp [WireEndpoint.physicalKey,WireEndpoint.key]
  omega

private theorem live {i : BoardId r} {ch} {svc : LocalService r} :
    ¬ Drops svc (.servo i ch) := by
  intro hit
  obtain ⟨e,he,eq⟩ := List.mem_map.mp hit
  obtain ⟨_,allowed⟩ := List.mem_filter.mp he
  cases e <;> simp [WireEndpoint.physicalKey,WireEndpoint.key] at eq allowed <;> try omega
  rename_i b src _
  cases src <;> simp at eq <;> omega

private theorem publishedContract {callee : Subroutine r} {args input stop contract projection}
    (ok : (runContract callee args contract input stop projection).run s = .ok ((),t)) :
    Published s t callee args input stop contract := by
  unfold runContract at ok
  obtain ⟨service,u,svc,h⟩ := bind_run ok
  unfold Subroutine.service at svc
  obtain ⟨_,_,get,lookup⟩ := bind_run svc
  cases get
  split at lookup
  · rename_i recd
    cases lookup
    dsimp only at h
    split at h
    · rename_i iso cost
      obtain ⟨_,orig,guard,h1⟩ := bind_run h
      obtain ⟨_,mid,ports,h2⟩ := bind_run h1
      have ⟨size,init⟩ := require_ok guard
      subst orig
      obtain ⟨cc,ss,label,grows,seeded,portsSet⟩ := ports_ok ports
      split at h2 <;> try contradiction
      · rename_i eff obs
        obtain ⟨_,_,issued,record⟩ := bind_run h2
        cases issued
        obtain ⟨_,_,step,h4⟩ := bind_run record
        cases step
        refine ⟨service,iso,eff,recd,cost,(eq_of_beq size).symm,obs,?_⟩
        cases stop <;>
          obtain ⟨_,z,walk,h5⟩ := bind_run h4 <;>
          obtain ⟨_,a,drop,h6⟩ := bind_run h5 <;>
          obtain ⟨_,b,servo,h7⟩ := bind_run h6 <;>
          obtain ⟨tc,ts,itp,inv⟩ := invalidated drop <;>
          obtain ⟨sc,st,stp,steps,safe⟩ := committed servo
        case' none =>
          unfold Core.wait at walk
          obtain ⟨_,_,valid,edit⟩ := bind_run walk
          cases edit
          cases (require_ok valid).2
        case' some => cases walk
        all_goals
          obtain ⟨clock,sites,pt,keep,pdm⟩ := final_ok (c := iso.boundary) (i := callee.board) h7
          refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
          · rw [sites,st,ts]
            simp [cc,ss,label]
          · intro j ne
            rw [sites,st,ts]
            simp [ne,ss]
          · rw [clock,sc,tc]
            simp [cc]
          · intro e sev untouched port
            rw [keep _ port,safe _ sev,inv]
            dsimp only
            rw [seeded e untouched]
          · intro e hit sev port
            rw [keep _ port,safe _ sev,inv]
            unfold Drops at hit
            split
            · rfl
            · exact absurd hit (by assumption)
          · refine ⟨_,_,steps,fun ch => ⟨?_,?_⟩⟩
            · rw [inv]
              dsimp only
              rw [seeded _ (fun _ _ _ _ => apart)]
              exact ite_eq_right (live (svc := service))
            · exact keep _ (.inr (fun _ => apart))
          · intro v hv p
            refine ⟨fun known => (pdm v hv p).1 ?_,(pdm v hv p).2⟩
            rw [stp,itp]
            exact known.elim (grows _) (portsSet p)
    · contradiction
  · contradiction

theorem published {callee : Subroutine r} {args input projection}
    (ok : (runLocalSubroutine callee args input projection).run s = .ok ((),t)) :
    Published s t callee args input (projection.map Prod.snd) none :=
  publishedContract ok

theorem publishedIso {callee : Subroutine r} {args input effect}
    (ok : (runIsoSubroutine callee args effect input).run s = .ok ((),t)) :
    Published s t callee args input none (some effect) :=
  publishedContract ok

end CatSeq.CompileM
