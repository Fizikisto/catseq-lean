import Conversion.CatSeqToRTMQ.Device.LocalPlacement
import Conversion.CatSeqToRTMQ.Device.Resolution
import Conversion.CatSeqToRTMQ.Func.Call

namespace CatSeq
open RTMQ
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

namespace RTDefinition

private def argsFor (p : CallRegions r) (i : BoardId r) (out : List RtExpr) :=
  let deps := (allRegions p).flatMap fun t => (boardEvents t i).flatMap fun e => e.payload.deps
  let used := (deps ++ p.branch.toList.map BranchRegions.condition ++ out).flatMap RtExpr.inputs
  (List.finRange 8).filter used.contains

open Placement

private def stageOf : (k : BoardKind) → RTStmt k → Option (Fin 128 × SbgLatch)
  | .rwg _, .peripheral (.rwgStage idx t) _ =>
    some (idx,SbgLatch.ofControls t.fte t.ape)
  | .rwg _, .writeRwgToneData t =>
    some (t.sbg,SbgLatch.ofControls t.fteBase t.apeBase)
  | _, _ => none

abbrev Material (k : BoardKind) := List (RTStmt k) × VReg

def clock : Device.Clock Int := Device.Clock.concrete (fun t d => t - d) id

def attach (x : Device.Row Int (Material k) k) : Except String (Packet k) := do
  let .peripheral op := x.timed.payload | throw "unexpected CALL in leaf projection"
  let (_,dst) := x.attachments.getLast x.present
  let pre := x.attachments.flatMap Prod.fst
  if x.timed.desired < 0 then throw "negative peripheral target time"
  else return ⟨x.timed.desired.toNat,x.timed.delay,x.label,x.timed.channel,pre,
    .peripheral op dst,x.pdmMask⟩

def atIssue (p : Packet k) : Int := p.tick - (p.delay : Int)

-- Both List.merge and its tail-recursive version use well-founded
-- recursion. Fold structurally so closed CALL proofs reduce in the kernel.
private def prependUntil {α : Type} (le : α → α → Bool) (x : α)
    (rest : List α → List α) : List α → List α
  | [] => x :: rest []
  | y :: ys => if le x y then x :: rest (y :: ys) else y :: prependUntil le x rest ys

private theorem fold_merge {α : Type} (le : α → α → Bool) (xs ys : List α) :
    xs.foldr (prependUntil le) id ys = xs.merge ys le := by
  induction xs,ys using List.merge.induct le with
  | case1 => simp
  | case2 =>
    rename_i xs ne
    clear ne
    induction xs <;> simp_all [prependUntil]
  | case3 x xs y ys eq ih => simp [prependUntil,eq,ih]
  | case4 x xs y ys eq ih =>
    rw [List.cons_merge_cons_neg _ _ _ eq, ← ih]
    simp only [List.foldr_cons,prependUntil,ite_eq_right eq]

/-- Physical packets are already ordered. Insert register work without
sorting that stream a second time, even at the same deadline. -/
def interleave (xs regs : List (Packet k)) :=
  xs.foldr (prependUntil fun a b => atIssue a ≤ atIssue b) id
    (Scheduling.Placement.byDeadline atIssue regs)

private theorem interleave_only (xs regs : List (Packet k)) (view : Packet k → List β)
    (none : ∀ p ∈ regs, view p = []) :
    (interleave xs regs).flatMap view = xs.flatMap view := by
  have aux (l r : List (Packet k)) (le : Packet k → Packet k → Bool)
      (h : ∀ p ∈ r, view p = []) : (l.merge r le).flatMap view = l.flatMap view := by
    induction l,r using List.merge.induct le with
    | case1 => simpa using List.flatMap_eq_nil_iff.mpr h
    | case2 => simp
    | case3 x xs y ys eq ih => simp [eq,ih h]
    | case4 x xs y ys eq ih =>
      obtain ⟨skip,tail⟩ := List.forall_mem_cons.mp h
      rw [List.cons_merge_cons_neg _ _ _ eq,List.flatMap_cons,skip,List.nil_append,ih tail]
  rw [interleave,fold_merge]
  exact aux _ _ _ fun p hp => none p ((Scheduling.Placement.byDeadline_order atIssue regs).1.mem_iff.mp hp)

/-- Merge only through the physical resolver. Register-only statements
have no mergeable board operation. They still reserve an exclusive slot
in the same placement problem. -/
def resolvePackets (i : BoardId r) (entry : FunctionOperands)
    (rows : List (Device.Row Int (Material k) k)) (regs : List (Packet k)) :
    SubM k (List (Packet k)) := do
  let resolved ← liftM (Device.resolve i clock entry.device rows entry.protectedPorts.contains)
  let jobs ← liftM (resolved.rows.mapM attach)
  let exit := resolved.exit
  let sh := (← get).operands
  let known := 0x7777 &&& ~~~(sh.device.unknown ||| exit.unknown)
  if (sh.device.pdm ^^^ exit.pdm) &&& known != 0 then
    throw "reordered PDM switches"
  modify fun s => {s with operands.device := exit}
  return interleave jobs regs

theorem attach_issue {x : Device.Row Int (Material k) k} {p}
    (ok : attach x = .ok p) :
    atIssue p = x.tick clock ∧
    p.before = x.attachments.flatMap Prod.fst ∧ p.label = x.label ∧
    p.channel = x.timed.channel ∧ p.pdmMask = x.pdmMask ∧
    ∃ op, x.timed.payload = .peripheral op ∧
      p.issue = .peripheral op (x.attachments.getLast x.present).2 := by
  unfold attach at ok
  split at ok <;> try contradiction
  rename_i op h
  simp only at ok
  split at ok <;> try contradiction
  cases ok
  refine ⟨?_,rfl,rfl,rfl,rfl,op,h,rfl⟩
  change (x.timed.desired.toNat : Int) - x.timed.delay =
    x.timed.desired - x.timed.delay
  omega

private theorem attached_order {rows : List (Device.Row Int (Material k) k)} {xs}
    (ok : rows.mapM attach = .ok xs)
    (ord : rows.Pairwise (fun x y => x.tick clock ≤ y.tick clock)) :
    xs.Pairwise (fun a b => atIssue a ≤ atIssue b) := by
  suffices xs.map atIssue = rows.map (·.tick clock) by
    have pw : (rows.map (·.tick clock)).Pairwise (· ≤ ·) := List.pairwise_map.mpr ord
    rw [← this] at pw
    exact List.pairwise_map.mp pw
  clear ord
  induction rows generalizing xs with
  | nil => cases ok; rfl
  | cons x rows ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨p,hp,rest⟩ := Source.Block.bind_ok ok
    obtain ⟨ps,hps,eq⟩ := Source.Block.bind_ok rest
    cases eq
    rw [List.map_cons,List.map_cons,(attach_issue hp).1,ih hps]

theorem resolvePackets_sound {r : Rig} {i : BoardId r} {entry : FunctionOperands}
    {rows : List (Device.Row Int (Material k) k)} {regs out : List (Packet k)}
    {s t : SubState k} (ok : (resolvePackets i entry rows regs).run s = .ok (out,t)) :
    ∃ resolved : Device.Resolved i clock entry.protectedPorts.contains entry.device rows,
      ∃ xs, resolved.rows.mapM attach = .ok xs ∧ t.operands.device = resolved.exit ∧
      out = interleave xs regs ∧
      out.Perm (xs ++ regs) ∧ out.Pairwise (fun a b => atIssue a ≤ atIssue b) := by
  unfold resolvePackets at ok
  cases h : Device.resolve i clock entry.device rows entry.protectedPorts.contains <;>
    rw [h] at ok
  · contradiction
  rename_i resolved
  have elim {α β} (x : α) (f : α → SubM k β) :
      (liftM (Except.ok (ε := String) x) >>= f).run s =
        (f x).run s := rfl
  rw [elim] at ok
  cases h' : resolved.rows.mapM attach <;> rw [h'] at ok
  · contradiction
  rename_i jobs
  rw [elim] at ok
  dsimp only at ok
  have rd (f : SubState k → SubM k (List (Packet k))) :
      (get >>= f).run s = (f s).run s := rfl
  rw [rd] at ok
  split at ok
  · contradiction
  cases ok
  obtain ⟨perm,sort⟩ := Scheduling.Placement.byDeadline_order atIssue regs
  refine ⟨resolved,jobs,h',rfl,rfl,?_,?_⟩
  · rw [interleave,fold_merge]
    exact (List.merge_perm_append _).trans (perm.append_left jobs)
  have ord := attached_order h' resolved.concrete_order.1
  let le (a b : Packet k) := decide (atIssue a ≤ atIssue b)
  have trans : ∀ a b c, le a b → le b c → le a c := by simp [le]; intros; omega
  have total : ∀ a b, (le a b || le b a) = true := by simp [le]; intros; omega
  rw [interleave,fold_merge]
  simpa [le] using List.pairwise_merge trans total _ _
    (show jobs.Pairwise (fun a b => le a b = true) by simpa [le] using ord)
    (show (Scheduling.Placement.byDeadline atIssue regs).Pairwise (fun a b => le a b = true)
      by simpa [le] using sort)

/-- Every selected preparation reaches the final packet stream in the
resolver's exact order. Ties and multiple statements per row are allowed. -/
theorem resolvePackets_before {r : Rig} {i : BoardId r} {entry : FunctionOperands}
    {rows : List (Device.Row Int (Material k) k)} {regs out : List (Packet k)}
    {s t : SubState k} (ok : (resolvePackets i entry rows regs).run s = .ok (out,t))
    (select : RTStmt k → Bool)
    (peripheral : ∀ p ∈ regs, p.before.filter select = []) :
    out.flatMap (fun p => (p.before.filter select).map (atIssue p,·)) =
      (Device.inputOrder clock rows).flatMap
        (Device.Row.observe clock id (fun m => m.1.filter select)) := by
  obtain ⟨a,xs,h,_,rfl,placement⟩ := resolvePackets_sound ok
  let view (p : Packet k) := (p.before.filter select).map (atIssue p,·)
  rw [interleave_only xs regs view (fun p hp => by simp [view,peripheral p hp])]
  have trace := a.trace id (fun _ _ x y => Int.le_antisymm (of_decide_eq_true x) (of_decide_eq_true y))
  have delivered :
      a.rows.flatMap (Device.Row.observe clock id (fun m => m.1.filter select)) =
      (Device.inputOrder clock rows).flatMap
        (Device.Row.observe clock id (fun m => m.1.filter select)) := by
    unfold Device.Row.observe
    simpa only [List.flatMap_assoc,List.flatMap_map,Device.Row.effects,List.map_flatMap] using
      congrArg (List.flatMap (fun x => (x.2.1.filter select).map (x.1,·))) trace
  rw [← delivered]
  generalize a.rows = ys at h ⊢
  clear trace delivered ok placement
  induction ys generalizing xs with
  | nil => cases h; rfl
  | cons x ys ih =>
    rw [List.mapM_cons] at h
    obtain ⟨p,hp,rest⟩ := Source.Block.bind_ok h
    obtain ⟨ps,hps,eq⟩ := Source.Block.bind_ok rest
    cases eq
    rw [List.flatMap_cons,List.flatMap_cons,ih ps hps]
    simp only [view,(attach_issue hp).2.1,(attach_issue hp).1,List.filter_flatMap]
    rfl

section
variable {r : Rig} {i : BoardId r} {entry : FunctionOperands} {caps : RwgCaps}
    {rows : List (Device.Row Int (Material (.rwg caps)) (.rwg caps))}
    {regs out : List (Packet (.rwg caps))} {s t : SubState (.rwg caps)}

theorem resolvePackets_stream
    (ok : (resolvePackets i entry rows regs).run s = .ok (out,t)) :
    ∃ grouped xs, Device.Grouping i clock rows grouped ∧
      (Device.stream entry.device.pdm grouped).mapM attach = .ok xs ∧
      t.operands.device.pdm = grouped.foldl Device.pdmAfter entry.device.pdm ∧
      out.Perm (xs ++ regs) ∧ out.Pairwise (fun a b => atIssue a ≤ atIssue b) := by
  obtain ⟨resolved,xs,packets,exit,_,perm,order⟩ := resolvePackets_sound ok
  obtain ⟨g,grp,ord,final,_⟩ := resolved.pdmStream
  exact ⟨g,xs,grp,ord ▸ packets,by rw [exit,final],perm,order⟩

theorem projection_order {k : BoardKind} {xs regs : List (Packet k)}
    (p : Packet k → Bool) (literal : ∀ x ∈ regs, p x = false) :
    (interleave xs regs).filter p = xs.filter p := by
  have filter (l : List (Packet k)) :
      l.filter p = l.flatMap (fun x => if p x then [x] else []) := by
    induction l with
    | nil => rfl
    | cons x xs ih => cases h : p x <;> simp [h,ih]
  simpa only [filter] using
    interleave_only xs regs (fun x => if p x then [x] else []) (fun x h => by simp [literal x h])

end

/-- Elaborate symbolic actions in physical order. Preserve source operands and
    labels independently of the later allocation of their instruction words. -/
def materialize (t : RegionRows r) (i : BoardId r) (args : List (Fin 8)) :
    SubM r.boards[i].kind (List (Device.Row Int (Material r.boards[i].kind) r.boards[i].kind) ×
      List (Packet r.boards[i].kind)) := do
  let events := boardEvents t i
  let initial ← get
  let mut rows : List (Device.Row Int (Material r.boards[i].kind) r.boards[i].kind) := []
  let mut regs : List (Packet r.boards[i].kind) := []
  let mut pending := []
  for (event,idx) in events.zipIdx do
    let a := event.payload
    let tick := event.desired.toNat
    if h : a.board = i then
      unless a.deps.all (·.available i.val) do throw "private input used on another board"
      unless a.pathDelay.cycles ≥ 0 do throw "negative calibrated output delay"
      let due := event.issue
      let role ← liftM (CaptureRole.select .fixed a.command due
        ((events.drop (idx+1)).map fun e => (e.payload.command,e.issue)))
      modify fun s => {s with collecting := true, body := #[]}
      SubM.withStage a.label (h ▸ a.command.emit args role)
      let emitted := (← get).body.toList
      if role.val then
        pending := pending ++ emitted
        continue
      let some issue := emitted.getLast? | throw "source edge has no issuing statement"
      let delay := event.delay
      let pre := pending ++ emitted.dropLast
      pending := []
      let mask := a.pdmMask
      match issue with
      | .peripheral op dst =>
        let stages := pre.filterMap (stageOf _)
        rows := { timed := event.withPayload (.peripheral op), attachments := [(pre,dst)], present := by simp
                  stages, authorized := fun j => stages.any (·.1 == j)
                  pdmMask := mask, label := a.label } :: rows
      | _ => regs := ⟨tick,delay,a.label,a.channel,pre,issue,mask⟩ :: regs
    else throw "inconsistent projection board"
  modify fun s => {s with body := initial.body, collecting := initial.collecting}
  return (rows.reverse,regs.reverse)

private def gateAction : (k : BoardKind) → RTStmt k → Option (Fin 2 × ServoAnchor)
  | .rsp, .peripheral (.servo bank anchor _) _ => some (bank,anchor)
  | _, _ => none

structure PreparedRegion (k : BoardKind) where
  origin : Nat
  endTick : Nat
  jobs : List (Packet k)

private def packets (t : RegionRows r) (i : BoardId r) (args : List (Fin 8)) :
    SubM r.boards[i].kind (List (Packet r.boards[i].kind)) := do
  let entry := (← get).operands
  let x ← materialize t i args
  resolvePackets i entry x.1 x.2

def prepareRegion (t : RegionRows r) (origin : Nat) (i : BoardId r) (args : List (Fin 8)) :
    SubM r.boards[i].kind (PreparedRegion r.boards[i].kind) := do
  unless (← get).body.isEmpty do throw "unplaced prefix before timed region"
  return ⟨origin,t.endTick,← packets t i args⟩

/-- At the region boundary expose the exact materialization, the resolver's
history and the final schedule. Signed lead times are tracked by attach_issue. -/
theorem prepareRegion_sound {r : Rig} {t : RegionRows r} {origin} {i : BoardId r} {args}
    {s u : SubState r.boards[i].kind} {p}
    (ok : (prepareRegion t origin i args).run s = .ok (p,u)) :
    p.origin = origin ∧ p.endTick = t.endTick ∧
    ∃ rows regs v, (materialize t i args).run s = .ok ((rows,regs),v) ∧
      ∃ res : Device.Resolved i clock s.operands.protectedPorts.contains s.operands.device rows,
        ∃ xs, res.rows.mapM attach = .ok xs ∧ u.operands.device = res.exit ∧
        p.jobs.Perm (xs ++ regs) ∧ p.jobs.Pairwise (fun a b => atIssue a ≤ atIssue b) ∧
        ∀ keep, (∀ x ∈ regs, keep x = false) →
          p.jobs.filter keep = xs.filter keep := by
  let k := r.boards[i].kind
  have bind_ok {α β} {x : SubM k α} {f : α → SubM k β} {a b y z}
      (h : (x >>= f).run a = .ok (y,z)) (hx : x.run a = .ok b) :
      (f b.1).run b.2 = .ok (y,z) := by
    change (x.run a >>= fun (l,j) => (f l).run j) = _ at h
    rw [hx] at h
    exact h
  unfold prepareRegion at ok
  have rd : (get : SubM k (SubState k)).run s = .ok (s,s) := rfl
  replace ok := bind_ok ok rd
  dsimp only at ok
  split at ok <;> try contradiction
  simp only [packets,bind_assoc] at ok
  replace ok := bind_ok ok rd
  dsimp only at ok
  cases mat : (materialize t i args).run s with
  | error err =>
    change ((materialize t i args).run s >>= _) = _ at ok
    rw [mat] at ok
    contradiction
  | ok w =>
    obtain ⟨⟨rows,regs⟩,v⟩ := w
    replace ok := bind_ok ok mat
    dsimp only at ok
    cases proj : (resolvePackets i s.operands rows regs).run v with
    | error err =>
      change ((resolvePackets i s.operands rows regs).run v >>= _) = _ at ok
      rw [proj] at ok
      contradiction
    | ok w =>
      obtain ⟨jobs,z⟩ := w
      replace ok := bind_ok ok proj
      cases ok
      obtain ⟨res,xs,h,e,merged,perm,order⟩ := resolvePackets_sound proj
      exact ⟨rfl,rfl,rows,regs,v,rfl,res,xs,h,e,perm,order,fun f no =>
        merged.symm ▸ projection_order f no⟩

/-- Signed setup pressure for all deadlines, relative to a shared
source anchor. No generated region or candidate image is needed. -/
structure PricedRegion (k : BoardKind) where
  elapsed : Nat
  jobs : List (Charged k)

/-- Reserve room for all setup groups in deadline order. Walk backwards
from the last deadline. An earlier group cannot reuse the same hole
after a later group takes it. The actual packer still owns resources. -/
private def retreat (size : Nat) (stop : Int) : List TimedOp.Demand → Int
  | [] => stop - size
  | d::xs =>
    if d.issue + d.cost.issueSlots + size ≤ stop then stop - size
    else retreat size (min d.issue stop) xs

private theorem retreat_le (size : Nat) (stop : Int) (xs : List TimedOp.Demand) :
    retreat size stop xs + size ≤ stop := by
  induction xs generalizing stop with
  | nil => simp [retreat]
  | cons x xs ih =>
    rw [retreat]
    split
    · omega
    · exact Int.le_trans (ih _) (by omega)

def setupStart : List TimedOp.Demand → Int → Int
  | [], limit => limit
  | d::ds, limit =>
    let stop := min limit d.issue
    let start := retreat d.cost.prepare stop ds
    setupStart ds start

theorem setupStart_le (ds : List TimedOp.Demand) (limit : Int) :
    setupStart ds limit ≤ limit := by
  induction ds generalizing limit with
  | nil => exact Int.le_refl _
  | cons d ds ih =>
    rw [setupStart]
    have bound := retreat_le d.cost.prepare (min limit d.issue) ds
    exact Int.le_trans (ih _) (by omega)

def PricedRegion.demands (p : PricedRegion k) (anchor : Nat) : List TimedOp.Demand :=
  p.jobs.map fun j =>
    let due := (j.packet.tick : Int) - anchor - j.packet.delay
    let at_ := if j.sample then due else due + 1 - j.width
    ⟨⟨j.setup,j.width,j.width⟩,at_,at_⟩

def PricedRegion.span (p : PricedRegion k) (anchor entry : Nat) :=
  let rows := p.demands anchor
  let lead := match rows.reverse with
    | [] => 0
    | d::ds => ((entry : Int) - setupStart (d::ds) d.issue).toNat
  rows.foldl (TimedOp.Span.add 0) {work := entry,lead}

theorem PricedRegion.fits (p : PricedRegion k) (anchor entry : Nat) :
    let bound := p.span anchor entry
    TimedOp.Covers bound.lead (0 + bound.tail) entry (p.demands anchor) := by
  unfold span
  dsimp only
  exact ((TimedOp.cover_iff 0 _ _ _ _).mp ⟨Nat.le_refl _,Nat.le_refl _⟩).2.2

/-- The link return can overlap a peripheral release when the caller
cannot access that peripheral until control returns. Keep value hazards
and logical deadlines separate. -/
def releaseAt (s : AllocState) (deadline transfer : Nat) :=
  max deadline (max (s.readyBy-transfer) (max s.cycles (max s.mulReady s.divReady)))

theorem releaseAt_exact (s : AllocState) (deadline transfer stop : Nat) :
    releaseAt s deadline transfer ≤ stop ↔
    deadline ≤ stop ∧ s.readyBy ≤ stop + transfer ∧ s.cycles ≤ stop ∧
      s.mulReady ≤ stop ∧ s.divReady ≤ stop := by
  unfold releaseAt
  omega

private def placeRegion (board : Option Nat) (t : PricedRegion k)
    (initial : AllocState) (anchor lead finish transfer : Nat) : SubM k Region := do
  let (state,edges) ← match board with
    | some id => Placement.emit id anchor lead t.jobs initial
    | none => pure (initial,[])
  -- A compute-only region has no physical deadlines to absorb its
  -- explicit wait. Preserve the delay inside each arm, after entry.
  let minimum := if board.isNone then initial.cycles + t.elapsed else finish
  let stop := releaseAt state minimum transfer
  if state.cycles < stop then SubM.wait (stop-state.cycles)
  return ⟨lead,stop,edges,t.jobs.filterMap (gateAction _ ·.packet.issue)⟩

structure Slice (k : BoardKind) where
  fn : RTFunc k
  args : List (Fin 8)
  regions : Array Region
  ampBounds : List (Fin 128 × Nat)

/-- Only a wired destination can own physical jobs. Pure arithmetic has
no board or calibration and retains every declared argument slot. A
continuation also keeps the full incoming result tuple. -/
inductive Site (r : Rig) : BoardKind → Type where
  | port (i : BoardId r) (entry : FunctionOperands) (results : Option (Fin 9) := none) :
      Site r r.boards[i].kind
  | compute (arity : Fin 9) (share : Bool) : Site r k

structure PreparedSlice (k : BoardKind) where
  private mk ::
  board : Option Nat
  skeleton : RTFunc k
  args : List (Fin 8)
  regions : Array (PricedRegion k)
  ampBounds : List (Fin 128 × Nat)

private def prepareSlice (p : CallRegions r) (out : List RtExpr) (site : Site r k) :
    Except String (PreparedSlice k) := do
  let columns := fun n : Fin 9 => (List.finRange 8).filter (·.val < n.val)
  let (board,args,operands,share) ← match k, site with
    | _, .port i entry ret => pure (some i.val,ret.elim (argsFor p i out) columns,entry,false)
    | _, .compute n reuse => do
      unless (allRegions p).all (·.events.isEmpty) do throw "peripheral definition requires a rig"
      if reuse && (p.branch.isSome || p.endTick != 0) then
        throw "shared arithmetic requires a straight-line compute body"
      pure (none,columns n,({} : FunctionOperands),reuse)
  let n : Fin 9 ← if h : args.length < 9 then pure ⟨args.length,h⟩ else throw "too many projected arguments"
  let region (t : RegionRows r) (base : Nat) : SubM k (PreparedRegion k) :=
    match k, site with
    | _, .port i .. => prepareRegion t base i args
    | _, .compute .. => pure ⟨base,t.endTick,[]⟩
  let code : SubM k (Array (PreparedRegion k)) := do
    let mut rows := #[]
    let mut origin := 0
    if let some b := p.branch then
      unless board.all b.condition.available do throw "nonuniform private branch condition"
      let head ← region b.head 0
      let cond ← b.condition.reg args
      let (y,n) ← SubM.branchResults cond (region b.yes b.head.endTick) (region b.no b.head.endTick)
      rows := #[head,y,n]
      origin := max b.yes.endTick b.no.endTick
    let tail ← region p.toRegionRows origin
    if share then
      let (values,_) ← (out.mapM (RtExpr.lowerWith .pureBlock 1)).run []
      SubM.ret (← values.mapM fun
        | .value v => pure v
        | .literal w => SubM.constImm (w.signExtend 32))
    else
      -- Retain materialization order even for interleaved literals.
      SubM.ret (← out.mapM (fun e => e.reg args))
    return rows.push tail
  let (regions,s) ← code.run {params := n,board,operands}
  let some ret := s.result | throw "missing projected return"
  let count : Fin 5 ← if h : ret.length < 5 then pure ⟨_,h⟩ else throw "too many return words"
  let blocks := s.blocks.push ⟨n,s.body.toList,.ret (ret.map .value)⟩
  let priced ← regions.mapM fun t => PricedRegion.mk (t.endTick - t.origin) <$> charge s.locals t.jobs
  let fn : RTFunc k := ⟨s.locals,count,blocks⟩
  return ⟨board,if board.isNone then LeafSlots.compact fn else fn,args,priced,s.operands.ampBounds⟩

structure PlacedFamily {ι : Type} (kind : ι → BoardKind) where
  slices : List ((i : ι) × Slice (kind i))
  origin : Nat
  starts : Array Nat
  anchors : Array Nat

/-- The two arms may enter on different cycles. A common source origin
must pay for both. Once an earlier region has an observation it is fixed. -/
def jointOrigin (prior : Option Nat) (need : Nat) : Except String Nat :=
  match prior with
  | none => pure need
  | some t => if need ≤ t then pure t else
    throw s!"source deadlines straddle branch control at offsets {[t,need]}"

theorem jointOrigin_fits (ok : jointOrigin prior need = .ok t) :
    need ≤ t ∧ ∀ u, prior = some u → t = u := by
  cases prior with
  | none => cases ok; simp
  | some u =>
    simp only [jointOrigin] at ok
    split at ok <;> cases ok
    simp_all

private def anchor (j : Nat) (t : RegionRows r) : Nat :=
  if j == 0 then 0 else t.selected.foldl (fun n e => min n e.1) t.endTick

/-- A series is a request for placement. It does not identify a backedge
or select any generated instructions. -/
structure Series where
  trips : Nat
  ticks : Nat

def Series.copies (s : Series) := if s.trips ≤ 2 then s.trips else 4

/-- For long loops placement needs the prologue, two neighbouring
interior periods and the drain. Only post-placement measurement can
justify a hardware loop. Short series keep every occurrence. -/
def Series.rows (s : Series) (p : CallRegions r) : CallRegions r :=
  let events := (List.range s.copies).flatMap fun j =>
    p.toRegionRows.selected.map fun (t,a) => (j*s.ticks+t,a)
  {p with events := events.toArray,endTick := s.copies*s.ticks}

theorem Series.occurrences (s : Series) (p : CallRegions r) :
    (s.rows p).toRegionRows.selected = (List.range s.copies).flatMap fun j =>
      p.toRegionRows.selected.map fun (t,a) => (j*s.ticks+t,a) := by
  unfold rows
  rw [RegionRows.selected]
  apply List.filter_eq_self.mpr
  intro x hx
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
  exact (RegionRows.selected_iff.mp hw).2

/-- A sampled period can use many temporary destinations before
normalization. The installed counted ABI discards them. -/
inductive ProviderEntry where
  | ordinary
  | counted (series : Series)
  | embedded
  | registerTtl

/-- A join can occupy time beyond the logical end. Only the remainder
of the source wait is due. CALL occupancy still includes the whole join. -/
def remaining (epoch logical start : Nat) := epoch + logical - start

theorem remaining_end (epoch logical start : Nat) :
    start + remaining epoch logical start = max start (epoch + logical) := by
  unfold remaining
  omega

/-- Book entry, both arms and the continuation in dependency order.
Control and drain can consume idle time only between physical deadlines.
Every member schedules each region once. Alignment padding is added after
the last issue of that region, before the block terminator. -/
def PreparedSlice.place {ι : Type} {kind : ι → BoardKind} (form : ProviderEntry)
    (p : CallRegions r) (out : List RtExpr) (targets : List ((i : ι) × Site r (kind i)))
    (checkedFeedback := false) :
    Except String (PlacedFamily kind) := do
  if (allRegions p).any (fun t => t.selected.any fun row => row.2.command matches .feedback ..) then
    unless checkedFeedback && p.branch.isNone do
      throw "feedback requires a straight checked RSP task"
  let prepared ← targets.mapM fun ⟨i,site⟩ => do
    return (⟨i,← prepareSlice p out site⟩ : (j : ι) × PreparedSlice (kind j))
  let ordinary :=
    let w := prepared.any (fun x => !x.2.skeleton.leaf)
    (w,CallABI.entry (!w),0)
  let (window,entry,transfer) := match form with
    | .embedded => (false,0,0)
    | .registerTtl => (false,0,termCycles (.retReg CallABI.temp) true)
    | .counted series => if series.trips > 2 then (false,PeriodicCode.firstIssue,0) else ordinary
    | .ordinary => ordinary
  let regions := (allRegions p).toArray
  let anchors := regions.mapIdx anchor
  let mut starts := #[entry]
  let mut ends := #[]
  let mut origin := none
  let mut built := prepared.map fun ⟨i,x⟩ =>
    let fn := x.skeleton
    let locals := if window && fn.blocks.size == 1 then max 9 fn.locals else fn.locals
    (⟨i,x,({fn := {fn with locals},args := x.args,regions := #[],ampBounds := x.ampBounds} : Slice (kind i))⟩ :
      (i : ι) × PreparedSlice (kind i) × Slice (kind i))
  for group in (if p.branch.isSome then [[0],[1,2],[3]] else [[0]]) do
    let mut need := entry
    let mut releases := []
    let mut active := false
    for j in group do
      let some start := starts[j]? | throw "missing region entry"
      let some base := anchors[j]? | throw "missing source anchor"
      let mut release := 0
      for ⟨_,x,_⟩ in built do
        let some t := x.regions[j]? | throw "missing priced region"
        if !t.jobs.isEmpty then
          active := true
          let bound := t.span base (AllocState.blockEntry window j).cycles
          need := max need (start + bound.lead - base)
          release := max release bound.tail
      releases := (j,release) :: releases
    if active then origin := some (← jointOrigin origin need)
    for (j,release) in releases.reverse do
      let some start := starts[j]? | throw "missing region entry"
      let some base := anchors[j]? | throw "missing source anchor"
      let some source := regions[j]? | throw "missing source region"
      let lead := if source.selected.isEmpty then 0
                  else origin.getD entry + base - start
      let final := j+1 == regions.size
      -- A zero tail can include work entirely before the anchor.
      -- Allocation supplies the exact drain in that case.
      let drain := if release == 0 then 0 else lead + release
      let minimum := max drain (if final then remaining (origin.getD entry) p.endTick start else 0)
      let mut finish := minimum
      let mut rows : List ((i : ι) × PreparedSlice (kind i) × Slice (kind i) × Region ×
          List (RTStmt (kind i)) × Nat × RTBlock (kind i)) := []
      for ⟨i,x,sl⟩ in built do
        let some t := x.regions[j]? | throw "missing charged work"
        let some suffix := sl.fn.blocks[j]? | throw "missing block for prepared region"
        let (row,s) ← (placeRegion x.board t (AllocState.blockEntry window j) base lead minimum (if final then transfer else 0)).run {locals := sl.fn.locals}
        let mut used := row.finish
        if !final && !suffix.body.isEmpty then
          let cost ← allocateFor sl.fn.locals {} suffix.body
          used := used + max cost.readyBy (max cost.cycles (max cost.mulReady cost.divReady))
        finish := max finish used
        rows := ⟨i,x,sl,row,s.body.toList,used,suffix⟩ :: rows
      built ← rows.reverse.mapM fun ⟨i,x,sl,row,body,used,suffix⟩ => do
        let gap ← if finish == used then pure [] else do
          let (_,pad) ← (SubM.wait (k := kind i) (finish-used)).run {}
          pure pad.body.toList
        let block := {suffix with body := body ++ gap ++ suffix.body}
        let sl := {sl with fn.blocks := sl.fn.blocks.set! j block
                           regions := sl.regions.push {row with finish}}
        return ⟨i,x,sl⟩
      ends := ends.push (start+finish)
      if j == 0 && !final then
        starts := starts.push (start+finish+diamondEnter true) |>.push (start+finish+diamondEnter false)
      if j == 2 then
        let some yes := ends[1]? | throw "missing true arm"
        starts := starts.push (max yes (start+finish) + diamondDepart)
  let chosen := origin.getD entry
  return ⟨built.map (fun ⟨i,_,sl⟩ => ⟨i,sl⟩),chosen,starts,anchors⟩

/-- Compute-only code has no physical owner. Use the declared board
kind directly, without inventing a rig or projecting away arguments. -/
def compilePure (defn : RTDefinition r) (k : BoardKind) (share := false) : Except String (Slice k) := do
  let family ← PreparedSlice.place (kind := fun _ : Unit => k) .ordinary defn.regions defn.outputs
    [⟨(),.compute defn.arity share⟩]
  let [⟨_,sl⟩] := family.slices | throw "expected one compute function"
  return sl

end RTDefinition

def Source.Callable.compilePure (c : Source.Callable r ps ts) (k : BoardKind) :=
  c.project >>= fun p => (·.fn) <$> p.definition.compilePure k

end CatSeq

namespace CatSeq.Source
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template

/-- A local compute CALL feeding a straight-line TTL or DAC continuation.
The wrapper has a real CALL terminator. The continuation receives the
return registers as block parameters. General nested calls have no rigid
island contract, so this is a local RTFunc library only. -/
def Continuation.library (c : Continuation r ps ts Unit) (i : BoardId r) :
    Except String (Array (RTFunc r.boards[i].kind)) := do
  let p ← c.callee.project
  let callee := (← p.definition.compilePure r.boards[i].kind).fn
  let (_, source) ← c.body.run
  let block := (← source.leaf).val
  let .timed segment ← (Body.mk (results := []) block ()).provider p.definition.name none
  let ((tail,_),_) ← (projectFixed (← Schema.empty.bind []) p.definition.name segment p.claims).run []
  if tail.branch.isSome then throw "result continuation must be straight-line"
  for (_,a) in tail.events do
    unless a.board == i do throw "nonlocal realtime result"
    unless a.command matches .ttl .. | .dac .. do throw "unsupported result consumer"
  let params : Fin 9 := ⟨callee.returns.val,by omega⟩
  let placed ← RTDefinition.PreparedSlice.place (kind := fun _ : Unit => r.boards[i].kind)
    .embedded tail [] [⟨(),.port i {} (some params)⟩]
  let [⟨_,slice⟩] := placed.slices | throw "expected one continuation"
  let body := LeafSlots.compact slice.fn
  let #[cont] := body.blocks | throw "invalid continuation"
  let inputs := (List.finRange 8).filter (fun j : Fin 8 => j.val < p.definition.arity.val)
  let invoke : RTBlock r.boards[i].kind :=
    ⟨p.definition.arity,[],.call 0 (inputs.map (fun j => .value (.arg j))) 1⟩
  return #[callee, {body with blocks := #[invoke,cont]}]

end CatSeq.Source
