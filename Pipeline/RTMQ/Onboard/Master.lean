import Pipeline.RTMQ.Onboard.Release
import Pipeline.RTMQ.Host.Refinement

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering
open Conversion.CatSeqToRTMQ.Host
open ImageReplay CommitLog Host.Coherent CatSeq.Source.Mono CatSeq.Observation

variable {s : Schema} {b : Binding s} {p : Plan s} {xs : List Word}

def edit (x : MasterState) (t : Nat) (m v : Word) : MasterState :=
  let level := masked x.ttl m v
  {x with ttl := level,trace := ⟨t,ttlAddr,m,level,none⟩ :: x.trace}

def fire (x : MasterState) (t : Nat) (m v : Word) : ImageReplay.Event :=
  ⟨t,.ttl (masked x.ttl m v)⟩

private theorem same_amk {a v ws work}
    (eq : Relocated b xs work ws)
    (one : (work.flatMap Materialization.slots).map (Setup.eval b) = [.amk ttlAddr a v .next]) :
    ws = [.amk ttlAddr a v .next] := by
  cases eq with
  | fixed tail =>
    cases tail <;> simp [Materialization.slots,Setup.eval] at one
    exact congrArg (fun x => [x]) one
  | _ => simp [Materialization.slots,Setup.eval] at one

theorem ttl {x : MasterState} (output : x.dio.getD 0 0 = 0)
    {pkt : Packet rack s} {m v} (imm : Host.Immediate b pkt m v) (t : Int) :
    Applied xs b t pkt.work x (edit x t.toNat m v) free free [fire x t.toNat m v] := by
  obtain ⟨a,src,eq,ne,mv,sv⟩ := imm
  intro code reloc _ u q past board now _ _ _ room
  obtain rfl := same_amk reloc eq
  subst x t
  rw [Int.toNat_natCast]
  let op := Instr.amk ttlAddr a src .next
  let w := finish u (Master.write u m v) op false
  have step : stepInstr u op = some w := Master.amk_step u q output past ne (mv u) (sv u)
  have run : runBody u [op] = some w := by
    change (stepInstr u op).bind some = _
    rw [step];rfl
  refine ⟨w,⟨run,⟨⟨⟨rfl,q.aligned,rfl,room⟩,q.idle⟩,q.enabled,?_,rfl⟩,rfl,rfl,rfl,rfl,
    ⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,fun _ _ => ⟨rfl,rfl⟩⟩,?_,trivial,?_⟩
  · simp [w,finish,Master.write,q.clear]
  · change ImageReplay.Earlier (⟨u.wallClock,ttlAddr,m,_,none⟩ :: u.ext.board.trace) (u.wallClock+1)
    simp [ImageReplay.Earlier]
  · have obs : Observer.observe u.wallClock u.toCoreState op w.ext.board =
        .ok #[fire u.ext.board u.wallClock m v] := by
      change outputs _ _ _ .master _ = _
      simp [outputs,fire,w,finish,Master.write]
      rfl
    change bodyTrace [op] u = _
    rw [bodyTrace,step]
    simp only [Option.bind_eq_bind,Option.bind_some,obs]
    rfl


private theorem suffix (o : Nat) (f : Int) (es : List Mono.Edit) (x : Master.View) (prior : List ObsEvent) :
    let y := Host.draw o f x es
    Host.draw o f {x with trace := x.trace ++ prior} es = {y with trace := y.trace ++ prior} := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih => exact ih ({x with clock := ((o : Int)+e.offset).toNat}.edit e.mask e.value)

theorem ttl_actions {arm finish drain steps es} (flow : Inline b finish drain arm steps es)
    (x : MasterState) (out : x.dio.getD 0 0 = 0) (origin : Nat) (tick : Nat) :
    let y := Host.draw origin finish ⟨tick,x.ttl,x.trace⟩ es
    ∃ z events, Actions xs b origin finish drain arm steps x free z events ∧
      z = {x with ttl := y.ttl,trace := y.trace} ∧
      Host.observed y = Host.observed ⟨tick,x.ttl,x.trace⟩ ++ events ∧
      z.ttl = Host.finalLevel x.ttl events := by
  induction flow generalizing x tick with
  | done gap _ => exact ⟨_,[],.done gap,rfl,(List.append_nil _).symm,rfl⟩
  | @step arm e es g pkt steps encoded gap _ _ ih =>
    let t := ((origin : Int)+e.offset).toNat
    let next := edit x t e.mask e.value
    obtain ⟨z,events,run,bd,obs,last⟩ := ih next out (t+1)
    obtain ⟨ne,mask,src,plain⟩ := encoded.2.2.2.2.2.1
    have imm := Host.Immediate.lowered b ne mask src plain encoded.setup
    have eq : (pkt.start.eval b).cycles = e.offset := by
      rw [Packet.start_cycle,encoded.1,encoded.2.2.1];simp
    have first := ttl (xs := xs) out imm ((origin : Int)+e.offset)
    refine ⟨z,[fire x t e.mask e.value] ++ events,.step (by rw [eq,gap]) (by rw [eq]; exact first) (by rw [encoded.1];exact run),bd,?_,last⟩
    refine obs.trans ?_
    simp [Host.observed,Host.raw,next,edit,fire,t]


variable {r : Rig} {a : Island r s} {i : BoardId r} {inst : Installation r s}
variable {shot : Shot inst} {ticket : RTMQ.Controller.Onboard.Ticket} {args}

theorem no_send {addresses : AddressMap r} {ps : List (BoardId r × Plan s)} {code}
    (members : ps.map Prod.fst = (SyncFabric.single i).members)
    (ok : distribution (.single i) addresses ps = .ok code) : code = [] := by
  change ps.map Prod.fst = [i] at members
  obtain ⟨⟨j,p⟩,rfl,rfl⟩ := List.map_eq_singleton_iff.mp members
  simp [distribution,SyncFabric.leader] at ok
  split at ok <;> cases ok
  rfl

theorem Installed.linkedPlan (d : Installed (.single i) a inst)
    (bind : inst.bind ticket args = .ok shot) :
    ∃ im sym calls lib, inst.image i = .ok im ∧
      shot.vectors = [(i.val,im.plan.payload shot.binding,im.plan.values shot.binding)] ∧
      layout a i = .ok im.plan ∧
      Linked (.single i) i im.plan [] im #[] calls lib sym := by
  obtain ⟨im,rest,h⟩ := d.first
  change inst.images = (i,im)::rest at h
  have mem := d.members
  rw [h,List.map_cons] at mem
  have empty := (List.cons.inj mem).2
  change rest.map Prod.fst = [] at empty
  obtain rfl := List.map_eq_nil_iff.mp empty
  obtain ⟨_,code,members,send,plans⟩ := d.built
  obtain rfl := no_send members send
  obtain ⟨p,_,ok,link⟩ := plans (i,im) (by rw [h]; simp)
  obtain ⟨barrier,calls,lib,tab,placed⟩ := linked link shot.binding
  have release := placed.release
  rw [Barrier.single_empty] at release
  cases release
  obtain ⟨_,_,_,vs,_⟩ := bound bind
  refine ⟨im,tab,calls,lib,?_,?_,?_⟩
  · simp [Installation.image,h];rfl
  · rw [vs,h];rfl
  · rw [placed.plan]
    simp only [SyncFabric.leader,beq_self_eq_true,↓reduceIte] at placed
    exact ⟨ok,placed⟩


theorem Installed.slot (d : Installed (.single i) a inst)
    (bind : inst.bind ticket args = .ok shot)
    (direct : a.reservations i = (a.boards i).map Reservation.ordinary) :
    ∃ im sym calls lib, inst.image i = .ok im ∧
      shot.vectors = [(i.val,im.plan.payload shot.binding,im.plan.values shot.binding)] ∧
      Body im.plan shot.binding (a.stream i).2.drain 0 (a.stream i).2.steps.toList im.plan.blocks.toList ∧
      im.plan.inputs.size ≤ RTMQ.Controller.Onboard.liveLimit ∧
      im.plan.inputs.size+im.plan.timers.size ≤ RTMQ.RegisterWindow.driverWidth ∧
      Linked (.single i) i im.plan [] im #[] calls lib sym := by
  obtain ⟨im,tab,calls,lib,img,vs,ok,link⟩ := Installed.linkedPlan d bind
  obtain ⟨small,width,body⟩ := layout_body ok direct shot.binding
  exact ⟨im,tab,calls,lib,img,vs,body,small,width,link⟩

def deposited (xs : List Word) (ttl : Word) (tick : Nat) : Master.State :=
  {pc := 3,wallClock := tick,fetchAt := tick,ext.board.ttl := ttl,
    tcsMem := loaded xs 4096}

theorem reachable {sym : SymTab} (pc : sym.entryPc[2]? = some 3)
    (xs : List Word) (small : xs.length ≤ RTMQ.Controller.Onboard.liveLimit) (ttl : Word) (tick : Nat) :
    Ingress sym (deposited xs ttl tick) xs := by
  exact supplied_ingress pc (by decide) xs small ({ttl} : MasterState) rfl tick

variable {installation : Installation rack s} {request : Shot installation}

/-- A bound shot uses the same image for every legal operand vector. The
supervisor supplies a deposited input buffer and chooses an armed release. -/
theorem compileTemplate_master {fab : BroadcastPlan rack} {program : Builder rack {schema := s} α}
    {id addr result} {initial : Word}
    (supported : Supported program request.binding initial)
    (compiled : compileTemplate id fab addr program = .ok (result,installation))
    (bind : installation.bind ticket args = .ok request) :
    ∃ im sym, installation.image 0 = .ok im ∧
      request.vectors = [(0,im.plan.payload request.binding,im.plan.values request.binding)] ∧
      sym.entryPc[2]? = some 3 ∧ im.words[2]? = some (encode (.nop .hold)) ∧
      im.plan.inputs.size ≤ RTMQ.Controller.Onboard.liveLimit ∧
      ∀ u : Master.State, u.ext.board.ttl = initial → u.ext.board.dio.getD 0 0 = 0 →
      Ingress sym u (im.plan.payload request.binding) →
      ∃ v, Dispatch im u v request.binding ∧
      ∀ t, v.wallClock+holdArmCycles ≤ t → ∃ exp z,
        masterExposure program request.binding {} 0 (.resume t 0) u.ext.board.ttl = some exp ∧
        (exp.timing.origin : Int) = t + request.origin.cycles ∧
        (exp.timing.finish : Int) = t + request.duration.cycles ∧
        Result im v z t exp.timing.finish z.ext.board exp.events ∧
        Host.observed (Master.view z) = Host.observed (Master.view u) ++ exp.events ∧
        z.ext.board.ttl = Host.finalLevel u.ext.board.ttl exp.events ∧ linkReadable z ∧
        z.ext.board = {u.ext.board with ttl := z.ext.board.ttl, trace := z.ext.board.trace} := by
  obtain ⟨_,_,single,tree,q,built,planned,_,d⟩ := installed_template compiled
  unfold domainOf at single
  split at single <;> try contradiction
  rw [Host.solo,Host.only_board fab.master] at single
  have eq : installation.fabric = .single 0 := (Except.ok.inj single).symm
  rw [eq] at d
  obtain ⟨value,tree',block,reg,es,run,epoch,shape,active,valid,groups,order⟩ := supported
  rw [run] at built
  cases built
  rw [epoch] at planned
  obtain ⟨a,one,ok⟩ := Program.last_compiled planned
  rw [one] at d
  obtain ⟨ref,place,_⟩ := Block.compile_placed ok 0 request.binding
  change a.trace.eval request.binding = _ at ref
  obtain ⟨endTime,pins⟩ := shape.lines active
  rw [← ref] at endTime pins
  have desc := groups.describe_source order
  have rows := fun ws proj earlier => projected (ws := ws) pins desc
    (entry := {}) (exit := a.exit 0) proj earlier
  obtain ⟨flow,roll,lead,stop⟩ := timeline place rows
  obtain ⟨_,direct,_⟩ := delivered place rows
  have cursor : a.trace.cursor.eval request.binding = reg.cursor := endTime
  rw [cursor] at stop
  obtain ⟨im,sym,calls,lib,img,vs,body,small,width,link⟩ := Installed.slot d bind direct
  have first : (assembled im.plan [] calls #[] lib)[0]? =
      some ⟨[.clo rsmAddr 0 .next],.barrierHold 1⟩ := prologue_at (by decide)
  have second : (assembled im.plan [] calls #[] lib)[1]? =
      some ⟨[],.barrierHold 2⟩ := prologue_at (by decide)
  have zero := entry_zero link.image first
  have two := (placed_hold link.image first zero).2.1
  have three := (placed_hold link.image second two).2.1
  refine ⟨im,sym,img,vs,three,(placed_hold link.image second two).1 0 (by decide),small,?_⟩
  intro u valueEq out ingress
  subst initial
  obtain ⟨v,prepared,release⟩ := link.single body ingress small width
  refine ⟨v,prepared,?_⟩
  intro t after
  let time := clock (.resume t 0) reg.cursor (demand es 0).reverse
  obtain ⟨origin,finish⟩ := exact_clock groups (shift_exact pins roll) lead stop
    flow.drain_bound (.resume t 0)
  let x : Master.View := ⟨t,u.ext.board.ttl,[]⟩
  let y := Host.draw time.origin (a.finish.eval request.binding).cycles x es
  have start : (time.origin : Int) = t + (a.origin.eval request.binding).cycles := origin
  obtain ⟨z,events,act,bd,obs,lastLevel⟩ := ttl_actions (xs := im.plan.values request.binding) flow
    u.ext.board out time.origin t
  obtain ⟨w,done⟩ := release t after _ _ _ z events (by omega) act
  have initial : Host.raw x = [] := rfl
  have fresh : Mono.Fresh 0 (Host.raw x) x.clock := by rw [initial];rfl
  obtain ⟨_,mask,records⟩ := Host.render (finish := (a.finish.eval request.binding).cycles) groups (Host.on_time flow) time.origin x 0 (by unfold x;dsimp;omega) fresh
  have all : Host.observed y = events := by
    have ext := suffix time.origin (a.finish.eval request.binding).cycles es x u.ext.board.trace
    change Host.observed (Host.draw _ _ {x with trace := x.trace ++ u.ext.board.trace} es) =
      Host.observed (Master.view u) ++ events at obs
    rw [ext] at obs
    simp only [Host.observed,Host.raw,Master.view,x,List.map_append,List.reverse_append] at obs
    exact List.append_cancel_left obs
  have exposure : masterExposure program request.binding {} 0 (.resume t 0) u.ext.board.ttl =
      some ⟨time,events⟩ := by
    rw [Host.run_source run epoch active valid,scan_exact groups order]
    rw [initial] at records
    change (latchTrace x.ttl ((reg.ordered pinOffset).map (writeAt time.origin))).map _ = _
    unfold latchTrace
    rw [records,← all];rfl
  obtain ⟨_,_,_,_,req,_,dur⟩ := bound bind
  rw [d.island] at req dur
  have endTime : time.finish = ((time.origin : Int)+(a.finish.eval request.binding).cycles).toNat := finish
  refine ⟨_,w,exposure,?_,?_,?_,?_,?_,?_,?_⟩
  · exact req.symm ▸ start
  · change (time.finish : Int) = _
    rw [endTime,dur,req]
    change _ = _ + ((a.origin.eval request.binding).cycles + (a.finish.eval request.binding).cycles)
    have := flow.drain_bound
    omega
  · change Result _ _ _ _ time.finish _ _
    rw [done.board,endTime];exact done
  · unfold Host.observed Master.view Host.raw
    rw [done.board,bd]
    exact obs
  · rw [done.board];exact lastLevel
  · apply done.link prepared (fun _ => rfl) _ ingress.link
    have := flow.drain_bound
    have := prepared.clock
    rw [done.clock]
    omega
  · rw [done.board,bd]

private def patch {α : Type} {n} (v : Vector α n) (count : Nat) (f : Nat → α) :=
  Vector.ofFn fun i : Fin n => if 32 ≤ i.val ∧ i.val < 32+count then f (i.val-32) else v[i]

private theorem patch_at {α : Type} {n} (v : Vector α n) (count : Nat) (f : Nat → α)
    (i : Nat) (d : α) (inside : i < count) (valid : 32+i < n) :
    (patch v count f).getD (32+i) d = f i := by
  simp [patch,Vector.getD,inside,valid]

private theorem patch_first {α : Type} {n} (v : Vector α n) (count : Nat) (f : Nat → α)
    (d : α) (lt : 1 < n) : (patch v count f).getD 1 d = v.getD 1 d := by
  simp [patch,Vector.getD,lt]

/-- External deposit only overwrites the supplied input cells. Slot results,
including any timer left by the preceding binding, are left in place. -/
def deposit (z : Master.State) (xs : List Word) : Master.State :=
  {z with tcsMem := patch z.tcsMem xs.length (fun i => xs[i]?.getD 0),
          tcsReady := patch z.tcsReady xs.length (fun _ => z.wallClock)}

private theorem deposit_data (z : Master.State) (xs : List Word)
    (small : xs.length ≤ RTMQ.Controller.Onboard.liveLimit) {b} (later : z.wallClock ≤ b) :
    Buffer (deposit z xs).toCoreState 32 xs b := by
  intro n v hn
  have lt := (List.getElem?_eq_some_iff.mp hn).choose
  change xs.length ≤ 26 at small
  unfold Preparation.Cell
  simp only [deposit,patch_at (n := 4096) _ _ _ n _ lt (by omega),hn,Option.getD_some, later,and_self]

/-- Resume park, fetch the local second HOLD, deposit, then resume CALL.
The externally chosen ticks can include arbitrary extra armed idle time. -/
theorem Result.next {im : Image s} {sym : SymTab} {v z : Master.State} {t endTick y es}
    (h : Result im v z t endTick y es) (link : linkReadable z)
    (pc : sym.entryPc[2]? = some 3) (op : im.words[2]? = some (encode (.nop .hold)))
    (small : xs.length ≤ RTMQ.Controller.Onboard.liveLimit)
    {a b : Nat} (first : z.wallClock+1 ≤ a) (second : a+2 ≤ b) :
    ∃ w r u, resumeAt z a = some w ∧ Silent im.words w r ∧
      resumeAt (deposit r xs) b = some u ∧ Ingress sym u xs ∧
      u.wallClock = b ∧ u.ext = z.ext := by
  let w := {z with holdAt := none,pendingResume := false,wallClock := a,fetchAt := a}
  have hz : z.wallClock ≤ a := by omega
  have q : Quiet w := ⟨⟨rfl,h.stop.aligned,rfl,by change z.pc < _;rw [h.parked];decide⟩,h.stop.idle⟩
  let r := finish w {w with gloStaged := none,chiStaged := none} (.nop .hold) false
  have step : stepInstr w (.nop .hold) = some r :=
    (step_of_issue q.toIssueReady (u := {w with gloStaged := none,chiStaged := none}) (j := false) rfl).trans
      (settle_idle r q.idle _)
  obtain ⟨_,_,_,_,_,_,_,_,last⟩ := h.path
  rw [← h.parked] at op
  have run := Silent.one (last.fresh.after (u := w) rfl hz) op q step rfl rfl
  let u := {deposit r xs with holdAt := none,pendingResume := false,wallClock := b,fetchAt := b}
  have loc : u.pc = 3 := by change z.pc+1 = 3;rw [h.parked]
  have later : z.wallClock ≤ b := by omega
  refine ⟨w,r,u,?_,run,?_,⟨by rw [loc,pc],⟨⟨rfl,q.aligned,rfl,by rw [loc];decide⟩,q.idle⟩,
    run.fresh.after rfl (by change a+1 ≤ b;omega),
    LinkClock.readable (s := z) (u := u) (fun _ => rfl) rfl later link,rfl,
    ⟨h.bank.1,Nat.le_trans h.bank.2.1 later,Nat.le_trans h.bank.2.2 later⟩,?_,?_,by change z.rsm.extractLsb' 20 12 = 0;rw [h.stop.source];rfl,rfl⟩,rfl,rfl⟩
  · simp [resumeAt,h.stop.aligned,h.stop.held,w,guard,first,hz]
  · have held : (deposit r xs).holdAt = some (a+2) := rfl
    have aligned : (deposit r xs).resumeMisaligned = false := q.aligned
    have valid : (deposit r xs).wallClock ≤ b := by change a+1 ≤ b;omega
    simp [resumeAt,held,aligned,u,guard,second,valid]
  · intro n v hn
    exact deposit_data r xs small (b := b) (by change a+1 ≤ b;omega) n v hn
  · exact Nat.le_trans (Nat.le_of_eq (patch_first r.tcsReady xs.length (fun _ => r.wallClock) 0 (by decide))) (Nat.le_trans h.ones later)

end Pipeline.RTMQ.Onboard
