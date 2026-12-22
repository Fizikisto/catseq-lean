import Pipeline.RTMQ.Onboard.Groups
import Pipeline.RTMQ.Onboard.Barrier
import Pipeline.RTMQ.Host.Devices

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open BoardSelection Straight ImageReplay CommitLog Host.Coherent IslandScheduler
variable {s : Schema} {b : Binding s} {caps : RwgCaps}
variable {B : Type} [BoardIO B] [Logged B] [Observer B]
variable {a : Island (pair caps) s} {i : BoardId (pair caps)}
variable {inst : Installation (pair caps) s} {shot : Shot inst}

private theorem steady {x : B} {time}
    (placed : a.Placed (fun _ => {}) i) (empty : a.boards i = []) :
    ScheduledRows b a i x x time [] := by
  refine .rows (items := []) (commits := ∅) (cs := ∅) (tag := none) (emit := fun _ => [])
    placed (by rw [empty];rfl) ?_ (by simp) (by simp) .done
  rw [empty]
  exact .nil

/-- An installed member, before choosing any binding. The CPU enters its
CALL after the supervisor has delivered the input cells and resumed HOLD. -/
structure Member (inst : Installation (pair caps) s) (i : BoardId (pair caps))
    (im : Image s) (sym : SymTab) : Prop where
  image : inst.image i = .ok im
  pc : ∃ n, sym.entryPc[2]? = some (n+3) ∧ n+3 < ichCapacity ∧ im.words[n+2]? = some (encode (.nop .hold))
  small : im.plan.inputs.size ≤ liveLimit
  width : im.plan.inputs.size+im.plan.timers.size ≤ RTMQ.RegisterWindow.driverWidth
  member : (i,im) ∈ inst.images
  built : ∃ send barrier calls lib,
    Linked (bus caps) i im.plan send im barrier calls lib sym ∧
    layout inst.island i = .ok im.plan ∧
    inst.island.reservations i = (inst.island.boards i).map Reservation.ordinary

theorem Installed.member (d : Installed (bus caps) a inst) (i : BoardId (pair caps))
    (placed : a.Placed (fun _ => {}) i)
    (direct : (a.boards i).any (·.call.isSome) = false) :
    ∃ im sym, Member inst i im sym := by
  have active : (bus caps).participates i := by
    have finite : i = 0 ∨ i = 1 := by
      have bound : i.val < 2 := i.isLt
      apply Or.imp Fin.ext Fin.ext
      change i.val = 0 ∨ i.val = 1;omega
    rcases finite with rfl|rfl <;> rfl'
  obtain ⟨im,image,mem⟩ := d.active i active
  obtain ⟨_,code,_,_,plans⟩ := d.built
  obtain ⟨p,_,ok,link⟩ := plans _ mem
  let send := if i == (bus caps).leader then code else []
  obtain ⟨barrier,calls,lib,sym,h⟩ := linked link s.lowerBinding
  have first : (assembled p send calls barrier lib)[0]? =
      some ⟨[.clo rsmAddr 0 .next],.barrierHold 1⟩ := prologue_at (by decide)
  have second : (assembled p send calls barrier lib)[1]? =
      some ⟨send,.barrierHold 2⟩ := prologue_at (by decide)
  have two := (placed_hold h.image first (entry_zero h.image first)).2.1
  obtain ⟨atPc,wherePc,fit⟩ := placed_hold h.image second two
  have stop := atPc send.length (by simp)
  rw [List.getElem_append_right (by omega)] at stop
  simp only [Nat.sub_self,List.getElem_cons_zero] at stop
  obtain ⟨small,width,_⟩ := layout_body ok (placed.ordinary direct) s.lowerBinding
  refine ⟨im,sym,image,⟨send.length,?_,?_,?_⟩,h.plan.symm ▸ small,?_,mem,?_⟩
  · rw [wherePc]; congr 1;change 2+send.length+1 = _;omega
  · change 2+send.length+1 < ichCapacity at fit;omega
  · rw [show send.length+2 = 2+send.length by omega];exact stop
  · rw [h.plan];exact width
  · rw [h.plan,d.island]
    exact ⟨_,_,_,_,h,ok,placed.ordinary direct⟩


variable {im : Image s} {sym : SymTab} {u : State B}

theorem Member.stage (h : Member inst i im sym)
    (entry : Ingress sym u (im.plan.payload b)) :
    ∃ v, Dispatch im u v b ∧ sym.entryPc[3]? = some (u.pc+1) ∧ u.pc+1 < ichCapacity := by
  obtain ⟨_,_,_,_,link,_⟩ := h.built
  exact link.stage entry h.small h.width

private theorem Member.run {y es t sender} {v : State B} (h : Member inst i im sym)
    (entry : Ingress sym u (im.plan.payload b))
    (stage : Dispatch im u v b)
    (pc : sym.entryPc[3]? = some (u.pc+1)) (cap : u.pc+1 < ichCapacity)
    (after : v.wallClock+holdArmCycles ≤ t) (early : t ≤ sender)
    (start : ∀ send barrier calls lib,
      Linked (bus caps) i im.plan send im barrier calls lib sym →
      ∃ w, Started im u v w b (i == 0) t sender)
    (endTime : -(inst.island.origin.eval b).cycles ≤ (inst.island.finish.eval b).cycles)
    (rows : ScheduledRows b inst.island i u.ext.board y (sender+15) es)
    (sel : ∀ x : CohExt B, Peripherals.selector x lnkAddr = lnkAddr) :
    ∃ z, Cycle im u v z b (i == 0) t sender
      (origin inst.island b (sender+15)+(inst.island.finish.eval b).cycles).toNat y es := by
  obtain ⟨_,_,_,_,link,layoutOk,directOk⟩ := h.built
  have body := (layout_body layoutOk directOk b).2.2
  obtain ⟨w,wake⟩ := start _ _ _ _ link
  obtain ⟨placed,direct,groups,anchors,images,eff⟩ := rows
  have times := inst.island.deadlines i b (placed.ordinary direct)
  exact link.cycle stage pc cap wake (by unfold origin;omega) after early body
    (packetActions times groups anchors images eff) endTime sel entry.link


structure UnitSlot (inst : Installation (pair caps) s) (i : BoardId (pair caps)) where
  im : Image s
  sym : SymTab
  checked : Member inst i im sym

def UnitSlot.loaded (k : UnitSlot inst i) (b : Binding s) (v : State B) :=
  Ingress k.sym v (k.im.plan.payload b)

def UnitSlot.vector (k : UnitSlot inst i) (b : Binding s) :=
  (i.val,k.im.plan.payload b,k.im.plan.values b)

variable {ticket : Ticket} {args} {body : UserBlock (pair caps) {schema := s}}

private theorem sequence (d : Installed (bus caps) a inst)
    (bind : inst.bind ticket args = .ok shot)
    (m : UnitSlot inst 0) (r : UnitSlot inst 1) :
    shot.vectors = [m.vector shot.binding,r.vector shot.binding] := by
  have order : inst.images.map Prod.fst = [0,1] := d.members.trans (by rfl')
  have first := m.checked.image
  have second := r.checked.image
  rw [(bound bind).2.2.2.1]
  unfold Installation.image at first second
  generalize inst.images = ims at order first second ⊢
  obtain ⟨⟨i,x⟩,xs,rfl,hi,rest⟩ := List.map_eq_cons_iff.mp order
  obtain ⟨⟨j,y⟩,ys,rfl,hj,rest'⟩ := List.map_eq_cons_iff.mp rest
  obtain rfl := List.map_eq_nil_iff.mp rest'
  change i = 0 at hi
  change j = 1 at hj
  subst i j
  change Except.ok x = _ at first
  change Except.ok y = _ at second
  cases first;cases second
  rfl


structure RigidRF (t : UserTrace (pair caps) {schema := s} Duration) : Prop where
  leader : ∀ e ∈ t.events, CatSeq.Source.owner e.1 ≠ some 0
  worker : ∀ e ∈ t.events, CatSeq.Source.owner e.1 = some 1 → ∃ c a, e.1 = .device (.rf c a)

/-- The release times are supervisor inputs. At the second HOLD, distribution
is over and each participating CPU has the input cells of this same shot.
The installed image is fetched from Block 2 after supervisor deposit.
See UnitSlot.boot for reset to the first HOLD. The distribution instructions
and remote injection between those boundaries are exercised by Replay,
outside this theorem. -/
def ExecutesDevices (shot : Shot inst) (body : UserBlock (pair caps) {schema := s})
    : Prop :=
  shot.cursor = (body.reference shot.binding 0 0).cursor ∧
  0 ≤ shot.duration.cycles ∧
  ∃ (mi : UnitSlot inst 0) (ri : UnitSlot inst 1),
    shot.vectors = [mi.vector shot.binding,ri.vector shot.binding] ∧
    (∀ (m : NodeState MasterExt) (r : NodeState (RwgExt caps)),
    mi.loaded shot.binding m → ri.loaded shot.binding r →
    ∃ u v, Dispatch mi.im m u shot.binding ∧ Dispatch ri.im r v shot.binding ∧
      ∀ sender tr, u.wallClock+holdArmCycles ≤ sender →
        v.wallClock+holdArmCycles ≤ tr → tr ≤ sender →
        RFEntry r.ext.board (sender+15) →
        let epoch := sender + 15
        let finish := ((epoch : Int) + shot.duration.cycles).toNat
        ∃ x y er,
          Cycle mi.im m u x shot.binding true sender sender finish m.ext.board [] ∧
          Cycle ri.im r v y shot.binding false tr sender finish y.ext.board er ∧
          RFReference r.ext.board shot.binding (epoch + shot.origin.cycles)
            body y.ext.board er)

theorem Installed.devices
    (d : Installed (bus caps) a inst)
    (ok : body.compile (fun _ => {}) = .ok a)
    (bind : inst.bind ticket args = .ok shot)
    (support : RigidRF (body.reference shot.binding 0 0)) :
    ExecutesDevices shot body := by
  have self := d.island
  subst a
  obtain ⟨trace,place,hold⟩ := Block.compile_placed ok 0 shot.binding
  have src := trace
  change inst.island.trace.eval shot.binding = _ at src
  rw [← src] at support
  have lead := place.unused (fun z hz => support.leader _ (List.mem_map_of_mem hz))
  have only : ∀ e ∈ inst.island.trace.events.zipIdx, RFInput (rfId caps []) e :=
    fun e he => support.worker _ (List.mem_map.mpr ⟨e.1,List.fst_mem_of_mem_zipIdx he,rfl⟩)
  have active := (Block.compile_placed ok 1 shot.binding).2.1
  have direct : ((inst.island.boards 1).any (·.call.isSome)) = false := by
    obtain ⟨_,_,_,_,_,_,_,_,proj,_,_,ordinary,_⟩ := active.clocked shot.binding
    have sound := proj.soundRF (caps := caps) rfl (by simp [BoardSelection.CleanLanes]) only
    exact ordinary (fun w hw => (sound w hw).2.1)
  obtain ⟨im,sm,M⟩ := d.member 0 place (by rw [lead];rfl)
  obtain ⟨ir,sr,R⟩ := d.member 1 active direct
  obtain ⟨_,_,_,_,originEq,cursor,duration⟩ := bound bind
  rw [lead] at hold
  change -(inst.island.origin.eval shot.binding).cycles ≤ (inst.island.finish.eval shot.binding).cycles at hold
  replace duration := congrArg Duration.cycles duration
  change shot.duration.cycles = shot.origin.cycles + (inst.island.finish.eval shot.binding).cycles at duration
  have dur := congrArg Duration.cycles originEq
  refine ⟨cursor.trans (congrArg (·.cursor) trace),by omega,
    ⟨im,sm,M⟩,⟨ir,sr,R⟩,sequence d bind _ _,?_⟩
  intro m r loadM loadR
  obtain ⟨u,dm,pm,cm⟩ := M.stage loadM
  obtain ⟨v,dr,pr,cr⟩ := R.stage loadR
  refine ⟨u,v,dm,dr,?_⟩
  intro sender tr am ar lr start
  obtain ⟨outR,er,ref,rf⟩ := projectRF (b := shot.binding) ok start only
  have idle := steady (x := m.ext.board) (time := sender+15) place lead (b := shot.binding)
  obtain ⟨x,hx⟩ := M.run loadM dm pm cm am (Nat.le_refl _)
    (fun _ _ _ _ h => h.send_start dm am) hold idle (fun _ => rfl)
  obtain ⟨y,hy⟩ := R.run loadR dr pr cr ar lr
    (fun _ _ _ _ h => h.receive_start (by intro h;cases h) dr ar lr rfl) hold rf (fun _ => rfl)
  have ey := hy.path.choose_spec.2.board
  refine ⟨x,y,er,?_⟩
  dsimp only
  rw [ey,originEq,duration,originEq,← Int.add_assoc]
  exact ⟨hx,hy,ref⟩


variable {id : Word} {addr : AddressMap (pair caps)} {schedule : Schedule (pair caps) s}

theorem compileDomain_devices
    (compiled : compileDomain id (bus caps) addr schedule = .ok inst)
    (last : schedule.epochs = .last a) (ok : body.compile (fun _ => {}) = .ok a)
    (bind : inst.bind ticket args = .ok shot)
    (support : RigidRF (body.reference shot.binding 0 0)) :
    ExecutesDevices shot body := by
  obtain ⟨_,_,_,d⟩ := installed_domain compiled
  rw [last] at d
  exact Installed.devices d ok bind support

theorem compile_devices
    (compiled : compile id (releasePlan caps) addr schedule = .ok inst)
    (last : schedule.epochs = .last a) (ok : body.compile (fun _ => {}) = .ok a)
    (bind : inst.bind ticket args = .ok shot)
    (support : RigidRF (body.reference shot.binding 0 0)) :
    ExecutesDevices shot body := by
  unfold compile at compiled
  rw [bus_ok] at compiled
  exact compileDomain_devices compiled last ok bind support

theorem compileTemplate_devices {program : Builder (pair caps) {schema := s} α}
    {result} {tree : UserBlock (pair caps) {schema := s}}
    (run : program.run = .ok (result,tree)) (epoch : tree.epochs = .last body)
    (compiled : compileTemplate id (releasePlan caps) addr program = .ok (result,inst))
    (bind : inst.bind ticket args = .ok shot)
    (support : RigidRF (body.reference shot.binding 0 0)) :
    ExecutesDevices shot body := by
  obtain ⟨_,_,choice,_,_,built,planned,_,d⟩ := installed_template compiled
  rw [bus_ok] at choice
  rw [← Except.ok.inj choice] at d
  rw [run] at built
  cases built
  rw [epoch] at planned
  obtain ⟨_,one,ok⟩ := Program.last_compiled planned
  rw [one] at d
  exact Installed.devices d ok bind support

theorem UnitSlot.boot (k : UnitSlot inst i) (x : B) (clear : Logged.log x = []) :
    let start : State B := {ext.board := x}
    ∃ v, Silent k.im.words start v ∧ Stopped v ∧ v.pc = 2 ∧ v.wallClock = 2 ∧
      v.ext.board = x ∧ v.stk = 0 ∧ Frame start v := by
  obtain ⟨_,_,_,_,h,_⟩ := k.checked.built
  exact h.boot x clear

omit [Observer B] in
theorem UnitSlot.supplied (k : UnitSlot inst i) (b : Binding s) (x : B)
    (clear : Logged.log x = []) (tick : Nat) (old : Vector Word 4096) :
    ∃ u : State B, u.ext.board = x ∧ u.wallClock = tick ∧ k.loaded b u ∧
      ∀ j : Fin 4096, slotBase ≤ j.val → u.tcsMem[j] = old[j] := by
  obtain ⟨n,pc,room,_⟩ := k.checked.pc
  have small : (k.im.plan.payload b).length ≤ liveLimit := by
    simpa [Plan.payload] using k.checked.small
  exact ⟨_,rfl,rfl,supplied_ingress pc room _ small x clear tick old,loaded_slot old small⟩

/-- Produce a complete synchronized execution at an admissible release
from the modeled post-deposit state for *each* successful binding. -/
theorem ExecutesDevices.launch (h : ExecutesDevices shot body) (tick : Nat)
    (oldM oldR : Vector Word 4096) :
    ∃ (mi : UnitSlot inst 0) (ri : UnitSlot inst 1)
      (m : NodeState MasterExt) (r : NodeState (RwgExt caps)), ∃ u v sender x y er,
      m.wallClock = tick ∧ r.wallClock = tick ∧
      m.ext.board = ({} : MasterState) ∧ r.ext.board = ({pdm := 0x1111} : RwgState caps) ∧
      (∀ j : Fin 4096, slotBase ≤ j.val → m.tcsMem[j] = oldM[j] ∧ r.tcsMem[j] = oldR[j]) ∧
      mi.loaded shot.binding m ∧ ri.loaded shot.binding r ∧
      Dispatch mi.im m u shot.binding ∧ Dispatch ri.im r v shot.binding ∧
      let stop := (((sender+15 : Nat) : Int) + shot.duration.cycles).toNat
      Cycle mi.im m u x shot.binding true sender sender stop m.ext.board [] ∧
      Cycle ri.im r v y shot.binding false sender sender stop y.ext.board er ∧
      RFReference r.ext.board shot.binding (((sender+15 : Nat) : Int) + shot.origin.cycles)
        body y.ext.board er := by
  obtain ⟨_,_,mi,ri,_,run⟩ := h
  obtain ⟨m,bm,tm,lm,pm⟩ := mi.supplied shot.binding ({} : MasterState) rfl tick oldM
  obtain ⟨r,br,tr,lr,pr⟩ := ri.supplied shot.binding ({pdm := 0x1111} : RwgState caps) rfl tick oldR
  obtain ⟨u,v,dm,dr,go⟩ := run m r lm lr
  let send := max u.wallClock v.wallClock + holdArmCycles
  have initial : RFEntry r.ext.board (send+15) := by
    rw [br]
    refine ⟨rfl,?_,?_,?_,?_⟩
    · change (0#32 &&& 15) = 0;decide
    · change (0#32 &&& ~~~15) = 0;decide
    · change (0#32 &&& 15) = 0;decide
    intro i
    simp
  obtain ⟨x,y,er,done⟩ := go send send (by unfold send;omega) (by unfold send;omega)
    (Nat.le_refl _) initial
  exact ⟨mi,ri,m,r,u,v,send,x,y,er,tm,tr,bm,br,fun j hj => ⟨pm j hj,pr j hj⟩,lm,lr,dm,dr,done⟩

end Pipeline.RTMQ.Onboard
