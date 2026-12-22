import Pipeline.RTMQ.Host.RspBoard
import Pipeline.RTMQ.Observation.Point
import Pipeline.RTMQ.Observation.PointResolution
import Pipeline.RTMQ.Observation.PointRows

namespace Pipeline.RTMQ.Point
open CatSeq CatSeq.Source CatSeq.Template RTMQ.Spec RTMQ.IR RTMQ.Lowering
open Host.Coherent IslandScheduler ImageReplay CommitLog
variable {caps : RwgCaps} {k : BoardKind} {shift base t : Nat}

def Dated (base : Nat) (p : Scheduling.CycleExpr × Site k) (o : Int × BoardOp k) :=
  (p.1.b : Int) = base + o.1 ∧ p.2.op = .peripheral o.2

variable {sites : List (Site k)} {ops : List (Int × BoardOp k)}

private theorem dates (h : Mono.Rows (Located shift) sites ops) (lead : Nat) :
    (sites.map (·.desired.b : Site k → Nat)).map (fun (v : Nat) => (v:Int)) =
      ops.map (fun o => o.1+(shift:Int)) ∧
    Mono.Rows (Dated (shift+lead)) (sites.map (dated lead)) ops := by
  induction h with
  | nil => exact ⟨rfl,.nil⟩
  | @cons x y _ _ h _ ih =>
    obtain ⟨nonneg,eq,op⟩ := h
    simp only [List.map_cons,eq, Scheduling.CycleExpr.fixed,ih.1]
    exact ⟨by congr 1;omega,.cons ⟨by simp [dated,eq,Scheduling.CycleExpr.fixed];omega,op⟩ ih.2⟩

theorem ordered_ops {r : Rig} {m : RigidIsland r pointDomain} {i : BoardId r} {xs}
    {ops : List (Int × BoardOp r.boards[i].kind)}
    (h : Mono.Rows (Located shift) (m.sites i) ops)
    (lt : ops.Pairwise (fun x y => x.1 < y.1))
    (delay : ∀ c, r.boards[i].issueDelay c = 0) (ok : orderedDetailed m i = .ok xs) :
    Mono.Rows (Dated (shift+m.lead)) xs ops ∧ xs.Pairwise (fun x y => x.1.b < y.1.b) := by
  obtain ⟨d,h⟩ := dates h m.lead
  have strict : (ops.map (fun o => o.1+(shift:Int))).Pairwise (· < ·) :=
    List.pairwise_map.mpr (lt.imp fun q => Int.add_lt_add_right q _)
  rw [← d,List.pairwise_map,List.pairwise_map] at strict
  have ord : (m.sites i).Pairwise (fun x y => x.desired.b < y.desired.b) :=
    strict.imp (fun q => Int.ofNat_lt.mp q)
  rw [dated_eq (m := m) (i := i) ord delay ok]
  exact ⟨h,List.pairwise_map.mpr (ord.imp fun q => Nat.add_lt_add_right q _)⟩


abbrev FixedItem := Item Schema.empty
abbrev DataRow := Host.Coherent.Row

structure Timeline (base t : Nat) (cal : Calendar Work) (items : List FixedItem) : Prop where
  fixed : ∀ i ∈ items, i.2 = Time.fixed ⟨-(base:Int)⟩
  clock : Clock Schema.empty.lowerBinding ((t:Int)+base) cal items
  offset : ∀ i ∈ items, (i.2.eval Schema.empty.lowerBinding).cycles = -(base:Int)

theorem timeline {board sites cal} (h : Point.Packed (k := k) board sites cal)
    (base t : Nat) : ∃ items, Timeline base t cal items := by
  obtain ⟨_,_,ok⟩ := h
  obtain ⟨_,_,_,_,last,_,_,_,rfl,_⟩ := packBoard_steps ok
  let f := fun (x : Point.Cell) => (x.2,Time.fixed (s := Schema.empty) ⟨-(base:Int)⟩)
  refine ⟨last.calendar.rows.toList.map f,?_,clock_of_view last.calendar.valid ?_ ?_ ?_,?_⟩
  · intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    rfl
  · rw [List.map_map];rfl
  · rw [List.pairwise_map]
    exact List.pairwise_of_forall (fun _ _ => Int.le_refl _)
  · intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    simp only [f,Time.eval_fixed]
    omega
  · intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    simp [f]

def Literal (a : Allocation) := ∃ ws, a.payload = .words ws ∧ ws.length = a.width

variable {cal : Calendar Work} {items : List FixedItem} {emit : DataRow → List Instr}

theorem Timeline.literal (h : Timeline base t cal items)
    (words : ∀ a ∈ Response.rowsOf items, Literal a) :
    ∃ emit, Aligned Schema.empty base cal.toList items emit := by
  have choose (x : DataRow) : ∃ ws, x.allocation ∈ Response.rowsOf items →
      Point.Plain x.payload ws ∧ ws.length = x.length := by
    by_cases z : x.allocation ∈ Response.rowsOf items
    · obtain ⟨ws,pay,len⟩ := words _ z
      change x.payload = _ at pay
      exact ⟨ws,fun _ => ⟨pay.symm ▸ Point.Plain.words ws,len⟩⟩
    exact ⟨[],fun e => (z e).elim⟩
  exact ⟨fun x => (choose x).choose,h.clock.rows,h.offset,
    fun i hi => (choose i.1).choose_spec (List.mem_map_of_mem hi)⟩


def Uniform (base : Nat) (emit : DataRow → List Instr) (i : FixedItem) :=
  i.2 = Time.fixed ⟨-(base:Int)⟩ ∧ Point.Plain i.1.payload (emit i.1)

theorem Uniform.emitted {i : FixedItem} {ws} (a : Uniform base emit i)
    (p : i.1.allocation.payload = .words ws) : emit i.1 = ws := by
  have q := a.2
  change i.1.payload = _ at p
  rw [p] at q
  cases q
  rfl

theorem Uniform.begins_at {i : FixedItem} (a : Uniform base emit i) :
    begins Schema.empty.lowerBinding i = -(base:Int)+i.1.start.b := by
  simp [begins,a.1]

end Pipeline.RTMQ.Point
