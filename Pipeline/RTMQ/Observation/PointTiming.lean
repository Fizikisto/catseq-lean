import Pipeline.RTMQ.Observation.PointGates
import Pipeline.RTMQ.Observation.PointAnalog

namespace Pipeline.RTMQ.Point
open CatSeq CatSeq.Source CatSeq.Template RTMQ.Spec RTMQ.IR RTMQ.Lowering
open Host.Coherent IslandScheduler ImageReplay CommitLog
variable {caps : RwgCaps} {k : BoardKind} {shift base t : Nat}

open CatSeq.CompileM
namespace Timing

variable {gs : List Switch} {ds : List SetDac} {prior : Word}
    {m : RigidIsland (rack caps) pointDomain} {s : SeqState (rack caps)}

def next (p : Nat) (d : Scheduling.CycleExpr) (atTick : Nat) (b : TimedOp.Span) :=
  TimedOp.Span.mk (b.work+p+1) (max b.lead (((b.work+p:Nat):Int)-atTick).toNat)
    (max b.tail (atTick+1-d.b))

def ChargedAt (caps : RwgCaps) (i : BoardId (rack caps)) (p shift : Nat)
    (a : Site (rack caps).boards[i].kind) (x : Int) : Prop :=
  (a.desired.b:Int) = x + shift ∧
    ∀ d b, reserve i d b a = .ok (next p d a.desired.b b)

theorem gates {xs : List (Site (.rwg caps))}
    (h : Mono.Rows (Located shift) xs (switches prior gs)) :
    Mono.Rows (ChargedAt caps 1 1 shift) xs (gs.map Switch.tick) := by
  induction gs generalizing prior xs with
  | nil => cases h;exact .nil
  | cons g gs ih =>
    cases h with
    | @cons a _ _ _ h tail =>
      obtain ⟨pos,eq,pay⟩ := h
      refine .cons ⟨by rw [eq];exact Int.toNat_of_nonneg pos,?_⟩ (ih tail)
      intro d b
      change a.op = .peripheral (.pdmWrite (g.write prior)) at pay
      unfold reserve
      erw [pay]
      change Except.ok (ε := String) (TimedOp.Span.mk (b.work+1+1)
        (max b.lead (Int.ofNat (b.work+1) - ((a.desired.b:Int)-0)).toNat)
        (max b.tail (((a.desired.b:Int)+1).toNat-d.b))) = _
      simp [next]

theorem analogs_cost {xs : List (Site .rsp)}
    (h : Mono.Rows (Located shift) xs (analogs ds)) :
    Mono.Rows (ChargedAt caps 2 2 shift) xs (ds.map SetDac.tick) := by
  induction ds generalizing xs with
  | nil => cases h;exact .nil
  | cons g ds ih =>
    cases h with
    | @cons a _ _ _ h tail =>
      obtain ⟨pos,eq,pay⟩ := h
      refine .cons ⟨by rw [eq];exact Int.toNat_of_nonneg pos,?_⟩ (ih tail)
      intro d b
      change a.op = .peripheral (.dacInp g.channel g.value) at pay
      unfold reserve
      erw [pay]
      change Except.ok (ε := String) (TimedOp.Span.mk (b.work+2+1)
        (max b.lead (Int.ofNat (b.work+2) - ((a.desired.b:Int)-0)).toNat)
        (max b.tail (((a.desired.b:Int)+1).toNat-d.b))) = _
      simp [next]


/-- One prepare slot per gate, two per DAC setting, followed by a commit.
These are the envelope reservations even if a repeated high word is omitted. -/
def demands (p : Nat) : List Int → Nat → List Int
  | [],_ => []
  | x::xs,n => ((n:Int)+p-x)::demands p xs (n+p+1)

def releases (xs : List Int) := xs.map (·+1)

variable {i : BoardId (rack caps)} {p : Nat} {sites : List (Site (rack caps).boards[i].kind)}
    {ticks : List Int} {d : Scheduling.CycleExpr}

theorem limits {b f : TimedOp.Span}
    (h : Mono.Rows (ChargedAt caps i p shift) sites ticks)
    (ok : sites.foldlM (reserve i d) b = .ok f) :
    (∀ z : Int, (shift:Int)+f.lead ≤ z ↔
      (shift:Int)+b.lead ≤ z ∧ ∀ x ∈ demands p ticks b.work, x ≤ z) ∧
    (∀ z : Int, (d.b:Int)-shift+f.tail ≤ z ↔
      (d.b:Int)-shift+b.tail ≤ z ∧ ∀ x ∈ releases ticks, x ≤ z) := by
  induction h generalizing b with
  | nil => cases ok;simp [demands,releases]
  | cons step _ ih =>
    rw [List.foldlM_cons,step.2] at ok
    obtain ⟨lead,tail⟩ := ih ok
    dsimp only [next] at lead tail
    have due := step.1
    constructor
    · intro z
      rw [lead,demands,List.forall_mem_cons,← and_assoc]
      exact and_congr_left fun _ => by omega
    · intro z
      rw [tail]
      simp only [releases,List.map_cons,List.forall_mem_cons,← and_assoc]
      exact and_congr_left fun _ => by omega

theorem bounds {a}
    (h : Mono.Rows (ChargedAt caps i p shift) sites ticks)
    (ord : ticks.Pairwise (· < ·))
    (ok : CompileM.layout i sites d = .ok a) :
    (∀ z : Int, (shift:Int)+a.1 ≤ z ↔
      (shift:Int) ≤ z ∧ ∀ x ∈ demands p ticks 0, x ≤ z) ∧
    (∀ z : Int, (d.b:Int)-shift+a.2 ≤ z ↔
      (d.b:Int)-shift ≤ z ∧ ∀ x ∈ releases ticks, x ≤ z) := by
  have eq : sites.map (fun a => (a.desired.b:Int)) = ticks.map (·+(shift:Int)) := by
    clear ord ok
    induction h with
    | nil => rfl
    | cons step _ ih => rw [List.map_cons,List.map_cons,step.1,ih]
  have strict : (ticks.map (·+(shift:Int))).Pairwise (· < ·) :=
    List.pairwise_map.mpr (ord.imp fun q => Int.add_lt_add_right q _)
  rw [←eq,List.pairwise_map] at strict
  unfold CompileM.layout at ok
  rw [Scheduling.Placement.byDeadline_strict _ (strict.imp (fun q => Int.ofNat_lt.mp q))] at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i f run
  cases ok
  simpa using limits h run


private theorem pending {es rs ps}
    (c : Commands (caps := caps) es gs ds) (h : PendingRows es rs ps) :
    rs.map (·.due.b) = gs.map Switch.tick ∧ ps.map (·.due.b) = ds.map SetDac.tick := by
  induction c generalizing rs ps with
  | done => cases h; exact ⟨rfl,rfl⟩
  | @gate l _ _ _ _ _ _ ih =>
    cases l
    cases h with
    | gate time _ _ tail =>
      obtain ⟨l,r⟩ := ih tail
      exact ⟨by rw [List.map_cons,List.map_cons,time,l],r⟩
  | analog _ ih =>
    cases h with
    | analog time _ _ tail =>
      obtain ⟨l,r⟩ := ih tail
      exact ⟨l,by rw [List.map_cons,List.map_cons,time,r]⟩
  | stamp _ ih => cases h with | stamp tail => exact ih tail

private theorem pre {es} (c : Commands (caps := caps) es gs ds) (h : RequestsAt s es) (z : Int) :
    (startShift s:Int) ≤ z ↔ 0 ≤ z ∧
      (∀ x ∈ gs.map Switch.tick, -x ≤ z) ∧ (∀ x ∈ ds.map SetDac.tick, -x ≤ z) := by
  have fold {k : BoardKind} (ps : List (Pending k)) (b : Nat) :
      (↑(ps.foldl (fun n p => max n (-p.due.b).toNat) b) : Int) ≤ z ↔
        (b:Int) ≤ z ∧ ∀ x ∈ ps.reverse.map (·.due.b), -x ≤ z := by
    simp only [List.forall_mem_map,List.mem_reverse]
    induction ps generalizing b with
    | nil => simp
    | cons p ps ih =>
      rw [List.foldl_cons,ih,List.forall_mem_cons,← and_assoc]
      exact and_congr_left fun _ => by omega
  obtain ⟨left,right⟩ := pending c h.order
  simp only [startShift,h.grids,List.foldl_nil,
    show List.finRange (rack caps).boards.size = [0,1,2] from rfl,
    List.foldl_cons,h.master,fold,Int.natCast_zero,and_assoc]
  erw [left,right]

structure Span (gs : List Switch) (ds : List SetDac) (cursor : Int) (origin duration : Nat) : Prop where
  origin_le : ∀ z : Int, (origin:Int) ≤ z ↔ 0 ≤ z ∧
    (∀ x ∈ gs.map Switch.tick, -x ≤ z) ∧ (∀ x ∈ ds.map SetDac.tick, -x ≤ z) ∧
    (∀ x ∈ demands 1 (gs.map Switch.tick) 0, x ≤ z) ∧ (∀ x ∈ demands 2 (ds.map SetDac.tick) 0, x ≤ z)
  finish_le : ∀ z : Int, (duration:Int)-origin ≤ z ↔ cursor ≤ z ∧
    (∀ x ∈ releases (gs.map Switch.tick), x ≤ z) ∧ (∀ x ∈ releases (ds.map SetDac.tick), x ≤ z)


theorem span {es} (c : Commands (caps := caps) es gs ds)
    (order : Ordered gs ds) (h : RequestsAt s es) (pos : Positioned s m) :
    Span gs ds s.cursor.b (startShift s+m.lead) m.duration.b := by
  obtain ⟨empty,r,p⟩ := c.deliver order h pos
  obtain ⟨a,b,d,aok,bok,dok,lead,tail⟩ := pos.envelope
  rw [empty] at aok
  change Except.ok (ε := String) (0,0) = .ok a at aok
  cases aok
  obtain ⟨bl,bt⟩ := bounds (gates r) (List.pairwise_map.mpr order.rf) bok
  obtain ⟨dl,dt⟩ := bounds (analogs_cost (caps := caps) p) (List.pairwise_map.mpr order.dac) dok
  constructor
  · intro z
    rw [show ((startShift s + m.lead:Nat):Int) ≤ z ↔
      (startShift s:Int)+b.1 ≤ z ∧ (startShift s:Int)+d.1 ≤ z by omega,bl,dl,pre c h]
    exact ⟨fun ⟨⟨⟨lo,r,p⟩,x⟩,_,y⟩ => ⟨lo,r,p,x,y⟩,
      fun ⟨lo,r,p,x,y⟩ => ⟨⟨⟨lo,r,p⟩,x⟩,⟨lo,r,p⟩,y⟩⟩
  · intro z
    change ((m.logicalDuration.b+(m.lead+m.tail):Nat):Int) - _ ≤ z ↔ _
    rw [show ((m.logicalDuration.b+(m.lead+m.tail):Nat):Int) - ((startShift s + m.lead:Nat):Int) ≤ z ↔
      (m.logicalDuration.b:Int)-startShift s+b.2 ≤ z ∧
      (m.logicalDuration.b:Int)-startShift s+d.2 ≤ z by omega,bt,dt]
    have clock : (m.logicalDuration.b:Int)-startShift s = s.cursor.b := by
      have := pos.clock
      omega
    rw [clock]
    exact ⟨fun ⟨⟨lo,x⟩,_,y⟩ => ⟨lo,x,y⟩,fun ⟨lo,x,y⟩ => ⟨⟨lo,x⟩,lo,y⟩⟩

end Timing
end Pipeline.RTMQ.Point
