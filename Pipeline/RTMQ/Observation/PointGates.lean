import Pipeline.RTMQ.Observation.PointDates
import Pipeline.RTMQ.Host.RwgSchedule

namespace Pipeline.RTMQ.Point
open CatSeq CatSeq.Source CatSeq.Template RTMQ.Spec RTMQ.IR RTMQ.Lowering
open Host.Coherent IslandScheduler ImageReplay CommitLog
variable {caps : RwgCaps} {k : BoardKind} {shift base t : Nat}

namespace GateExecution
abbrev Sites (caps : RwgCaps) := List (Scheduling.CycleExpr × Site (.rwg caps))

variable {gs : List Switch} {ss : Sites caps} {prior : Word} {xs : List Allocation}
    {cal : Calendar Work} {items : List FixedItem} {emit : DataRow → List Instr}

theorem allowed (h : Mono.Rows (Dated base) ss (switches prior gs)) : RwgOnly caps ss := by
  induction gs generalizing ss prior with
  | nil => cases h; exact .nil
  | cons g gs ih =>
    cases h with
    | @cons p _ _ _ first rest =>
      obtain ⟨key,desired,ch,op⟩ := p
      obtain ⟨_,eq⟩ := first
      change op = .peripheral (.pdmWrite (g.write prior)) at eq
      subst op
      exact .issue .pdm (ih rest)

inductive GateRows (base : Nat) : Word → List Switch → List Allocation → Prop where
  | done {w} : GateRows base w [] []
  | issue {w} {key : Nat} {g : Switch} {gs : List Switch} {is rest : List Allocation}
      (time : (key:Int) = base+g.tick)
      (chunk : PdmChunk key (g.write w) is)
      (tail : GateRows base (g.write w) gs rest) :
      GateRows base w (g::gs) (is ++ rest)

theorem placed {varying book leases last} (h : Mono.Rows (Dated base) ss (switches prior gs))
    (code : Allocated 0 cal caps varying book leases ss xs last) :
    GateRows base prior gs xs := by
  induction gs generalizing ss prior book leases xs with
  | nil => cases h; cases code;exact .done
  | cons g gs ih =>
    cases h with
    | @cons p _ _ _ first rest =>
      obtain ⟨key,desired,ch,op⟩ := p
      obtain ⟨time,eq⟩ := first
      change op = .peripheral (.pdmWrite (g.write prior)) at eq
      subst op
      cases code with
      | issue _ lower pos tail =>
        exact .issue time (pdmChunk lower pos) (ih rest tail)

theorem GateRows.order (h : GateRows base prior gs xs)
    (lt : gs.Pairwise (fun x y => x.tick < y.tick)) :
    xs.Pairwise (fun x y => x.start.b ≤ y.start.b) ∧
    ∀ a ∈ xs, ∃ g ∈ gs, (base:Int)+g.tick ≤ a.start.b + (1:Int) := by
  induction h with
  | done => exact ⟨.nil,by simp⟩
  | @issue w key g gs is rest time chunk _ ih =>
    obtain ⟨before,after⟩ := List.pairwise_cons.mp lt
    obtain ⟨sorted,source⟩ := ih after
    have lower : ∀ a ∈ rest, key ≤ a.start.b := by
      intro a ha
      obtain ⟨y,hy,le⟩ := source a ha
      have := before y hy
      omega
    have later : ∀ a ∈ rest, ∃ x ∈ g::gs, (base:Int)+x.tick ≤ a.start.b + (1:Int) := by
      intro a ha
      obtain ⟨y,hy,le⟩ := source a ha
      exact ⟨_,.tail _ hy,le⟩
    cases chunk with
    | short eq _ _ _ _ =>
      exact ⟨.cons (eq.symm ▸ lower) sorted,List.forall_mem_cons.mpr ⟨⟨_,.head _,by omega⟩,later⟩⟩
    | pair early _ _ _ eq _ _ _ =>
      refine ⟨.cons ?_ (.cons (eq.symm ▸ lower) sorted),List.forall_mem_cons.mpr
        ⟨⟨_,.head _,by omega⟩,List.forall_mem_cons.mpr ⟨⟨_,.head _,by omega⟩,later⟩⟩⟩
      exact List.forall_mem_cons.mpr ⟨by omega,fun a ha => by have := lower a ha;omega⟩


theorem GateRows.literals (h : GateRows base prior gs xs) : ∀ a ∈ xs, Literal a := by
  induction h with
  | done => simp
  | issue _ chunk _ ih =>
    cases chunk with
    | short _ _ len pay _ =>
      exact List.forall_mem_cons.mpr ⟨⟨_,pay,len.symm⟩,ih⟩
    | pair _ _ one hi _ _ len lo =>
      exact List.forall_mem_cons.mpr ⟨⟨_,hi,one.symm⟩,List.forall_mem_cons.mpr ⟨⟨_,lo,len.symm⟩,ih⟩⟩

theorem projected {varying book leases last}
    (h : Mono.Rows (Dated base) ss (switches prior gs))
    (order : gs.Pairwise (fun x y => x.tick < y.tick))
    (code : Allocated 0 cal caps varying book leases ss xs last)
    (perm : cal.allocations.Perm xs) (clock : Timeline base t cal items) :
    GateRows base prior gs (Response.rowsOf items) := by
  have rows := placed h code
  have exactPerm : (Response.rowsOf items).Perm xs := by
    unfold Response.rowsOf
    rw [clock.clock.view]
    exact perm
  have sort : (Response.rowsOf items).Pairwise (fun x y => x.start.b < y.start.b) :=
    List.pairwise_map.mpr clock.clock.sorted
  have distinct := sort.imp (fun q => Nat.ne_of_lt q)
  have ne := (exactPerm.pairwise_iff (fun {_ _} => Ne.symm)).mp distinct
  have strict := ((rows.order order).1.and ne).imp (fun p => Nat.lt_of_le_of_ne p.1 p.2)
  rw [List.Perm.eq_of_pairwise (fun _ _ _ _ a b => False.elim (Nat.lt_asymm a b))
    sort strict exactPerm]
  exact rows

/-- RF port history at physical time, retaining all unrelated RWG fields. -/
inductive Gates (zero : Int) : Word → List Switch → RwgState caps → RwgState caps →
    List ImageReplay.Event → Prop where
  | done {v s} : Gates zero v [] s s []
  | next {v s y es} {g : Switch} {gs : List Switch}
      (more : Gates zero (g.write v) gs {s with pdm := g.write v &&& 0x7777} y es) :
      Gates zero v (g::gs) s y (⟨(zero+g.tick).toNat,.pdm (g.write v &&& 0x7777)⟩::es)


theorem effects (h : GateRows base prior gs (Response.rowsOf items))
    (uniform : ∀ i ∈ items, Uniform base emit i) (x : RwgState caps) (t : Nat) :
    ∃ y obs, Effects ∅ Schema.empty.lowerBinding ((t:Int)+base) emit items x free y obs ∧
      Gates ((t:Int)+base) prior gs x y obs := by
  generalize eq : Response.rowsOf items = rows at h
  induction h generalizing items x with
  | done =>
    cases items with
    | nil => exact ⟨_,_,.done,.done⟩
    | cons _ _ => contradiction
  | @issue w key g gs is rest time chunk _ ih =>
    cases chunk with
    | short stamp _ _ pay upper =>
      cases items with
      | nil => contradiction
      | cons i items =>
        obtain ⟨rfl,tail⟩ := List.cons.inj eq
        obtain ⟨u,us⟩ := List.forall_mem_cons.mp uniform
        have wi := u.emitted pay
        change i.1.start.b = key at stamp
        have tick : (t:Int)+base+begins Schema.empty.lowerBinding i =
            (((t:Int)+base+g.tick).toNat:Int) := by rw [u.begins_at];omega
        obtain ⟨y,es,eff,more⟩ := ih us {x with pdm := g.write w &&& 0x7777} tail
        have act := Action.pdm x (g.write w) free ((t:Int)+base+g.tick).toNat true (fun _ => upper)
        simp only [↓reduceIte,List.length_nil,Int.natCast_zero,Int.sub_zero,List.nil_append,
          ←tick,←wi] at act
        exact ⟨_,_,.cons (.fixed pay) act eff,.next more⟩
    | pair early first one hi stamp due _ lo =>
      cases items with
      | nil => contradiction
      | cons i items =>
        cases items with
        | nil => simp [Response.rowsOf] at eq
        | cons j items =>
          obtain ⟨rfl,eq1⟩ := List.cons.inj eq
          obtain ⟨rfl,tail⟩ := List.cons.inj eq1
          obtain ⟨u,us⟩ := List.forall_mem_cons.mp uniform
          obtain ⟨v,vs⟩ := List.forall_mem_cons.mp us
          have wi := u.emitted hi
          have wj := v.emitted lo
          simp only [CalendarEntry.allocation] at early first one stamp due
          have glue : Joined i j := ⟨by omega,by omega,by omega,u.1.trans v.1.symm,_,_,hi,lo⟩
          have near : begins Schema.empty.lowerBinding i + i.1.length =
              begins Schema.empty.lowerBinding j := by rw [u.begins_at,v.begins_at];omega
          have tick : (t:Int)+base+begins Schema.empty.lowerBinding i =
              (((t:Int)+base+g.tick).toNat:Int) - 1 := by rw [u.begins_at];omega
          obtain ⟨y,es,eff,more⟩ := ih vs {x with pdm := g.write w &&& 0x7777} tail
          have act := Action.pdm x (g.write w) free ((t:Int)+base+g.tick).toNat false (by simp)
          simp only [Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil,
            Nat.zero_add,Int.natCast_one,←tick] at act
          rw [←wi,←wj] at act
          exact ⟨_,_,.joined glue near act eff,.next more⟩


private theorem switch_times (prior : Word) (gs : List Switch) :
    (switches prior gs).map Prod.fst = gs.map Switch.tick := by
  induction gs generalizing prior with
  | nil => rfl
  | cons g gs ih => rw [switches,List.map_cons,List.map_cons,ih]

theorem gates {m : RigidIsland (rack caps) Point.dom} {im}
    (cap : im.size ≤ ichCapacity) (layout : Point.Layout m 1 im (ending (caps := caps) 1))
    (h : Mono.Rows (Located (k := .rwg caps) shift) (m.sites 1) (switches prior gs))
    (order : gs.Pairwise (fun x y => x.tick < y.tick)) (x : RwgState caps) (t : Nat) :
    ∃ y es, Fragment im (ending (caps := caps) 1) t m.duration.b x y es ∧
      Gates ((t:Int)+(shift+m.lead:Nat)) prior gs x y es := by
  apply segment (s := Schema.empty) (base := shift+m.lead) _ cap layout
  intro sites cal ok packed
  have lt : ((switches prior gs).map Prod.fst).Pairwise (· < ·) := by
    rw [switch_times,List.pairwise_map];exact order
  obtain ⟨datedSites,_⟩ := ordered_ops (m := m) (i := 1) h
    (List.pairwise_map.mp lt) (fun _ => rfl) ok
  obtain ⟨items,time⟩ := timeline packed (shift+m.lead) t
  obtain ⟨_,_,pack⟩ := packed
  obtain ⟨_,_,code,perm,_⟩ := packBoard_allocated (allowed datedSites) pack
  have rows := projected datedSites order code perm time
  obtain ⟨emit,a⟩ := time.literal rows.literals
  obtain ⟨y,es,eff,obs⟩ := effects (emit := emit) rows
    (fun i hi => ⟨time.fixed i hi,(a.shape i hi).1⟩) x t
  exact ⟨y,es,∅,_,emit,a,eff,obs⟩

end GateExecution
end Pipeline.RTMQ.Point
