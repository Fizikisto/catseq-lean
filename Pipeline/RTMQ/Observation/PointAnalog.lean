import Pipeline.RTMQ.Observation.PointDates
import Pipeline.RTMQ.Host.RspProjection

namespace Pipeline.RTMQ.Point
open CatSeq CatSeq.Source CatSeq.Template RTMQ.Spec RTMQ.IR RTMQ.Lowering
open Host.Coherent IslandScheduler ImageReplay CommitLog
variable {caps : RwgCaps} {k : BoardKind} {shift base t : Nat}

namespace AnalogExecution
open Servo Response
variable {ds : List SetDac} {ss : Sites} {items : List FixedItem} {emit : DataRow → List Instr}

theorem allowed (h : Mono.Rows (Dated base) ss (analogs ds)) : RspOnly ss := by
  induction ds generalizing ss with
  | nil => cases h; simp [RspOnly]
  | cons d ds ih =>
    cases h with
    | cons p rest => exact List.forall_mem_cons.mpr ⟨⟨_,p.2,.dac⟩,ih rest⟩

private theorem no_fields {i ys} (h : Mono.Rows (Dated base) ss (analogs ds))
    (first : First ss i ys) : False := by
  induction first generalizing ds with
  | skip _ _ ih =>
    cases ds with
    | nil => cases h
    | cons _ _ => cases h with | cons _ tail => exact ih tail
  | servo =>
    cases ds with
    | nil => cases h
    | cons _ _ =>
      cases h with
      | cons p _ => cases p.2

inductive AnalogRows (base : Nat) : List FixedItem → List SetDac → Prop where
  | done : AnalogRows base [] []
  | write {items : List FixedItem} {ds : List SetDac} {x y : FixedItem} {d : SetDac} {key : Nat}
      (time : (key:Int) = base+d.tick)
      (pair : Pair key (.dacInp d.channel d.value) x.1.allocation y.1.allocation)
      (rest : AnalogRows base items ds) :
      AnalogRows base (x::y::items) (d::ds)

private theorem derive_rows (h : Mono.Rows (Dated base) ss (analogs ds))
    (code : Servo.Sequence .idle ss (rowsOf items)) :
    AnalogRows base items ds := by
  induction ds generalizing items ss with
  | nil =>
    cases h
    cases items with
    | nil => exact .done
    | cons _ _ => cases code with | field _ first _ _ => cases first
  | cons d ds ih =>
    cases h with
    | @cons x _ xs _ p rest =>
      obtain ⟨key,desired,ch,op⟩ := x
      obtain ⟨time,eq⟩ := p
      change op = .peripheral (.dacInp d.channel d.value) at eq
      subst op
      cases items with
      | nil => cases code
      | cons i items =>
        cases items with
        | nil =>
          cases code with
          | field _ first _ _ => cases first with | skip _ more => exact (no_fields rest more).elim
        | cons j items =>
          cases code with
          | field _ first _ _ => cases first with | skip _ more => exact (no_fields rest more).elim
          | issue pair done tail =>
            cases done
            exact .write time pair (ih rest tail)

theorem literals (h : AnalogRows base items ds) : ∀ a ∈ rowsOf items, Literal a := by
  induction h with
  | done => simp [rowsOf]
  | write _ pair _ ih =>
    obtain ⟨p,q,len,_,_,_,_,_,w⟩ := pair
    exact List.forall_mem_cons.mpr ⟨⟨_,p,len.symm⟩, List.forall_mem_cons.mpr ⟨⟨_,q,w.symm⟩,ih⟩⟩


theorem effects (h : AnalogRows base items ds)
    (uniform : ∀ i ∈ items, Uniform base emit i) (x : RspState) (t : Nat) :
    ∃ y obs, Effects ∅ Schema.empty.lowerBinding ((t:Int)+base) emit items x free y obs ∧
      Observed ((t:Int)+base) (view x) (analogs ds) (view y) obs := by
  induction h generalizing x with
  | done => exact ⟨_,_,.done,.nil⟩
  | @write is ds i j d key time pair _ ih =>
    obtain ⟨u,us⟩ := List.forall_mem_cons.mp uniform
    obtain ⟨v,rest⟩ := List.forall_mem_cons.mp us
    obtain ⟨pre,last,len,pos,adj,eq,atKey,first,_⟩ := pair
    have wi := u.emitted pre
    have wj := v.emitted last
    simp only [CalendarEntry.allocation] at len pos adj eq atKey first
    have glue : Joined i j := ⟨by omega,by omega,by omega,u.1.trans v.1.symm,_,_,pre,last⟩
    have near : begins Schema.empty.lowerBinding i + i.1.length =
        begins Schema.empty.lowerBinding j := by rw [u.begins_at,v.begins_at];omega
    have plain : Finish .idle (.dacInp d.channel d.value) .idle := .plain .dac
    obtain ⟨z,next,o,obs,after,act⟩ :=
      commit (state := x) (x := view x) rfl plain ((t:Int)+base+d.tick).toNat
    obtain ⟨y,events,tail,more⟩ := ih rest next
    change view next = z at after
    rw [after] at more
    have tick : (t:Int)+base+begins Schema.empty.lowerBinding i =
        (((t:Int)+base+d.tick).toNat:Int) -
        (trailer (RspOp.lower (.dacInp d.channel d.value) 19)).length := by
      rw [u.begins_at]; omega
    rw [start,←tick] at act
    unfold transactionWords at act
    rw [←wi,←wj] at act
    exact ⟨_,_,.joined glue near act tail,.cons obs more⟩

theorem analog {m : RigidIsland (rack caps) Point.dom} {im}
    (cap : im.size ≤ ichCapacity) (layout : Point.Layout m 2 im (ending (caps := caps) 2))
    (h : Mono.Rows (Located (k := .rsp) shift) (m.sites 2) (analogs ds))
    (order : ds.Pairwise (fun x y => x.tick < y.tick)) (x : RspState) (t : Nat) :
    ∃ y es, Fragment im (ending (caps := caps) 2) t m.duration.b x y es ∧
      Observed ((t:Int)+(shift+m.lead:Nat)) (view x) (analogs ds) (view y) es := by
  apply segment (s := Schema.empty) (base := shift+m.lead) _ cap layout
  intro sites cal ok packed
  obtain ⟨datedSites,sorted⟩ := ordered_ops (m := m) (i := 2) h
    (List.pairwise_map.mpr order) (fun _ => rfl) ok
  obtain ⟨items,time⟩ := timeline packed (shift+m.lead) t
  obtain ⟨_,_,pack⟩ := packed
  obtain ⟨_,trans,perm⟩ := Servo.scheduled (allowed datedSites) pack
  have rows := derive_rows datedSites (Response.ordered time.clock trans perm
    ⟨fun _ _ => Nat.zero_le _,sorted⟩)
  obtain ⟨emit,a⟩ := time.literal (literals rows)
  obtain ⟨y,es,eff,obs⟩ := effects (emit := emit) rows
    (fun i hi => ⟨time.fixed i hi,(a.shape i hi).1⟩) x t
  exact ⟨y,es,∅,_,emit,a,eff,obs⟩

end AnalogExecution
end Pipeline.RTMQ.Point
