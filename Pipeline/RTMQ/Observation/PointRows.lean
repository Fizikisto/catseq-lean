import Pipeline.RTMQ.Observation.PointBarrier
import Pipeline.RTMQ.Host.RowStream
namespace Pipeline.RTMQ.Point
open CatSeq RTMQ.Spec RTMQ.IR RTMQ.Lowering
open RTProgramCompiler Host.Coherent IslandScheduler ImageReplay CommitLog CatSeq.Source CatSeq.Template
variable {s : Schema} {caps : RwgCaps} {B : Type} [BoardIO B] [Logged B] [Observer B]
variable {im : Array Word} {base n t : Nat} {items : List (Item s)}
variable {rows : List Point.Cell} {emit : Row → List Instr}

/-- The fixed calendar can use the same row semantics at constant offset.
Only the direct value of a scheduled row is used. -/
structure Aligned (s : Schema) (base : Nat) (rows : List Point.Cell)
    (items : List (Item s)) (emit : Row → List Instr) : Prop where
  view : items.map Prod.fst = rows.map Prod.snd
  offset : ∀ i ∈ items, (i.2.eval s.lowerBinding).cycles = -(base:Int)
  shape : ∀ i ∈ items, Point.Plain i.1.payload (emit i.1) ∧ (emit i.1).length = i.1.length

private theorem Aligned.placed (h : Aligned s base rows items emit) :
    ∃ xs, Point.Rows rows xs ∧ ∀ (arm finish : Nat) ps, Point.Gaps finish arm xs ps →
      RowStream s.lowerBinding emit ((finish:Int)-base) ((arm:Int)-base) items
        (ps.flatMap (·.emit 0)) := by
  induction items generalizing rows with
  | nil =>
    have e := h.view
    cases rows <;> try contradiction
    refine ⟨[],.nil,?_⟩
    intro arm finish ps g
    cases g with
    | done d =>
      obtain ⟨le,hi,w⟩ := d.sound
      rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,w]
      exact .done (by omega) hi
  | cons i is ih =>
    have e := h.view
    cases rows with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨head,tail⟩ := List.cons.inj e
      have o := h.offset i (.head _)
      obtain ⟨plain,width⟩ := h.shape i (.head _)
      obtain ⟨xs,z,g⟩ := ih (rows := rs) ⟨tail,fun j hj => h.offset j (.tail _ hj),
        fun j hj => h.shape j (.tail _ hj)⟩
      refine ⟨_,.cons (row := r) (ws := emit i.1) (by rw [← head];exact plain) z,?_⟩
      intro arm finish ps gaps
      cases gaps with
      | next d more =>
        obtain ⟨le,hi,w⟩ := d.sound
        have rest := g _ _ _ more
        have ht : begins s.lowerBinding i = -(base:Int)+r.2.start.b := by
          unfold begins
          rw [o,head]
        rw [List.flatMap_cons,w,List.flatMap_cons,← List.append_assoc]
        refine RowStream.cons (b := s.lowerBinding) (x := i) (d := r.2.start.b-arm) ?_ hi width ?_
        · omega
        rwa [show begins s.lowerBinding i + i.1.length =
          (((r.2.start.b + (emit i.1).length : Nat) : Int)-base) by omega]


variable {m : RigidIsland (rack caps) Point.dom} {i : BoardId (rack caps)}

theorem segment {x : B} (post : B → List Event → Prop)
    (cap : im.size ≤ ichCapacity) (layout : Point.Layout m i im (ending i))
    (rows : ∀ sites cal, orderedDetailed m i = .ok sites → Point.Packed i.val sites cal →
      ∃ y es, ∃ (cs : Captures s) (items : List (Item s)) (emit : Row → List Instr),
        Aligned s base cal.toList items emit ∧
        Effects cs s.lowerBinding ((t:Int)+base) emit items x free y es ∧ post y es) :
    ∃ y es, Fragment im (ending i) t m.duration.b x y es ∧ post y es := by
  obtain ⟨sites,cal,ok,packed,words⟩ := layout
  obtain ⟨y,es,cs,items,emit,h,eff,spec⟩ := rows sites cal ok packed
  obtain ⟨xs,entries,placed⟩ := h.placed
  obtain ⟨ps,tail,gaps,safe,code⟩ := words xs entries
  refine ⟨_,_,Fragment.of_layout cap code safe ?_,spec⟩
  intro v ready board clock fresh room
  obtain ⟨u,run,f,q,pc,last,bd,sent,frame⟩ := RowStream.run (placed _ _ _ gaps) eff
    ready fresh board (by omega) trivial room
  exact ⟨u,run,f,q,pc,by omega,bd,sent,frame⟩


theorem idle (x : B) (cap : im.size ≤ ichCapacity) (layout : Point.Layout m 0 im (ending (caps := caps) 0))
    (empty : m.sites 0 = []) : Fragment im dispatch t m.duration.b x x [] := by
  suffices q : ∃ y es, Fragment im dispatch t m.duration.b x y es ∧ y = x ∧ es = [] by
    obtain ⟨_,_,run,rfl,rfl⟩ := q
    exact run
  apply segment (s := Schema.empty) (base := 0) _ cap layout
  rintro sites cal h ⟨_,_,pack⟩
  simp only [orderedDetailed,empty,List.mapM_nil] at h
  cases h
  have rows := packBoard_ordered (xs := []) .nil .nil pack
  have blank : cal.toList = [] := List.map_eq_nil_iff.mp rows
  exact ⟨x,[],∅,[],fun _ => [],⟨by rw [blank];rfl,by simp,by simp⟩,.done,rfl,rfl⟩

structure Images (m : RigidIsland (rack caps) Point.dom)
    (images : BoardId (rack caps) → Array Word) : Prop where
  plan : ∀ i, Point.Layout m i (images i) (ending i)
  cap : ∀ i, (images i).size ≤ ichCapacity

theorem broadcast_images {env : RigEnv (rack caps)} {plans}
    (ok : checkLayout (fabric caps) env (.island m) = .ok plans) :
    Images m (fun i => (plans i).image 0) :=
  ⟨fun i => broadcast_layout ok (end_broadcast i),
    fun i => linkProgram_capacity ((plans i).linked 0)⟩

theorem domain_images {env : RigEnv (rack caps)} {plans}
    (ok : layoutMembers (cluster caps) env (.island m) = .ok plans) :
    Images m (fun i => (plans ⟨i,(coordinated_end i).1⟩).image 0) :=
  ⟨fun i => member_layout ok (coordinated_end i).1 (coordinated_end i).2,
    fun i => linkProgram_capacity ((plans ⟨i,(coordinated_end i).1⟩).linked 0)⟩

end Pipeline.RTMQ.Point
