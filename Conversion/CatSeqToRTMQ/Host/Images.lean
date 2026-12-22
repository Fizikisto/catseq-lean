import Conversion.CatSeqToRTMQ.Host.Island
import Conversion.CatSeqToRTMQ.Host.RFSelection
import RTMQ.Conversion.ScheduleToMachine.RwgSelector

namespace Conversion.CatSeqToRTMQ.Host
open CatSeq CatSeq.Source.BoardSelection CatSeq.Template CatSeq.Source RTMQ.IR RTMQ.Spec RTMQ.Lowering IslandScheduler
variable {s : Schema} {r : Rig} {caps : RwgCaps}

inductive Identified (cs : Captures s) : CycleExpr × Site (.rwg caps) → Prop where
  | tone (x : Capture s)
      (source : Stages cs key (.rwg caps) [x] [(.fixed key,⟨t,ch,.peripheral (.rwgStage lane spec)⟩)])
      (valid : Certified caps x) :
      Identified cs (.fixed key,⟨t,ch,.peripheral (.rwgStage lane spec)⟩)
  | issue (rf : RFWrite op) : Identified cs (due,⟨t,ch,.peripheral op⟩)

variable {cs : Captures s} {sites : List (CycleExpr × Site (.rwg caps))}

theorem supported (ok : ∀ i ∈ sites, Identified cs i) : RwgOnly caps sites := by
  induction sites with
  | nil => exact .nil
  | cons i sites ih =>
    have tail := ih (fun x hx => ok x (.tail _ hx))
    cases ok i (.head _) with
    | tone => exact .stage tail
    | issue rf => exact .issue rf tail

private theorem supportedWrite {w : ProjectedWrite r s (.rwg caps)}
    (h : SoundRF caps w) : RFWrite w.timed.payload := by
  generalize hw : w.timed.payload = op
  have cmd := h.1
  rw [hw] at cmd
  cases cmd with
  | pdm => exact .pdm
  | strobe => exact .strobe

private theorem inputs {key : Nat} {xs : List (Capture s)}
    (stages : Stages cs key (.rwg caps) xs sites)
    (hw : ∀ x ∈ xs, Certified caps x) :
    ∀ i ∈ sites, Identified cs i := by
  induction xs generalizing sites with
  | nil => cases stages; simp
  | cons x xs ih =>
    cases stages with | more cold hit tail =>
      refine List.forall_mem_cons.mpr ⟨.tone _ (.more cold hit .nil) (hw _ (.head _)),?_⟩
      exact ih tail (fun x h => hw _ (.tail _ h))

theorem identified {lo commits} {ws : List (ProjectedWrite r s (.rwg caps))}
    (h : SiteWrites cs commits lo ws sites) (rf : ∀ w ∈ ws, SoundRF caps w) :
    ∀ i ∈ sites, Identified cs i := by
  induction h with
  | nil => simp
  | step _ _ _ _ _ stages _ ih =>
    have first := rf _ (.head _)
    intro i hi
    rcases List.mem_append.mp hi with left|right
    · exact inputs stages first.2.2 i left
    rcases List.mem_cons.mp right with rfl|mem
    · exact .issue (supportedWrite first)
    exact ih (fun w hw => rf w (.tail _ hw)) i mem

def SourceRow (caps : RwgCaps) (cs : Captures s) (a : Allocation) :=
  (∃ words, a.payload = .words words) ∨
  ∃ t : ToneRow, a.payload = .tone [t] ∧
    ∃ c vars, cs[(a.due.b,t.lane.val)]? = some (c,vars) ∧
      Certified caps c ∧ t.lane.val % 32 < caps.tonesPerPort ∧ ToneSpec.rowWritable caps t.row ∧
      ∀ (b : Binding s) (row : CalendarEntry Work), row.allocation = a → ∃ xs, RowImage cs b row xs

private theorem located {ch time due span cal idx tone varying b mid rows}
    (h : Upload span cal caps idx tone varying due b mid rows)
    (known : Identified (caps := caps) cs
      (due,⟨time,ch,.peripheral (.rwgStage idx tone)⟩)) :
    ∀ x ∈ rows, SourceRow caps cs x := by
  cases known with
  | issue rf => cases rf
  | tone x source auth =>
    have valid := auth.2.1
    cases source
    rename_i key work cold hit tail

    obtain ⟨enabled,_,_,ctx,_,ps,_,stamp,_,_,rfl,_⟩ := h
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨step,_,here⟩ := List.mem_flatMap.mp hr
    obtain ⟨dirty,lane,_⟩ := placedRow_exact step
    have eq : rowAt (x.concrete s.lowerBinding) (placedRow step) = placedRow step := by
      have val : (placedRow step).value =
          (x.concrete s.lowerBinding).rows[(placedRow step).row] := (Rwg.member dirty).2.1
      simp [rowAt,← val]
    have one : SourceRow caps cs (CalendarEntry.allocation
        ⟨step.start,step.width,.tone [placedRow step],ctx,false⟩) := by
      right
      refine ⟨placedRow step,rfl,x,varyingRows work,?_,auth,?_,(Rwg.member dirty).2.2,?_⟩
      · simp only [CalendarEntry.allocation,stamp,lane]
        exact hit
      · rw [lane]; exact enabled
      intro b row hrow
      have d := congrArg Allocation.due hrow
      have p := congrArg Allocation.payload hrow
      refine ⟨_,.tone x (varyingRows work) (placedRow step) ?_ valid ?_⟩
      · simp only [CalendarEntry.allocation] at d
        rw [d,stamp,lane]
        exact hit
      · rw [eq]; exact p
    unfold uploadRows at here
    split at here
    · obtain rfl := List.mem_singleton.mp here
      exact one
    · rcases List.mem_cons.mp here with rfl|h
      · exact .inl ⟨_,rfl⟩
      obtain rfl := List.mem_singleton.mp h
      exact one

theorem sources {span cal varying book leases rows last}
    (alloc : Allocated span cal caps varying book leases sites rows last)
    (known : ∀ i ∈ sites, Identified cs i) :
    ∀ x ∈ rows, SourceRow caps cs x := by
  induction alloc with
  | done => simp
  | stage upload _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with left|right
    · exact located upload (known _ (.head _)) x left
    exact ih (fun i hi => known _ (.tail _ hi)) _ right
  | issue _ _ prep _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with left|right
    · exact .inl (prep.words left)
    exact ih (fun i hi => known _ (.tail _ hi)) _ right

theorem SourceRow.bind {row : CalendarEntry Work} (h : SourceRow caps cs row.allocation)
    (b : Binding s) : ∃ xs, RowImage cs b row xs := by
  rcases h with ⟨xs,payload⟩|auth
  · exact ⟨_,.fixed xs payload⟩
  obtain ⟨_,_,_,_,_,_,_,_,bind⟩ := auth
  exact bind b row rfl

theorem SourceRow.legal {a : Allocation} {t : ToneRow} {c : Capture s} {vars}
    (src : SourceRow caps cs a) (pay : a.payload = .tone [t])
    (hit : cs[(a.due.b,t.lane.val)]? = some (c,vars)) (b : Binding s) :
    Rwg.Legal caps (rowAt (c.concrete b) t) := by
  rcases src with ⟨w,hw⟩|⟨u,payload,x,_,lookup,auth,enabled,allowed,_⟩
  · rw [hw] at pay
    contradiction
  rw [pay] at payload
  cases payload
  rw [hit] at lookup
  cases lookup
  refine ⟨enabled,allowed,Rwg.fits _ _,?_⟩
  intro ctrl
  have result := auth.2.2.valid b t.row ctrl
  rw [auth.1] at result
  exact result

theorem board_images {lo commits} {ws : List (ProjectedWrite r s (.rwg caps))}
    {cal : Calendar Work} {items : List (CalendarEntry Work × Time s)}
    {board servo boundary}
    (h : SiteWrites cs commits lo ws sites) (rf : ∀ w ∈ ws, SoundRF caps w)
    (ok : packBoard (fun _ => none) 0 board sites servo
      (fun due lane => cs[(due.b,lane.val)]?.elim [] Prod.snd) #[] = .ok (cal,boundary))
    (view : items.map Prod.fst = cal.toList.map Prod.snd)
    (b : Binding s) :
    ∃ emit : CalendarEntry Work → List Instr, ∀ i ∈ items, RowImage cs b i.1 (emit i.1) := by
  have auth := identified h rf
  obtain ⟨rows,last,alloc,perm,_⟩ := packBoard_allocated (supported auth) ok
  have attached := sources alloc auth
  have total (row : CalendarEntry Work) :
      ∃ xs, row ∈ items.map Prod.fst → RowImage cs b row xs := by
    by_cases mem : row ∈ items.map Prod.fst
    · rw [view] at mem
      have key : row.allocation ∈ cal.allocations := by
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
        exact List.mem_map.mpr ⟨p,hp,rfl⟩
      obtain ⟨xs,hx⟩ := (attached _ (perm.mem_iff.mp key)).bind b
      exact ⟨xs,fun _ => hx⟩
    exact ⟨[],fun here => False.elim (mem here)⟩
  exact ⟨fun row => (total row).choose,
    fun i hi => (total i.1).choose_spec (List.mem_map_of_mem hi)⟩

end Conversion.CatSeqToRTMQ.Host

namespace CatSeq.Source
open RTMQ.IR RTMQ.Spec RTMQ.Lowering RTMQ.Lowering.IslandScheduler
  Conversion.CatSeqToRTMQ.Host Template

theorem RowImage.unique {s : Schema} {cs : Captures s} {row : CalendarEntry Work}
    {b : Binding s} {xs ys : List Instr} (x : RowImage cs b row xs) (y : RowImage cs b row ys) :
    xs = ys := by
  cases x with
  | fixed xs h =>
    cases y with
    | fixed ys g => rw [h] at g; cases g; rfl
    | tone _ _ _ _ _ g => rw [h] at g; contradiction
  | tone a u t f _ h =>
    cases y with
    | fixed _ g => rw [h] at g; contradiction
    | tone z v r j _ g =>
      rw [h] at g
      have eq := List.cons.inj (Work.tone.inj g) |>.1
      have lane := congrArg ToneRow.lane eq
      change t.lane = r.lane at lane
      rw [lane,j] at f
      cases f
      have rowEq := congrArg (rowAt (a.concrete b)) eq
      exact congrArg ToneRow.words rowEq

end CatSeq.Source
