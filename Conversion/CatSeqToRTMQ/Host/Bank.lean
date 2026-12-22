import Conversion.CatSeqToRTMQ.Host.Images
import Conversion.CatSeqToRTMQ.Host.Staging

namespace Conversion.CatSeqToRTMQ.Host
open CatSeq CatSeq.Template CatSeq.Source RTMQ.IR RTMQ.Spec RTMQ.Lowering IslandScheduler Rwg
open Scheduling.Placement.Timeline
variable {s : Schema} {caps : RwgCaps}

/-- The operand is indexed by the original issue key, never by the
    preloaded row's earlier execution time. -/
abbrev Operands := Nat → Fin 128 → ToneSpec

def stageRow (args : Operands) (table : ToneTable) (a : Allocation) :=
  match a.payload with
  | .tone [t] => store table (rowAt (args a.due.b t.lane) t)
  | _ => table

private theorem oneCell (args : Operands) (a : Allocation) (i : Fin 11) (lane : Fin 128)
    {u v : ToneTable} (agree : u[i][lane] = v[i][lane]) :
    (stageRow args u a)[i][lane] = (stageRow args v a)[i][lane] := by
  unfold stageRow
  split
  · rw [store_get,store_get,agree]
  exact agree

private theorem otherLane (args : Operands) (a : Allocation) (i : Fin 11) (lane : Fin 128)
    (v : ToneTable) (other : ¬a.onLane lane) :
    (stageRow args v a)[i][lane] = v[i][lane] := by
  unfold stageRow
  split
  · rename_i t pay
    have ne : lane ≠ t.lane := fun e => other ((Allocation.onLane_iff _ _).mpr ⟨t,pay,e.symm⟩)
    rw [store_get]; simp [rowAt,ne]
  rfl

private theorem onLane (args : Operands) (xs : List Allocation) (i : Fin 11) (lane : Fin 128)
    {u v : ToneTable} (agree : u[i][lane] = v[i][lane]) :
    (xs.foldl (stageRow args) u)[i][lane] =
      ((xs.filter (Allocation.onLane lane)).foldl (stageRow args) v)[i][lane] := by
  induction xs generalizing u v with
  | nil => exact agree
  | cons a xs ih =>
    rw [List.foldl_cons,List.filter_cons]
    split
    · exact ih (oneCell args a i lane agree)
    · rename_i miss
      exact ih ((otherLane args a i lane u miss).trans agree)

theorem slice_eq (args : Operands) (v : ToneTable) (lane : Fin 128)
    {xs ys : List Allocation}
    (same : xs.filter (Allocation.onLane lane) = ys.filter (Allocation.onLane lane)) :
    slice (xs.foldl (stageRow args) v) lane = slice (ys.foldl (stageRow args) v) lane := by
  apply Vector.ext
  intro j hj
  let i : Fin 11 := ⟨j,hj⟩
  change (slice _ _)[i] = (slice _ _)[i]
  rw [slice_get,slice_get,onLane args xs i lane (v := v) rfl,onLane args ys i lane (v := v) rfl,same]

variable {idx : Fin 128} {tone : ToneSpec} {known : KnownRows}

private theorem arranged {ctx : Deadline} {c : Calendar Work} {span hi lo prev} {more : List ToneRow}
    {ps : List (Positioned ((tone.dirtyRows idx caps known).map prepareRow))}
    (chain : (c.timeline span).Chain (·.preservesSelector) hi lo prev (more.map prepareRow) ps)
    (args : Operands) (t : ToneTable) :
    let rows := (ps.flatMap (uploadRows ctx (.words [selectBank fteAddr idx.val]))).map CalendarEntry.allocation
    rows.foldl (stageRow args) t =
      (more.map (rowAt (args ctx.calibratedIssueCycle.b idx))).foldl store t := by
  induction more generalizing ps lo prev t with
  | nil => cases chain; rfl
  | cons r rs ih =>
    cases chain with
    | @cons _ _ _ _ p ps data _ _ _ tail =>
      have lane : p.data.lane = idx := (placedRow_exact p).2.1
      change p.data = r at data
      subst r
      simp only [List.map_cons,List.foldl_cons,List.flatMap_cons,List.map_append,List.foldl_append]
      rw [ih tail]
      unfold uploadRows
      split <;> simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,
        CalendarEntry.allocation,stageRow,placedRow,rowAt,store,lane]

variable {args : Operands} {span : Nat} {cal : Calendar Work} {cs : Captures s}

theorem bank_upload {c : Capture s} {work : List (Materialization s)} {key : Nat}
    {before after : Booking} {rows : List Allocation} {base table target}
    (cold : lowerCapture c = .ok work) (ok : c.AmpField)
    (upload : Upload span cal c.caps c.lane (c.concrete s.lowerBinding)
      (varyingRows work) (.fixed key) before after rows)
    (staged : Staged c.caps base before.staging table target)
    (b : Binding s) (value : args key c.lane = c.concrete b) :
    Staged c.caps base after.staging (rows.foldl (stageRow args) table)
      (fun x => if x = c.lane then (c.concrete b).rows else target x) := by
  obtain ⟨_,_,_,ctx,_,_,_,stamp,_,chain,rfl,eq⟩ := upload
  rw [eq,arranged (ctx := ctx) chain,stamp]
  simp only [Scheduling.CycleExpr.fixed,value]
  exact stage_binding staged cold ok b

theorem bank_strobe {varying b mid d sites before after leases ls rows xs}
    (alloc : Allocated span cal caps varying b leases sites rows d)
    (cut : rows = before ++ after)
    (left : Allocated span cal caps varying b leases earlierSites before mid)
    (right : Allocated span cal caps varying mid ls laterSites after d)
    (key : Nat) (past : ∀ i ∈ earlierSites, i.1.b ≤ key)
    (future : ∀ i ∈ laterSites, key ≤ i.1.b)
    (perm : List.Perm xs rows)
    (sorted : xs.Pairwise fun a b => a.start.b < b.start.b)
    (lane : Fin 128) (fence : key + parUpdCycles ≤ mid.toneReady[lane.val/32].b)
    {base table target}
    (staged : Staged caps base mid.staging (before.foldl (stageRow args) table) target) :
    ∀ i : Fin 11, (slice ((xs.filter (fun a => a.start.b < key)).foldl (stageRow args) table) lane)[i] =
      if ToneSpec.rowWritable caps i then (target lane)[i] else base[i][lane] := by
  have order := alloc.at_strobe cut left right key past future perm sorted lane fence
  rw [List.filter_filter] at order
  have eq : (xs.filter (fun a => a.start.b < key)).filter (Allocation.onLane lane) =
      before.filter (Allocation.onLane lane) := by
    rw [List.filter_filter,← order]
    simp only [Bool.and_comm]
  intro i
  rw [slice_eq args table lane eq,slice_get]
  exact staged.rows lane i

def stepTarget (args : Operands) (target : Fin 128 → Vector Word 11)
    (site : CycleExpr × Site (.rwg caps)) :=
  match site.2.op with
  | .peripheral (.rwgStage lane _) =>
      fun i => if i = lane then (args site.1.b lane).rows else target i
  | _ => target

theorem targets {sites : List (CycleExpr × Site (.rwg caps))}
    {b : Binding s} {before after : Booking} {leases rows} {base table target}
    (known : ∀ i ∈ sites, Identified cs i)
    (values : ∀ key lane (x : Capture s) vars, cs[(key,lane.val)]? = some (x,vars) →
      args key lane = x.concrete b)
    (alloc : Allocated span cal caps (fun due lane => cs[(due.b,lane.val)]?.elim [] Prod.snd)
      before leases sites rows after)
    (start : Staged caps base before.staging table target) :
    Staged caps base after.staging (rows.foldl (stageRow args) table)
      (sites.foldl (stepTarget args) target) := by
  induction alloc generalizing table target with
  | done => exact start
  | stage upload _ ih =>
    rw [List.foldl_append,List.foldl_cons]
    apply ih (fun i hi => known _ (.tail _ hi))
    cases known _ (.head _) with
    | issue rf => cases rf
    | tone x source auth =>
      obtain ⟨hw,valid,_ctrl⟩ := auth
      cases source
      rename_i key work cold hit _
      have arg := values key x.lane x _ hit
      simp only [Scheduling.CycleExpr.fixed,hit,Option.elim_some] at upload
      subst caps
      simp only [stepTarget,Scheduling.CycleExpr.fixed,arg]
      exact bank_upload cold valid upload start b arg
  | @issue op p due before mid leases next xs rest ys last desired ch rf lower prep more ih =>
    have fixed : xs.foldl (stageRow args) table = table := by
      have all := fun a (ha : a ∈ xs) => prep.words ha
      clear prep
      induction xs generalizing table with
      | nil => rfl
      | cons a xs ih =>
        obtain ⟨w,pay⟩ := all _ (.head _)
        rw [List.foldl_cons,show stageRow args table a = table by simp [stageRow,pay]]
        exact ih start (fun y hy => all y (.tail _ hy))
    rw [List.foldl_append,List.foldl_cons,fixed]
    apply ih (fun i hi => known _ (.tail _ hi))
    obtain ⟨_,_,_,_,_,charge,rfl,_⟩ := prep
    cases rf <;> simp only [stepTarget,charge.staging] <;> exact start

end Conversion.CatSeqToRTMQ.Host
