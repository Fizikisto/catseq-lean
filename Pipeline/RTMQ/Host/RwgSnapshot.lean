import Conversion.CatSeqToRTMQ.Host.Intent
import Pipeline.RTMQ.Host.RwgBoard

open CatSeq Conversion.CatSeqToRTMQ.Host
namespace Pipeline.RTMQ.Host.Coherent
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source BoardSelection IslandScheduler
open ImageReplay Rwg CalendarProof

variable {extra : List BoardDescriptor}
variable {caps : RwgCaps} {cal : Calendar Work} {s : Schema} {r : Rig}
    {b : Binding s} {cs : Captures s} {args : Operands}
    {keys : List (RFKey r s caps)} {k : RFKey r s caps}
    {sites : List (CycleExpr × Site (.rwg caps))} {lo key : Nat} {varying book mid leases rows last}
    {commits : Std.TreeMap Nat (Packet r s)}

abbrev Desired := Fin 128 → Vector Word 11

def assign (word : Capture s → ToneSpec) (prior : Desired) (c : Capture s) : Desired :=
  fun lane => if lane = c.lane then (word c).rows else prior lane

def nextTable (word : Capture s → ToneSpec) (prior : Desired)
    (w : ProjectedWrite r s (.rwg caps)) : Desired :=
  w.captures.foldl (assign word) prior

theorem stage_key {xs : List (Capture s)} (stages : Stages cs key (.rwg caps) xs sites) :
    ∀ i ∈ sites, i.1.b = key := by
  induction xs generalizing sites with
  | nil => cases stages; simp
  | cons _ _ ih =>
    cases stages with | more _ _ tail => exact List.forall_mem_cons.mpr ⟨rfl,ih tail⟩

theorem Keyed.rest (h : Keyed cs commits lo keys sites) : ∀ i ∈ sites, lo ≤ i.1.b := by
  induction h with
  | nil => simp
  | step order _ _ _ _ stages _ ih =>
    intro i hi
    rcases List.mem_append.mp hi with mem|main
    · rwa [stage_key stages i mem]
    rcases List.mem_cons.mp main with rfl|mem
    · exact order
    exact Nat.le_trans (Nat.le_succ_of_le order) (ih i mem)

theorem batch_target {xs : List (Capture s)}
    (stages : Stages cs key (.rwg caps) xs sites)
    (values : ∀ j (lane : Fin 128) (x : Capture s) vars, cs[(j,lane.val)]? = some (x,vars) →
      args j lane = x.concrete b) (prior : Desired) :
    sites.foldl (stepTarget args) prior = xs.foldl (assign (fun c => c.concrete b)) prior := by
  induction xs generalizing sites prior with
  | nil => cases stages; rfl
  | cons x xs ih =>
    cases stages with | more _ hit tail =>
      rw [List.foldl_cons,List.foldl_cons,ih tail]
      simp [stepTarget,values _ _ _ _ hit,Scheduling.CycleExpr.fixed]
      rfl


private theorem splitAt {laterSites time ch} {ports : BitVec 4}
    (plan : Allocated 0 cal caps varying book leases
      (sites ++ (.fixed key,⟨time,ch,.peripheral (.rwgCommit ports 0 0 0)⟩)::laterSites) rows last) :
    ∃ before after mid ls, rows = before ++ after ∧
      Allocated 0 cal caps varying book leases
        (sites ++ [(.fixed key,⟨time,ch,.peripheral (.rwgCommit ports 0 0 0)⟩)]) before mid ∧
      Allocated 0 cal caps varying mid ls laterSites after last ∧
      ∀ i : Fin 4, ports.getLsbD i.val → key + parUpdCycles ≤ mid.toneReady[i].b := by
  induction sites generalizing book leases rows with
  | nil =>
    rw [List.nil_append] at plan
    cases plan with
    | @issue _ _ _ _ _ _ _ xs _ _ _ _ _ rf lower prep tail =>
      refine ⟨_,_,_,_,rfl,?_,tail,?_⟩
      · rw [← List.append_nil xs]
        exact .issue rf lower prep .done
      intro i hit
      rw [prep.updated, (commit_issue lower).2.2.1,ite_eq_left hit]
      exact Nat.le_refl _
  | cons i sites ih =>
    rw [List.cons_append] at plan
    cases plan with
    | stage upload rest =>
      obtain ⟨as,bs,mid,ls,rfl,left,right,ready⟩ := ih rest
      exact ⟨_,_,_,_,(List.append_assoc ..).symm,.stage upload left,right,ready⟩
    | issue rf lower prep rest =>
      obtain ⟨as,bs,mid,ls,rfl,left,right,ready⟩ := ih rest
      exact ⟨_,_,_,_,(List.append_assoc ..).symm,.issue rf lower prep left,right,ready⟩


def history (word : Capture s → ToneSpec) (start : Desired) (ks : List (RFKey r s caps)) :=
  (ks.map Prod.snd).foldl (nextTable word) start

theorem Keyed.cut {prefixKeys : List (RFKey r s caps)} {ports}
    (h : Keyed cs commits lo (prefixKeys ++ k::keys) sites)
    (op : k.2.timed.payload = .rwgCommit ports 0 0 0)
    (values : ∀ j (lane : Fin 128) (x : Capture s) vars, cs[(j,lane.val)]? = some (x,vars) →
      args j lane = x.concrete b) :
    ∃ earlier laterSites t ch, let issue : CycleExpr × Site (.rwg caps) :=
        (.fixed k.1,⟨t,ch,.peripheral (.rwgCommit ports 0 0 0)⟩)
      sites = earlier ++ issue::laterSites ∧ lo ≤ k.1 ∧
      (∀ i ∈ earlier ++ [issue], i.1.b ≤ k.1) ∧
      (∀ i ∈ laterSites, k.1 ≤ i.1.b) ∧
      (∀ start, (earlier ++ [issue]).foldl (stepTarget args) start =
        history (fun c => c.concrete b) start (prefixKeys ++ [k])) := by
  induction prefixKeys generalizing lo sites with
  | nil =>
    rw [List.nil_append] at h
    cases h with
    | @step _ key _ pre _ rest t w order _ _ _ _ stages tail =>
      refine ⟨pre,rest,t,w.timed.channel,?_⟩
      change w.timed.payload = _ at op
      dsimp only
      rw [op]
      refine ⟨rfl,order,?_,fun i hi => Nat.le_of_succ_le (tail.rest i hi),?_⟩
      · intro i hi
        rcases List.mem_append.mp hi with u|v
        · exact Nat.le_of_eq (stage_key stages _ u)
        obtain rfl := List.mem_singleton.mp v
        exact Nat.le_refl _
      intro start
      rw [List.foldl_append,batch_target stages values]
      rfl
  | cons z ks ih =>
    rw [List.cons_append] at h
    cases h with
    | @step _ key _ pre _ rest t w order cmd _ _ _ stages tail =>
      obtain ⟨earlier,laterSites,u,ch,eq,lt,left,right,same⟩ := ih tail
      let here : CycleExpr × Site (.rwg caps) := (.fixed key,⟨t,w.timed.channel,.peripheral w.timed.payload⟩)
      refine ⟨pre ++ here::earlier,laterSites,u,ch,?_,by omega,?_,right,?_⟩
      · simp [here,eq]
      · rw [List.append_assoc,List.cons_append]
        intro i hi
        rcases List.mem_append.mp hi with a|a
        · rw [stage_key stages _ a];omega
        rcases List.mem_cons.mp a with rfl|c
        · exact Nat.le_of_succ_le lt
        exact left i c
      intro start
      have skip (state : Desired) : stepTarget args state here = state := by
        unfold here
        generalize w.timed.payload = o at cmd ⊢
        cases cmd <;> rfl
      rw [List.append_assoc,List.cons_append,List.foldl_append,batch_target stages values,
        List.foldl_cons,skip,same]
      rfl


/-- Resolve a snapshot solely from the projected capture order and
   the initial board contents, including every untouched sibling. -/
def snapshot (caps : RwgCaps) (base : ToneTable) (desired : Desired) : ToneTable :=
  Vector.ofFn fun i => Vector.ofFn fun lane =>
    if ToneSpec.rowWritable caps i then (desired lane)[i] else base[i][lane]

theorem sampled {prefixKeys : List (RFKey r s caps)} {ports : BitVec 4} {servo}
    (h : Keyed cs commits lo (prefixKeys ++ k::keys) sites)
    (op : k.2.timed.payload = .rwgCommit ports 0 0 0)
    (values : ∀ j (lane : Fin 128) (x : Capture s) vars, cs[(j,lane.val)]? = some (x,vars) →
      args j lane = x.concrete b)
    (known : ∀ i ∈ sites, Identified cs i)
    (plan : Allocated 0 cal caps (fun due lane => cs[(due.b,lane.val)]?.elim [] Prod.snd)
      {servo} {} sites rows last)
    (perm : cal.allocations.Perm rows)
    (sorted : cal.allocations.Pairwise fun x y => x.start.b < y.start.b)
    (base : ToneTable) (lane : Fin 128) (enabled : ports.getLsbD (lane.val/32)) :
    slice (priorTable base args cal k.1) lane =
    slice (snapshot caps base
      (history (fun c => c.concrete b) (slice base) (prefixKeys ++ [k]))) lane := by
  obtain ⟨earlier,laterSites,t,ch,eq,_,past,future,same⟩ := h.cut op values
  subst sites
  obtain ⟨before,after,mid,ls,cut,left,right,fence⟩ := splitAt plan
  have auth : ∀ i ∈ earlier ++ [(.fixed k.1,⟨t,ch,.peripheral (.rwgCommit ports 0 0 0)⟩)],
      Identified (caps := caps) cs i := by
    intro i hi
    apply known
    rcases List.mem_append.mp hi with mem|mem
    · exact List.mem_append_left _ mem
    obtain rfl := List.mem_singleton.mp mem
    exact List.mem_append_right _ (.head _)
  have staged := targets auth values left (Staged.start caps (empty_valid base))
  have seen := bank_strobe plan cut left right k.1 past future perm sorted lane
    (fence ⟨lane.val/32,by omega⟩ enabled) staged
  apply Vector.ext
  intro i hi
  have eq := seen ⟨i,hi⟩
  rw [same] at eq
  exact (eq.trans (by simp [slice,snapshot]))


theorem same_event {base other : ToneTable} {ports : BitVec 4}
    (equal : ∀ lane : Fin 128, ports.getLsbD (lane.val/32) → slice base lane = slice other lane)
    (t : Nat) (ctrl : Word) :
    captures caps base t ports ctrl = captures caps other t ports ctrl := by
  have hit (p : Fin 4) : ImageReplay.capture caps base t ports p =
      ImageReplay.capture caps other t ports p := by
    by_cases en : ports.getLsbD p.val
    · simp only [ImageReplay.capture,en,↓reduceIte,lanes]
      have lane (n : Nat) : slice base ⟨32*p.val+n%32,by omega⟩ =
          slice other ⟨32*p.val+n%32,by omega⟩ := by
        apply equal
        rwa [show (⟨32*p.val+n%32,by omega⟩ : Fin 128).val/32 = p.val by simp;omega]
      rw [funext lane]
    simp only [ImageReplay.capture,en,Bool.false_eq_true,↓reduceIte]
  unfold captures
  rw [funext hit]


/-- A chronological fold over the source-side writes. No packet, site,
    allocation, machine word or replay is an input. -/
def updateTable (prior : Desired) (op : RF.Issue) : Desired :=
  op.bank.foldl (fun prev edit lane => if lane = edit.1 then edit.2.rows else prev lane) prior

theorem update_eq (word : Capture s → ToneSpec) (b : Binding s) (prior : Desired)
    (w : ProjectedWrite r s (.rwg caps)) :
    updateTable prior (RF.issue word b w) = nextTable word prior w := by
  simp only [updateTable,RF.issue,RF.intent,List.foldl_map]
  rfl

def render (caps : RwgCaps) (zero : Int) (marks : Word) (base : ToneTable) (prior : Desired) :
    List RF.Issue → List ImageReplay.Event
  | [] => []
  | w::ws =>
    let now := updateTable prior w
    let t := (zero + w.cycle).toNat
    let events := match w.op with
      | .pdmWrite v => [⟨t,.pdm (v &&& 0x7777)⟩]
      | .rwgCommit ports _ _ _ => captures caps (snapshot caps base now) t ports (strobeWord marks ports)
      | _ => []
    events ++ render caps zero marks base now ws

def requested (word : Capture s → ToneSpec) (b : Binding s) (zero : Int)
    (marks : Word) (base : ToneTable) (prior : Desired) (ws : List (ProjectedWrite r s (.rwg caps))) :=
  render caps zero marks base prior (ws.map (RF.issue word b))

theorem expected {prefixKeys : List (RFKey r s caps)} {servo}
    (h : Keyed cs commits lo (prefixKeys ++ keys) sites)
    (values : ∀ j (lane : Fin 128) (x : Capture s) vars, cs[(j,lane.val)]? = some (x,vars) →
      args j lane = x.concrete b)
    (known : ∀ i ∈ sites, Identified cs i)
    (plan : Allocated 0 cal caps (fun due lane => cs[(due.b,lane.val)]?.elim [] Prod.snd)
      {servo} {} sites rows last)
    (perm : cal.allocations.Perm rows)
    (sorted : cal.allocations.Pairwise fun x y => x.start.b < y.start.b)
    (base : ToneTable) (zero : Int) (marks : Word) :
    let word := fun c : Capture s => c.concrete b
    keys.flatMap (digital b zero marks (priorTable base args cal)) =
    requested word b zero marks base (history word (slice base) prefixKeys) (keys.map Prod.snd) := by
  intro word
  induction keys generalizing prefixKeys with
  | nil => rfl
  | cons k ks ih =>
    have tail := ih (prefixKeys := prefixKeys ++ [k]) (by simpa using h)
    have eq : history word (slice base) (prefixKeys ++ [k]) =
        nextTable word (history word (slice base) prefixKeys) k.2 := by simp [history]
    rw [List.flatMap_cons,tail,eq,List.map_cons]
    unfold requested
    rw [List.map_cons,render]
    simp only [update_eq]
    simp only [RF.issue]
    have valid : Command (.rwg caps) k.2.timed.payload := by
      have present : k ∈ prefixKeys ++ k::ks := List.mem_append_right _ (.head _)
      have cmd {i : RFKey r s caps} {js : List (RFKey r s caps)} {index sites'}
          (link : Keyed cs commits index js sites') (mem : i ∈ js) :
          Command (.rwg caps) i.2.timed.payload := by
        induction link with
        | nil => contradiction
        | step _ command _ _ _ _ _ ih =>
          rcases List.mem_cons.mp mem with rfl|later
          · exact command
          exact ih later
      exact cmd h present
    generalize e : k.2.timed.payload = op at valid
    cases valid with
    | pdm => simp only [digital,e]
    | strobe nz =>
      rename_i ports
      have q := same_event (caps := caps) (sampled h e values known plan perm sorted base)
        (zero + (k.2.issue.eval b).cycles).toNat (strobeWord marks ports)
      rw [eq] at q
      simp only [digital,e,q]

theorem Keyed.allTargets (h : Keyed cs commits lo keys sites)
    (values : ∀ j (lane : Fin 128) (x : Capture s) vars, cs[(j,lane.val)]? = some (x,vars) →
      args j lane = x.concrete b) (prior : Desired) :
    sites.foldl (stepTarget args) prior =
      history (fun c => c.concrete b) prior keys := by
  induction h generalizing prior with
  | nil => rfl
  | @step _ _ _ _ _ _ _ w _ cmd _ _ _ stages _ ih =>
    rw [List.foldl_append,batch_target stages values,List.foldl_cons,ih]
    unfold history
    rw [List.map_cons,List.foldl_cons]
    generalize w.timed.payload = o at cmd ⊢
    cases cmd <;> rfl

theorem finalTable {servo}
    (h : Keyed cs commits lo keys sites)
    (values : ∀ j (lane : Fin 128) (x : Capture s) vars, cs[(j,lane.val)]? = some (x,vars) →
      args j lane = x.concrete b)
    (known : ∀ i ∈ sites, Identified cs i)
    (plan : Allocated 0 cal caps (fun due lane => cs[(due.b,lane.val)]?.elim [] Prod.snd)
      {servo} {} sites rows last)
    (perm : cal.allocations.Perm rows)
    (sorted : cal.allocations.Pairwise fun x y => x.start.b < y.start.b)
    (base : ToneTable) :
    cal.allocations.foldl (stageRow args) base =
      snapshot caps base (history (fun c => c.concrete b) (slice base) keys) := by
  have staged := targets known values plan (Staged.start caps (empty_valid base))
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  let lane : Fin 128 := ⟨j,hj⟩
  have same := slice_eq args base lane (plan.lane_order perm sorted lane)
  have eq := staged.rows lane ⟨i,hi⟩
  rw [h.allTargets values] at eq
  have word := congrArg (fun v => v[(⟨i,hi⟩ : Fin 11)]) same
  rw [Rwg.slice_get,Rwg.slice_get,eq] at word
  simpa [snapshot,lane] using word

theorem rf_projected {a : Island (rfRack caps extra) s} {rx : RwgState caps} {time : Nat}
    (placed : a.Placed (fun _ => {}) (rfId caps extra))
    (start : RFEntry rx time)
    (only : ∀ e ∈ a.trace.events.zipIdx, RFInput (rfId caps extra) e) (b : Binding s) :
    ∃ (ws : List (ProjectedWrite (rfRack caps extra) s (.rwg caps))) (out : RwgState caps),
      BoardProjection (rfId caps extra) a.trace {} ws (a.exit (rfId caps extra)) ∧
      (∀ w ∈ ws, SoundRF caps w) ∧
      Sampled rx out (requested (fun c => c.concrete b) b (origin a b time) rx.marks rx.tones (slice rx.tones) ws) ∧
      out.marks = rx.marks ∧ out.pdm = ws.foldl writePdm rx.pdm ∧
      out.tones = snapshot caps rx.tones (ws.foldl (nextTable (fun c => c.concrete b)) (slice rx.tones)) ∧
      ScheduledRows b a (rfId caps extra) rx out time
        (requested (fun c => c.concrete b) b (origin a b time) rx.marks rx.tones (slice rx.tones) ws) := by
  obtain ⟨ws,cs,commits,sites,cal,keys,args,rows,last,out,proj,eq,proof,known,values,alloc,perm,sorted,frame,marks,pdm,bank,run⟩ :=
    rf_runs placed start only b
  have events := expected (prefixKeys := []) (keys := keys) proof values known alloc perm sorted
    rx.tones (origin a b time) rx.marks
  dsimp only at events
  rw [eq] at events
  rw [events] at run frame
  rw [finalTable proof values known alloc perm sorted,history,eq] at bank
  exact ⟨ws,out,proj,proj.soundRF rfl (by simp [CleanLanes]) only,frame,marks,pdm,bank,run⟩

end Pipeline.RTMQ.Host.Coherent
