import Conversion.CatSeqToRTMQ.Host.Active
import Pipeline.RTMQ.Host.RwgRequests
import Pipeline.RTMQ.Host.RwgSnapshot
open CatSeq Conversion.CatSeqToRTMQ.Host
namespace Pipeline.RTMQ.Host.Coherent
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source BoardSelection IslandScheduler
open ImageReplay Rwg CalendarProof

variable {extra : List BoardDescriptor}
variable {caps : RwgCaps} {s : Schema}

def running (caps : RwgCaps) (zero : Int) (base : ToneTable) (p : Fin 4) (i : Fin 32)
    (prior : Desired) (live : Active.Lane) : List RF.Issue → Active.Lane
  | [] => live
  | w::ws =>
    let next := updateTable prior w
    let state := match w.op with
      | .rwgCommit ports _ _ _ =>
        if ports.getLsbD p.val then live.apply (zero+w.cycle).toNat
          (captureTarget caps (slice base (Active.laneId p i)) (next (Active.laneId p i)))
        else live
      | _ => live
    running caps zero base p i next state ws

theorem sliced (base : ToneTable) (z : Desired) (j : Fin 128) :
    slice (snapshot caps base z) j = captureTarget caps (slice base j) (z j) := by
  ext i hi : 1
  simp [slice,snapshot,captureTarget]

theorem live_history (zero : Int) (marks : Word) (base : ToneTable) (p : Fin 4) (i : Fin 32)
    (hi : i.val < caps.tonesPerPort) (prior : Desired) (x : Active.Lane) (slots : List RF.Issue) :
    Active.run p i x (render caps zero marks base prior slots) =
      running caps zero base p i prior x slots := by
  induction slots generalizing prior x with
  | nil => rfl
  | cons w ws ih =>
    rw [render,Active.append,ih,running]
    cases w.op <;> try rfl
    simp only [Active.at_strobe caps _ p i hi,sliced]

private theorem untouched (bank : List (Fin 128 × ToneSpec)) (lane : Fin 128)
    (h : lane ∉ bank.map Prod.fst) (z : Desired) :
    bank.foldl (fun prev edit j => if j = edit.1 then edit.2.rows else prev j) z lane = z lane := by
  induction bank generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [List.foldl_cons,ih h.2,ite_eq_right h.1]

theorem written (w : RF.Issue) (fresh : (w.bank.map Prod.fst).Nodup)
    (j : Fin 128) (v : ToneSpec) (h : (j,v) ∈ w.bank) (z : Desired) :
    updateTable z w j = v.rows := by
  unfold updateTable
  generalize w.bank = xs at *
  induction xs generalizing z with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨no,more⟩ := List.nodup_cons.mp fresh
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with eq|h
    · subst x
      rw [untouched _ _ no]
      simp
    exact ih _ more h

def laneEdit (p : Fin 4) (i : Fin 32) (v : ToneSpec) : RF.Intent :=
  ⟨.rwgCommit (1 <<< p.val) 0 0 0,0,[(Active.laneId p i,v)]⟩

private theorem union_mem (p : Fin 4) (i : Fin 32) (v : ToneSpec) {xs}
    (h : laneEdit p i v ∈ xs) : (RF.union xs).getLsbD p.val := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change (RF.portsOf x ||| RF.union xs).getLsbD p.val = true
    rw [BitVec.getLsbD_or]
    rcases List.mem_cons.mp h with rfl|h
    · have on : ∀ q : Fin 4, (1#4 <<< q.val).getLsbD q.val = true := by decide
      exact Bool.or_eq_true_iff.mpr (.inl (on p))
    exact Bool.or_eq_true_iff.mpr (.inr (ih h))

theorem received {edits slots prior final t p i v} (h : RF.Timeline prior edits slots final)
    (member : (t,laneEdit p i v) ∈ edits) :
    ∃ w ∈ slots, w.cycle = t ∧ (Active.laneId p i,v) ∈ w.bank ∧
      ∃ ports, w.op = .rwgCommit ports 0 0 0 ∧ ports.getLsbD p.val := by
  induction h with
  | nil => contradiction
  | cons _ group _ ih =>
    rcases List.mem_append.mp member with here|later
    · obtain ⟨x,hx,eq⟩ := List.mem_map.mp here
      cases eq
      cases group with
      | gate all =>
        obtain ⟨_,bad,_⟩ := all _ hx
        contradiction
      | update =>
        exact ⟨_,.head _,rfl,List.mem_flatMap.mpr ⟨_,hx,.head _⟩,_,rfl,union_mem p i v hx⟩
    obtain ⟨w,hw,ok⟩ := ih later
    exact ⟨w,.tail _ hw,ok⟩

def Applied (caps : RwgCaps) (zero : Int) (base : ToneTable) (edits : List (Int × RF.Intent))
    (events : List ImageReplay.Event) : Prop :=
  ∀ t p i v, (t,laneEdit p i v) ∈ edits → i.val < caps.tonesPerPort →
    ∃ pre burst post, events = pre ++ burst ++ post ∧
      ∀ x, Active.run p i x burst =
        x.apply (zero+t).toNat (captureTarget caps (slice base (Active.laneId p i)) v.rows)

private theorem segment (zero : Int) (marks : Word) (base : ToneTable)
    {w : RF.Issue} {slots} (member : w ∈ slots) (prior : Desired) :
    ∃ pre next post, render caps zero marks base prior slots =
      pre ++ render caps zero marks base next [w] ++ post := by
  induction slots generalizing prior with
  | nil => contradiction
  | cons q qs ih =>
    rcases List.mem_cons.mp member with rfl|h
    · exact ⟨[],prior,render caps zero marks base (updateTable prior w) qs,by simp [render]⟩
    obtain ⟨pre,next,post,eq⟩ := ih h (updateTable prior q)
    exact ⟨render caps zero marks base prior [q] ++ pre,next,post,by
      rw [render,eq]
      simp [render,List.append_assoc]⟩

theorem applied (zero : Int) (marks : Word) (base : ToneTable)
    {edits slots prior final} (h : RF.Timeline prior edits slots final)
    (distinct : ∀ w ∈ slots, (w.bank.map Prod.fst).Nodup) :
    Applied caps zero base edits (render caps zero marks base (slice base) slots) := by
  intro t p i v he hi
  obtain ⟨w,hw,cycle,entry,ports,op,on⟩ := received h he
  obtain ⟨pre,next,post,eq⟩ := segment (caps := caps) zero marks base hw (slice base)
  refine ⟨pre,_,post,eq,?_⟩
  intro x
  simp only [render,op,List.append_nil,cycle,Active.at_strobe caps _ p i hi,on,
    ↓reduceIte,sliced,written w (distinct w hw) _ _ entry]

/-- At the calibrated source request, even an arbitrary live input sees a
real reload of zero. No staging, packet or execution hypotheses. -/
theorem Applied.stop {zero base edits events t value before after prior op}
    {c : RfChan (rfRack caps extra)} {b : Binding s}
    (run : Applied caps zero base edits events)
    (here : c.board = rfId caps extra)
    (member : (t,⟨.rwgCommit (1 <<< c.port.val) 0 0 0,0,[(c.sbg,value)]⟩) ∈ edits)
    (target : RF.Target c b before after prior op value) (static : RF.staticAction op)
    (a : RTMQ.RampMath.RampAxis) {j : Fin 4}
    (need : RampStop.Required c.caps (RF.beforeOrder (RF.priorAxis a prior)) j) :
    ∃ pre burst post, events = pre ++ burst ++ post ∧
      ∀ live, let axis := activeAxis a (Active.run c.port ⟨c.sbg.val%32,by omega⟩ live burst)
              axis.order = 0 ∧ axis.loaded j = some ((zero+t).toNat,0) := by
  let i : Fin 32 := ⟨c.sbg.val%32,by omega⟩
  have same : Active.laneId c.port i = c.sbg := by
    apply Fin.ext
    change 32*(c.sbg.val/32) + c.sbg.val%32 = c.sbg.val
    omega
  have eq : (rfRack caps extra).boards[rfId caps extra].kind = .rwg c.caps :=
    (congrArg (fun j : BoardId (rfRack caps extra) => (rfRack caps extra).boards[j].kind) here.symm).trans c.kindEq
  have kind : caps = c.caps := BoardKind.rwg.inj eq
  have hit : (t,laneEdit c.port i value) ∈ edits := by
    unfold laneEdit; rw [same]; exact member
  obtain ⟨pre,burst,post,history,applied⟩ := run t c.port i value hit (kind.symm ▸ c.toneOk)
  refine ⟨pre,burst,post,history,?_⟩
  intro live
  dsimp only
  rw [applied live, same]
  have stop := (target.stopped static a need (slice base c.sbg) live (zero+t).toNat).2
  rw [← kind] at stop
  exact stop

end Pipeline.RTMQ.Host.Coherent
