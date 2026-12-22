import Conversion.CatSeqToRTMQ.Host.Setup

namespace Conversion.CatSeqToRTMQ.Host
open RTMQ.IR RTMQ.Spec RTMQ.Lowering.Rwg CatSeq CatSeq.Source CatSeq.Template
variable {s : Schema} {c : Capture s} {work : List (Materialization s)}

private theorem invalidate_get (cold : lowerCapture c = .ok work)
    (bank : StagingBank) (x : Fin 128) (i : Fin 11) :
    ((if (varyingRows work).isEmpty then bank else bank.forget c.lane (varyingRows work)).known x)[i] =
      if x = c.lane ∧ addr i ∈ varyingRows work then none else (bank.known x)[i] := by
  split
  · rename_i eq
    simp [List.isEmpty_iff.mp eq]
  · exact forgotten _ _ _ (lowerCapture_addresses cold) _ _

/-- Dirty-row selection happens at layout time. At an arbitrary new
binding, an omitted row is still equal to the requested physical word. -/
theorem covered_binding (cold : lowerCapture c = .ok work) (ok : c.AmpField)
    (b : Binding s) (table : ToneTable) (bank : StagingBank) (valid : Valid bank table) :
    let var := varyingRows work
    let cached := if var.isEmpty then bank else bank.forget c.lane var
    let rows := (c.concrete s.lowerBinding).dirtyRows c.lane c.caps (cached.known c.lane)
    Updated c.caps c.lane (c.concrete b) table ((rows.map (rowAt (c.concrete b))).foldl store table) := by
  intro var cached rows x i
  rw [fold_get _ _ c.lane (c.concrete b).rows (by
    intro r h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact ⟨(member ha).1,rfl⟩)]
  split
  · rename_i h
    obtain ⟨eq,r,mem,eqr⟩ := h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    change a.row = i at eqr
    exact (ite_eq_left ⟨eq,eqr ▸ (member ha).2.2⟩).symm
  · rename_i absent
    split
    · rename_i enabled
      obtain ⟨rfl,writable⟩ := enabled
      have clean : (cached.known c.lane)[i] = some (c.concrete s.lowerBinding).rows[i] := by
        by_cases dirty : dirtyRow (cached.known c.lane) (c.concrete s.lowerBinding).rows i
        · have h := covered (c.concrete s.lowerBinding) c.caps c.lane _ i writable dirty
          exact (absent ⟨rfl,_,List.mem_map_of_mem (f := rowAt (c.concrete b)) h,rfl⟩).elim
        · simpa [dirtyRow] using dirty
      unfold cached var at clean
      rw [invalidate_get cold] at clean
      split at clean
      · contradiction
      · rename_i fixed
        exact (valid _ _ _ clean).trans (lowerCapture_stable c b ok cold i writable
          (fun h => fixed ⟨rfl,h⟩))
    · rfl


theorem record_binding (cold : lowerCapture c = .ok work) (ok : c.AmpField)
    (b : Binding s) (table after : ToneTable) (bank : StagingBank) (valid : Valid bank table)
    (stored : Updated c.caps c.lane (c.concrete b) table after) :
    let recorded : StagingBank := bank.record c.lane c.caps (c.concrete s.lowerBinding)
    let var := varyingRows work
    Valid (if var.isEmpty then recorded else recorded.forget c.lane var) after := by
  intro recorded var x i v h
  unfold recorded var at h
  rw [invalidate_get cold] at h
  split at h
  · contradiction
  · rename_i kept
    apply valid.record _ _ _ stored x i v
    by_cases eq : x = c.lane
    · subst x
      simp [StagingBank.known,StagingBank.record] at h ⊢
      split at h <;> rename_i hw
      · have same := lowerCapture_stable c b ok cold i hw (fun hv => kept ⟨rfl,hv⟩)
        simp [hw]
        exact same.symm.trans (Option.some.inj h)
      · simpa [hw] using h
    · simp [StagingBank.known,StagingBank.record,Std.TreeMap.getElem?_insert,Ne.symm eq] at h ⊢
      exact h

/-- The target slice specifies the next capture. The cached subset tracks
physical staging contents, excluding all rebinding-dependent rows. -/
theorem stage_binding {initial bank current target}
    (st : Staged c.caps initial bank current target) (cold : lowerCapture c = .ok work)
    (ok : c.AmpField) (b : Binding s) :
    let var := varyingRows work
    let cached := if var.isEmpty then bank else bank.forget c.lane var
    let rows := (c.concrete s.lowerBinding).dirtyRows c.lane c.caps (cached.known c.lane)
    let recorded : StagingBank := bank.record c.lane c.caps (c.concrete s.lowerBinding)
    Staged c.caps initial (if var.isEmpty then recorded else recorded.forget c.lane var)
      ((rows.map (rowAt (c.concrete b))).foldl store current)
      (fun x => if x = c.lane then (c.concrete b).rows else target x) := by
  intro var cached rows recorded
  have stored := covered_binding cold ok b current bank st.valid
  refine ⟨record_binding cold ok b _ _ _ st.valid stored,?_⟩
  intro x i
  rw [stored,st.rows]
  by_cases eq : x = c.lane <;> by_cases writable : ToneSpec.rowWritable c.caps i <;> simp [eq,writable]

end Conversion.CatSeqToRTMQ.Host
