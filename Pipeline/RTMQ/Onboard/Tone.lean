import Pipeline.RTMQ.Onboard.Execution
import Pipeline.RTMQ.Host.Actions

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Straight ImageReplay CommitLog Host.Coherent Rwg
open Conversion.CatSeqToRTMQ.Host
variable {s : Schema} {b : Binding s} {caps : RwgCaps} {xs : List Word}

private def Chosen (r : ToneRow) (a : Host.Coherent.Live) : Host.Coherent.Live :=
  fun c m d => retains r.lane c ∧ ∃ old, a old m d

private theorem selectRow (x : RwgState caps) (r : ToneRow) (a : Host.Coherent.Live) (t : Int)
    (sel : r.narrowLiteral = false → r.select = false → ∀ c m ready, a c m ready → retains r.lane c) :
    Applied xs b t ((rowPrefix r).map .fixed) x x a (Chosen r a) [] := by
  apply Applied.fixed
  unfold rowPrefix
  split
  · exact Action.select x _ a _ (fun c _ _ hold d next => ⟨next,c,hold⟩) t
  · rename_i h
    simp at h
    intro v q past board _ live _
    exact ⟨v,⟨rfl,q,rfl,rfl,board,rfl,⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,
      fun _ _ => ⟨rfl,rfl⟩⟩,past,⟨sel h.1 h.2 _ _ _ live,_,live⟩,rfl⟩

private theorem writeRow {x : RwgState caps} {r : ToneRow} {a z : Host.Coherent.Live}
    (legal : Legal caps r) (advance : AfterSelect r.lane a z)
    {t : Int} (time : (x.portReady.getD (r.lane.val/32) 0 : Int) ≤ t)
    {op : Materialization s}
    (slot : (∃ v, op = .narrow (addr r.row) v ∧ (v.eval b).zeroExtend 32 = r.value) ∨
      ∃ v, op = .wide (addr r.row) v ∧ v.eval b = r.value) :
    Applied xs b t [op] x (setRow x r) (Chosen r a) z [] := by
  intro code moves _ v q past board clock hold live one room
  subst x
  obtain ⟨sel,old,held⟩ := hold
  have ne : addr r.row ≠ pdmAddr := (by decide : ∀ j : Fin 11, addr j ≠ pdmAddr) r.row
  have result : ∃ u, Transfer v u code (setRow v.ext.board r) ∧ Selected u r.lane ∧
      NoPdm code ∧ ∀ j ∈ code, ∀ d l, j ≠ .glo d l := by
    rcases slot with ⟨y,rfl,val⟩|⟨y,rfl,val⟩
    · cases moves with
      | narrow _ _ s tail =>
        cases tail
        obtain ⟨u,h,chosen,_⟩ := row_window v q r legal sel (by omega) live (s.trans (congrArg some val)) one room
        exact ⟨u,h,chosen,by simp [NoPdm,writesPdm,amkWriteSubfile]; exact fun _ h => (ne h).elim,by simp [amkWriteSubfile]⟩
    · cases moves with
      | wide _ _ s tail =>
        cases tail
        obtain ⟨u,h,chosen,_⟩ := wide_window v q r legal sel (by omega) live
          (s.trans (congrArg some val)) (by omega) room
        exact ⟨u,h,chosen,by simp [NoPdm,writesPdm,amkWriteSubfile]; exact fun _ h => (ne h).elim,by simp [amkWriteSubfile]⟩
  obtain ⟨u,h,chosen,no,literal⟩ := result
  have obs := silent h past rfl no
  obtain ⟨mem,reg⟩ := keepMemory h literal
  refine ⟨u,h,obs.1,?_,obs.2⟩
  unfold Host.Coherent.Live.holds; rw [mem,reg]
  exact advance old _ _ held _ chosen

theorem Applied.tone (x : RwgState caps) (r : ToneRow) (a z : Host.Coherent.Live) (t : Int)
    (legal : Legal caps r)
    (sel : r.narrowLiteral = false → r.select = false → ∀ c m ready, a c m ready → retains r.lane c)
    (advance : AfterSelect r.lane a z)
    (time : (x.portReady.getD (r.lane.val/32) 0 : Int) ≤ t)
    {work} (form : RowForm b r work) :
    Applied xs b t work x (setRow x r) a z [] := by
  rcases form with rfl|⟨v,_,val,rfl⟩|⟨v,_,val,rfl⟩
  · exact .fixed (Action.row x r a z t legal sel advance time)
  · exact (selectRow x r a t sel).append (writeRow legal advance (by omega) (.inl ⟨v,rfl,val⟩))
  · exact (selectRow x r a t sel).append (writeRow legal advance (by omega) (.inr ⟨v,rfl,val⟩))

end Pipeline.RTMQ.Onboard
