import Pipeline.RTMQ.Experiment.Run
import Pipeline.RTMQ.Onboard.Library
namespace CatSeq
open RTMQ RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Assembly
variable {r : Rig} {fab : SyncFabric r} {idle : IdleInvariant r}

/-- Successful preparation preserves selector indices. The value and
the consumed source region are projections of the very same run. -/
theorem TaskTable.prepared {table : TaskTable r α}
    {consume : String → Source.UserBlock r (Source.arguments []) → Except String β}
    {rows} (ok : table.prepare consume = .ok rows) :
    rows.size = table.tasks.size ∧
    ∀ (j : Nat) (name : String) (program : ProgramM r α), table.tasks[j]? = some (name,program) →
      ∃ x body out, program.planned = .ok (x,body) ∧ consume name body = .ok out ∧
        rows[j]? = some (x,out) := by
  unfold prepare at ok
  split at ok <;> try contradiction
  obtain ⟨size,items⟩ := Pipeline.RTMQ.Onboard.indexed ok
  refine ⟨size,?_⟩
  intro j name program atJ
  obtain ⟨pair,row,h⟩ := items j _ atJ
  obtain ⟨⟨x,body⟩,plan,h⟩ := Source.Block.bind_ok h
  obtain ⟨out,used,eq⟩ := Source.Block.bind_ok h
  cases eq
  refine ⟨x,body,out,?_,used,row⟩
  cases e : program.planned <;> rw [e] at plan
  · cases plan
  · exact plan

namespace Primary.Resident

def relocated (obj payload : Assembly.Object) (sym : SymTab) :=
  (obj.entries ++ payload.entries.map (fun ((name,id) : String × Nat) => (name,obj.blocks.size+id))).map
    (fun ((name,id) : String × Nat) => (name,sym.entryPc[id]!))


theorem resolved {resident : Resident fab idle} {pkg : Experiment.Package fab idle}
    {fleet : Array (BoardId r × Image)} (ok : resident.link (some pkg) = .ok fleet) :
    pkg.accepts resident.abi resident.host ∧ fleet.size = resident.boards.size ∧
    ∀ (j : Nat) i obj, resident.boards[j]? = some (i,obj) →
      ∃ (im : Image), ∃ payload sym, fleet[j]? = some (i,im) ∧
        pkg.boards.toList.lookup i = some payload ∧
        linkProgram (combined obj payload) = some (sym,im.words) ∧
        im.words.size ≤ Storage.driverTextLimit ∧ im.symbols = relocated obj payload sym ∧
        ∀ (k : Nat) b, (combined obj payload)[k]? = some b →
          Nonempty (BlockPlacement im.words sym b k) := by
  unfold link at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i h
  obtain ⟨sz,idx⟩ := Pipeline.RTMQ.Onboard.indexed ok
  refine ⟨?_,sz,?_⟩
  · exact h
  intro j i obj atJ
  obtain ⟨y,iy,res⟩ := idx j (i,obj) atJ
  dsimp only at res
  split at res <;> try contradiction
  split at res <;> try contradiction
  obtain ⟨im,done,eq⟩ := Source.Block.bind_ok res
  cases eq
  rename_i _ payload got _ sym words linked
  have completed {o : Assembly.Object} {k : BoardKind} (h : o.finish k true sym words = .ok im) :
      im.words = words ∧ words.size ≤ Storage.driverTextLimit ∧
        im.symbols = o.entries.map (fun (name,id) => (name,sym.entryPc[id]!)) := by
    simp only [Assembly.Object.finish,bind,Except.bind,pure,Except.pure] at h
    split at h <;> repeat' first | split at h | contradiction
    all_goals cases h;exact ⟨rfl,by rename_i ht;simpa using ht,rfl⟩
  obtain ⟨ids,limit,names⟩ := completed done
  refine ⟨im,payload,sym,iy,got,?_,?_,names,?_⟩ <;> rw [ids]
  · exact linked
  · exact limit
  · exact fun _ _ hb => linkProgram_slice linked hb

end Primary.Resident
end CatSeq
