import Pipeline.RTMQ.Onboard.Service

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Conversion.CatSeqToRTMQ.Host
open Preparation Straight CoreDefs
variable {s : Schema} {p q : Plan s} {b : Binding s}
variable {words : Array Word} {sym : SymTab} {blocks : Array LinkBlock}
variable {r : Rig} {base j : Nat} {g : FetchGap s} {z : LinkBlock}
variable {u v : Master.State} {m : Word}

variable {c : Syscall.WidthCall r s} {high low : Packet r s}

namespace Invoke

def pad (c : Syscall.WidthCall r s) := c.padding

structure Located (p : Plan s) (b : Binding s) (base site : Nat)
    (c : Syscall.WidthCall r s) (high low : Packet r s) : Prop where
  immediate : high.prep = 0 ∧ low.prep = 0
  issue : c.risingIssue = c.issue + Time.fixed ⟨10⟩
  transfer : 21 ≤ c.profile.overhead
  atSite : ∃ k z,
    Site p.blocks site [] (.call (base+k) (site+1)) ∧
    Site p.service k high.plan.words (.fallthrough (base+k+1)) ∧
    p.service[k+1]? = some z ∧ Delay p b (callInterior high low) (base+k+1) z ∧
    Site p.service (k+2) (low.plan.words ++ servicePad (pad c)) .retLnk ∧
    (c.profile.symbol,c.profile.contractId,base+k) ∈ p.imports

structure Extend (p q : Plan s) (n : Nat) : Prop where
  inputs : q.inputs = p.inputs
  timers : q.timers = p.timers
  count : q.blocks.size = p.blocks.size + n
  client : ∀ j < p.blocks.size, q.blocks[j]? = p.blocks[j]?
  service : ∀ j < p.service.size, q.service[j]? = p.service[j]?
  imports : ∀ id ∈ p.imports, id ∈ q.imports

theorem emitted {proof : PulsePlacement c high low} (ok : linkPulse p base proof = .ok q) (b : Binding s) :
    Extend p q 1 ∧ Located q b base p.blocks.size c high low := by
  unfold linkPulse at ok
  obtain ⟨transfer,_,ok⟩ := Block.bind_ok ok
  have prep := (proof.inline_exact b).2.2
  obtain ⟨leaf,hg,h⟩ := Block.bind_ok ok
  cases h
  obtain ⟨_,_,z,eq,d⟩ := allocated_gap_at (g := callInterior high low) hg b
  refine ⟨⟨rfl,rfl,by simp,fun j hj => ?_,fun j hj => ?_,fun id mem => ?_⟩,
    ⟨⟨prep.1,prep.2.1⟩,transfer.down.1,transfer.down.2.1,p.service.size,z,?_,?_,?_,d.same rfl rfl,?_,?_⟩⟩
  · simp [Array.getElem?_push,hj,Nat.ne_of_lt hj]
  · exact Array.getElem?_append_left hj
  · exact Array.mem_push.mpr (.inl mem)
  · simp [site_iff]
  · simp [site_iff,eq]
  · simp [eq]
  · simp [site_iff,eq,pad]
  · simp


variable {n k : Nat} {mid : Plan s}

theorem gap_ext {arm next} (h : gap p arm next = .ok q) : Extend p q 1 := by
  unfold gap at h
  dsimp only at h
  split at h <;> split at h <;> try contradiction
  all_goals
    cases h
    exact ⟨rfl,rfl,by simp,fun j hj => by simp [Array.getElem?_push,hj,Nat.ne_of_lt hj],
      fun _ _ => rfl,fun _ e => e⟩

theorem Extend.trans (a : Extend p mid n) (d : Extend mid q k) : Extend p q (n+k) := by
  refine ⟨d.inputs.trans a.inputs,d.timers.trans a.timers,by rw [d.count,a.count,Nat.add_assoc],
    fun j hj => (d.client j (by rw [a.count];omega)).trans (a.client j hj),?_,
    fun id h => d.imports id (a.imports id h)⟩
  intro j hj
  have eq := a.service j hj
  have lt : j < mid.service.size := by
    rw [Array.getElem?_eq_getElem hj] at eq
    exact (Array.getElem?_eq_some_iff.mp eq).choose
  exact (d.service j lt).trans eq

theorem Located.extend (h : Located p b base j c high low) (d : Extend p q n) :
    Located q b base j c high low := by
  obtain ⟨imm,issue,t,k,z,site,a,inside,gap,last,imp⟩ := h
  rw [site_iff] at site a last
  refine ⟨imm,issue,t,k,z,site_iff.mpr ?_,site_iff.mpr ?_,?_,gap.same d.inputs d.timers,site_iff.mpr ?_,d.imports _ imp⟩
  · exact (d.client _ (Array.getElem?_eq_some_iff.mp site).choose).trans site
  · exact (d.service _ (Array.getElem?_eq_some_iff.mp a).choose).trans a
  · exact (d.service _ (Array.getElem?_eq_some_iff.mp inside).choose).trans inside
  · exact (d.service _ (Array.getElem?_eq_some_iff.mp last).choose).trans last

theorem row {x : Row r s} (ok : placeRow base p x = .ok q) :
    Extend p q 2 ∧ ∀ c high low proof, x.2.1 = .invoke c high low proof →
      Located q b base (p.blocks.size+1) c high low := by
  obtain ⟨g,kind,code⟩ := x
  unfold placeRow at ok
  obtain ⟨t,d,h⟩ := Block.bind_ok ok
  have ext := gap_ext d
  cases kind with
  | ordinary pkt =>
    cases h
    exact ⟨ext.trans (k := 1) ⟨rfl,rfl,by simp,
      fun j hj => by simp [Array.getElem?_push,hj,Nat.ne_of_lt hj],fun _ _ => rfl,fun _ e => e⟩,
      fun _ _ _ _ e => by cases e⟩
  | invoke c high low proof =>
    obtain ⟨post,l⟩ := emitted h b
    rw [ext.count] at l
    exact ⟨ext.trans post,fun _ _ _ _ eq => by cases eq;exact l⟩


theorem rows {proof : PulsePlacement c high low} {xs : List (Row r s)} (ok : xs.foldlM (placeRow base) p = .ok q) :
    Extend p q (2*xs.length) ∧
    ∀ j x, xs[j]? = some x → x.2.1 = .invoke c high low proof →
      Located q b base (p.blocks.size+2*j+1) c high low := by
  induction xs generalizing p with
  | nil =>
    cases ok
    exact ⟨⟨rfl,rfl,by simp,fun _ _ => rfl,fun _ _ => rfl,fun _ id => id⟩,by simp⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,fst,rest⟩ := Block.bind_ok ok
    obtain ⟨before,loc⟩ := row (b := b) fst
    obtain ⟨after,sites⟩ := ih rest
    refine ⟨by rw [List.length_cons,show 2*(xs.length+1) = 2+2*xs.length by omega]
               exact before.trans after,?_⟩
    rintro (_|j) y pos eq
    · simp at pos;subst y
      exact (loc _ _ _ _ eq).extend after
    · rw [show p.blocks.size+2*(j+1)+1 = mid.blocks.size+2*j+1 by rw [before.count];omega]
      exact sites j y pos eq

def pairs (xs : Array (Row r s)) := xs.toList.map (fun x => (x.1,x.2.1))

theorem collected {steps : List (FetchGap s × Reservation r s)} {t out : Table r s}
    (ok : steps.foldlM collectRow t = .ok out) :
    pairs out.2 = pairs t.2 ++ steps := by
  induction steps generalizing t with
  | nil => cases ok;simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,h,k⟩ := Block.bind_ok ok
    rw [ih k]
    obtain ⟨g,a⟩ := x
    obtain ⟨vs,ps⟩ := t
    cases a with
    | ordinary pkt =>
      obtain ⟨⟨_,_⟩,_,h⟩ := Block.bind_ok h
      cases h
      simp [pairs]
    | invoke => cases h;simp [pairs]


variable {i : BoardId r} {a : Island r s}

private theorem blocksPlaced {xs : List (Row r s)}
    (ok : xs.foldlM (placeRow base) p = .ok q) :
    q.blocks.size = p.blocks.size + 2*xs.length := by
  induction xs generalizing p with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_,h,t⟩ := Block.bind_ok ok
    rw [ih t,(row (b := s.lowerBinding) h).1.count,List.length_cons]
    omega

private theorem span {stream : Stream r s} {rest : Continuations r s}
    {packets : Array (Row r s)} (ok : placeStreams base p packets stream rest = .ok q) :
    q.blocks.size = p.blocks.size + 2*packets.size + 1 + (rest.map fun x => x.1.size+2).sum := by
  induction rest generalizing p packets stream with
  | nil =>
    rw [placeStreams] at ok
    obtain ⟨mid,h,t⟩ := Block.bind_ok ok
    rw [← Array.foldlM_toList] at h
    rw [(gap_ext t).count,blocksPlaced h]
    simp
  | cons x xs ih =>
    rcases x with ⟨control,pad,next⟩
    rw [placeStreams] at ok
    obtain ⟨mid,h,ok⟩ := Block.bind_ok ok
    obtain ⟨post,g,ok⟩ := Block.bind_ok ok
    obtain ⟨aligned,t,ok⟩ := Block.bind_ok ok
    rw [← Array.foldlM_toList] at h
    rw [ih ok,(gap_ext t).count]
    simp only [Array.size_append,Array.size_map,(gap_ext g).count,blocksPlaced h,
      Array.length_toList,Array.size_extract,List.map_cons,List.sum_cons]
    omega

/-- Every CALL, including a leaf in the initial island, uses the first
block beyond all drains, control fragments and the epilogue as its base. -/
theorem service_base {stream : Stream r s} {rest : Continuations r s}
    (ok : layoutStreams stream rest = .ok p) :
    p.blocks.size + 1 = 2*(rest.foldl (fun xs x => xs ++ x.2.2.steps) stream.steps).size +
      2 + (rest.map fun x => x.1.size+2).sum := by
  unfold layoutStreams at ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨⟨inputs,packets⟩,collect,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,done⟩ := Block.bind_ok ok
  rw [← Array.foldlM_toList] at collect
  have sz := congrArg List.length (collected collect)
  simp only [pairs,List.length_map,List.length_append,Array.length_toList,List.length_nil,
    Nat.zero_add] at sz
  rw [span done,sz]
  simp only [emptyPlan,Array.size_empty]
  omega

theorem located {proof : PulsePlacement c high low} (ok : layout a i = .ok p)
    (cell : (a.stream i).1.steps[j]? = some (g,.invoke c high low proof)) (b : Binding s) :
    Located p b (p.blocks.size+1) (2*j+1) c high low := by
  unfold layout layoutStreams at ok
  simp only [List.foldl_nil,List.map_nil,List.sum_nil,Nat.add_zero,placeStreams] at ok
  obtain ⟨timers,_,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨⟨inputs,packets⟩,collect,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨mid,placed,done⟩ := Block.bind_ok ok
  rw [← Array.foldlM_toList] at collect placed
  have eq := collected collect
  simp only [pairs,List.map_nil,List.nil_append] at eq
  have sz := congrArg List.length eq
  simp only [List.length_map,Array.length_toList] at sz
  rw [← Array.getElem?_toList,← eq,List.getElem?_map] at cell
  obtain ⟨x,pos,same⟩ := Option.map_eq_some_iff.mp cell
  obtain ⟨ext,calls⟩ := rows (proof := proof) (b := b) (c := c) (high := high) (low := low) placed
  have last := gap_ext done
  have atCall := (calls _ _ pos (congrArg Prod.snd same)).extend last
  have count := (ext.trans last).count
  simp only [emptyPlan,Array.size_empty,Nat.zero_add,Array.length_toList,sz] at count atCall
  rw [count,Nat.add_assoc]
  exact atCall


variable {im : Image s} {fab : SyncFabric r} {send : List Instr}
    {barrier calls lib : Array LinkBlock}

theorem mapped {k : Nat} {block : LinkBlock}
    (linked : Linked fab i p send im barrier calls lib sym) (slot : p.service[k]? = some block) :
    let start := 6+p.timers.size+barrier.size
    Site (assembled p send calls barrier lib) (start+(p.blocks.size+1+k))
      block.body (block.term.relocate start) := by
  intro start
  have sz : (prologue p.inputs.size send).size = 5 := rfl
  have count := linked.count
  have lt := (Array.getElem?_eq_some_iff.mp slot).choose
  rw [site_iff]
  unfold assembled
  dsimp only [start]
  rw [Array.getElem?_append_left,Array.getElem?_append_right] <;>
    simp only [relocate,Array.size_append,Array.size_push,sz,Array.size_map] <;> try omega
  rw [Array.getElem?_map,show 6+p.timers.size+barrier.size+(p.blocks.size+1+k)-
    (5+calls.size+1+barrier.size+p.blocks.size+1) = k by omega,slot,count]
  rfl

theorem Located.mappedCall (h : Located p b (p.blocks.size+1) j c high low)
    (up : Edge c.profile.mask c.profile.mask high.plan.words)
    (down : Edge c.profile.mask 0 low.plan.words)
    (l : Linked fab i p send im barrier calls lib sym) :
    let start := 6+p.timers.size+barrier.size
    let code := assembled p send calls barrier lib
    ∃ k, (c.profile.symbol,c.profile.contractId,k) ∈ p.imports ∧
      Site code (start+j) [] (.call (start+k) (start+(j+1))) ∧
      Service p b code start k c.profile.mask (callInterior high low) (pad c) := by
  obtain ⟨k,z,client,rise,inside,d,fall,imported⟩ := h.atSite
  rw [site_iff] at client rise fall
  rw [← Array.getElem?_toList] at client
  have call := l.mapped j _ client
  rw [Nat.zero_add] at call
  refine ⟨p.blocks.size+1+k,imported,call,_,
    z,_,up,d,down,?_,?_,?_⟩
  · simpa only [RelocTerm.relocate,Nat.add_assoc] using mapped l rise
  · simpa only [Nat.add_assoc] using mapped l inside
  · simpa only [RelocTerm.relocate,Nat.add_assoc] using mapped l fall

end Invoke
end Pipeline.RTMQ.Onboard
