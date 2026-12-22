import Pipeline.RTMQ.Onboard.Operands
import Pipeline.RTMQ.Onboard.Gaps

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Conversion.CatSeqToRTMQ.Host

variable {s : Schema} {r : Rig} {p q : Plan s} {b : Binding s} {g : FetchGap s}
variable {i : BoardId r} {a : Island r s}

inductive Staged (b : Binding s) (xs : List Word) :
    List (FetchGap s × Packet r s) → List (Row r s) → Prop
  | nil : Staged b xs [] []
  | cons {g : FetchGap s} {pkt : Packet r s} {ws ps rest}
      (moves : Relocated b xs pkt.work ws)
      (safe : ws.all packetWord)
      (tail : Staged b xs ps rest) :
      Staged b xs ((g,pkt)::ps) ((g,.ordinary pkt,ws)::rest)

private theorem slice_append (pre part post : List Word) :
    Slice (pre ++ part ++ post) pre.length part := by
  intro i w pos
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left lt,pos]

theorem collected {t out : Table r s} {rows : List (FetchGap s × Packet r s)}
    (ok : (rows.map ordinaryStep).foldlM collectRow t = .ok out)
    (b : Binding s) (extra : List Word) :
    ∃ vs rs, out.1.toList = t.1.toList ++ vs ∧ out.2.toList = t.2.toList ++ rs ∧
      Staged b (out.1.toList.map (Codec.word b) ++ extra) rows rs := by
  induction rows generalizing t with
  | nil => cases ok; exact ⟨[],[],by simp,by simp,.nil⟩
  | cons row rows ih =>
    obtain ⟨g,pkt⟩ := row
    rw [List.map_cons,List.foldlM_cons] at ok
    obtain ⟨mid,h,rest⟩ := Block.bind_ok ok
    simp only [ordinaryStep,collectRow] at h
    obtain ⟨⟨vs,ws⟩,hp,h⟩ := Block.bind_ok h
    cases h
    obtain ⟨eq,_,safe⟩ := packet_spec hp
    obtain ⟨more,rs,all,ps,tail⟩ := ih rest
    simp only [Array.toList_append,Array.toList_push,List.append_assoc] at all ps
    refine ⟨_,_,all,ps,.cons ?_ safe tail⟩
    have move := relocate_work b (out.1.toList.map (Codec.word b) ++ extra) t.1.size pkt.work
    rw [eq] at move
    apply move
    rw [all]
    simp only [List.map_append,List.append_assoc]
    simpa only [List.length_map,Array.length_toList,List.append_assoc] using
      slice_append (t.1.toList.map (Codec.word b)) (vs.map (Codec.word b))
        (more.map (Codec.word b) ++ extra)

inductive Body (p : Plan s) (b : Binding s) (drain : FetchGap s) :
    Nat → List (FetchGap s × Packet r s) → List LinkBlock → Prop
  | done {j z} (last : Delay p b drain j z) : Body p b drain j [] [z]
  | step {j z g pkt ps rest} {op : LinkBlock}
      (delay : Delay p b g j z) (dst : op.term = .fallthrough (j+2))
      (moves : Relocated b (p.values b) pkt.work op.body)
      (safe : op.body.all packetWord)
      (tail : Body p b drain (j+2) ps rest) :
      Body p b drain j ((g,pkt)::ps) (z::op::rest)

theorem Delay.same {z j} (d : Delay p b g j z) (x : q.inputs = p.inputs)
    (t : q.timers = p.timers) : Delay q b g j z := by
  cases d with
  | fixed n eq fit => exact .fixed n eq fit
  | armed a k slot which arm fetch => exact .armed a k (x.symm ▸ slot) (t.symm ▸ which) arm fetch

theorem placed_rows {base steps rows} {mid : Plan s} {last : FetchGap s}
    {xs} (pack : Staged b xs (r := r) steps rows)
    (ok : rows.foldlM (placeRow base) p = .ok mid) (values : xs = p.values b)
    (done : gap mid last.arm last.fetch = .ok q) :
    q.inputs = p.inputs ∧ q.timers = p.timers ∧
      ∃ blocks, q.blocks.toList = p.blocks.toList ++ blocks ∧
        Body q b last p.blocks.size steps blocks := by
  induction pack generalizing p with
  | nil =>
    cases ok
    obtain ⟨x,t,z,eq,delay⟩ := allocated_gap (g := last) done b
    exact ⟨x,t,[z],by rw [eq,Array.toList_push],.done (delay.same x t)⟩
  | @cons g pkt ws ps rest moves safe tail ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨post,h,ok⟩ := Block.bind_ok ok
    unfold placeRow at h
    obtain ⟨pre,hg,h⟩ := Block.bind_ok h
    cases h
    obtain ⟨x,t,z,eq,delay⟩ := allocated_gap (g := g) hg b
    have vals : pre.values b = p.values b := by simp only [Plan.values,Plan.payload,x,t]
    obtain ⟨xx,tt,bs,eq',body⟩ := ih ok (values.trans vals.symm)
    change q.inputs = pre.inputs at xx
    change q.timers = pre.timers at tt
    have inputs := xx.trans x
    have timers := tt.trans t
    simp only [eq,Array.size_push,Array.toList_push,List.append_assoc,List.cons_append,
      List.nil_append] at eq' body
    refine ⟨inputs,timers,_,eq',.step (delay.same inputs timers) rfl ?_ safe body⟩
    simp only [values,Plan.values,Plan.payload,inputs,timers] at moves ⊢
    exact moves

theorem layout_body {a : Island r s} (success : layout a i = .ok p)
    (direct : a.reservations i = (a.boards i).map Reservation.ordinary) (b : Binding s) :
    p.inputs.size ≤ liveLimit ∧ p.inputs.size+p.timers.size ≤ RTMQ.RegisterWindow.driverWidth ∧
      Body p b (a.stream i).2.drain 0 (a.stream i).2.steps.toList p.blocks.toList := by
  unfold layout layoutStreams at success
  simp only [List.foldl_nil,List.map_nil,List.sum_nil,Nat.add_zero,placeStreams] at success
  obtain ⟨timers,_,success⟩ := Block.bind_ok success
  obtain ⟨_,_,success⟩ := Block.bind_ok success
  obtain ⟨⟨inputs,packets⟩,collect,success⟩ := Block.bind_ok success
  obtain ⟨_,width,success⟩ := Block.bind_ok success
  obtain ⟨mid,placed,done⟩ := Block.bind_ok success
  obtain ⟨steps,drain⟩ := a.same_steps i direct
  rw [← Array.foldlM_toList,steps] at collect
  rw [← Array.foldlM_toList] at placed

  obtain ⟨_,_,_,eq,staged⟩ := collected collect b (timers.toList.map (·.result b))
  simp only [List.nil_append] at eq
  rw [← eq] at staged
  rw [drain] at done
  obtain ⟨inp,ts,_,shape,body⟩ := placed_rows (last := (a.stream i).2.drain) staged placed rfl done
  simp only [emptyPlan,Array.toList_empty,List.nil_append] at shape
  rw [shape,inp,ts]
  unfold checkWidth at width
  split at width <;> try contradiction
  have h : inputs.size ≤ liveLimit ∧ inputs.size + timers.size ≤ RTMQ.RegisterWindow.driverWidth := by
    simpa using ‹(decide (inputs.size ≤ liveLimit) && decide (inputs.size + timers.size ≤ RTMQ.RegisterWindow.driverWidth)) = true›
  exact ⟨h.1,h.2,body⟩

end Pipeline.RTMQ.Onboard
