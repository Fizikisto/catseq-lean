import Pipeline.RTMQ.Onboard.Tone

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Straight ImageReplay CommitLog Host.Coherent IslandScheduler
open Conversion.CatSeqToRTMQ.Host
variable {s : Schema} {b : Binding s} {cs : Captures s} {xs : List Word}
variable {B : Type} [BoardIO B] [Logged B] [Observer B]
variable {emit : Host.Coherent.Row → List Instr} {zero : Int}

private theorem literal {x : Item s} {work ws}
    (h : recover cs x.1.context.calibratedIssueCycle.b x.1.payload = .ok work)
    (img : RowImage cs b x.1 (emit x.1)) (pay : x.1.payload = .words ws) :
    work = (emit x.1).map Materialization.fixed := by
  rw [img.unique (.fixed _ pay)]
  rw [pay,recover] at h
  exact (Except.ok.inj h).symm

private theorem applyRow {x : Item s} {work i j a z es}
    (h : recover cs x.1.context.calibratedIssueCycle.b x.1.payload = .ok work)
    (img : RowImage cs b x.1 (emit x.1))
    (f : Form cs b x zero i j a z es)
    (act : Action zero (emit x.1) (B := B) i j a z es) :
    Applied xs b zero work i j a z es := by
  cases f with
  | fixed pay =>
    rw [literal (x := x) h img pay]
    exact .fixed act
  | tone _ form legal sel advance time =>
    exact .tone _ _ _ _ _ legal sel advance time (form _ h)

/-- One contiguous group seen as a sequence of whole row operands.
The suffix may begin only after any two-row write has completed. -/
private inductive Group (cs : Captures s) (b : Binding s) (emit : Host.Coherent.Row → List Instr)
    (suffix : List (Item s)) : Int → List (Item s) → List (Materialization s) → Prop where
  | nil {t} : Group cs b emit suffix t [] []
  | cons {t x tail part work}
      (now : begins b x = t)
      (made : recover cs x.1.context.calibratedIssueCycle.b x.1.payload = .ok part)
      (width : (part.map Materialization.cost).sum = x.1.length)
      (img : RowImage cs b x.1 (emit x.1))
      (seam : tail = [] → ∀ y rest, suffix = y :: rest → ¬ Joined x y)
      (more : Group cs b emit suffix (t + x.1.length) tail work) :
      Group cs b emit suffix t (x::tail) (part ++ work)


private theorem Applied.nil {t a x} :
    Applied xs b t [] (B := B) x x a a [] := by
  intro code h _ v q fresh board _ hold _ _ _
  cases h
  exact ⟨v,⟨rfl,q,rfl,rfl,board,rfl,⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,
    fun _ _ => ⟨rfl,rfl⟩⟩,fresh,hold,rfl⟩

private theorem Group.apply {head tail t work i j a es}
    (g : Group cs b emit tail t head work)
    (steps : Effects cs b zero emit (head ++ tail) (B := B) i a j es) :
    ∃ k z first later, es = first ++ later ∧ Applied xs b (zero+t) work i k a z first ∧
      Effects cs b zero emit tail k z j later := by
  generalize eq : head ++ tail = items at steps
  induction steps generalizing t head work with
  | done =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq
    cases g
    exact ⟨_,_,[],[],rfl,.nil,.done⟩
  | cons form act rest ih =>
    cases g with
    | nil =>
      cases eq
      exact ⟨_,_,[],_,rfl,.nil,.cons form act rest⟩
    | cons now h width img _ more =>
      obtain ⟨rfl,eq1⟩ := List.cons.inj eq
      obtain ⟨k,z,first,later,rfl,step,after⟩ := ih more eq1
      rw [now] at act form
      rw [← width,← Int.add_assoc] at step
      exact ⟨k,z,_ ++ first,later,(List.append_assoc ..).symm,
        (applyRow h img form act).append step,after⟩
  | joined pair near act rest ih =>
    cases g with
    | nil =>
      cases eq
      exact ⟨_,_,[],_,rfl,.nil,.joined pair near act rest⟩
    | @cons t x _ p _ now h width img seam more =>
      obtain ⟨rfl,eq1⟩ := List.cons.inj eq
      cases more with
      | nil => exact (seam rfl _ _ eq1 pair).elim
      | @cons _ y _ q _ _ k len img' _ more =>
        obtain ⟨rfl,eq2⟩ := List.cons.inj eq1
        obtain ⟨j,z,first,later,rfl,step,after⟩ := ih more eq2
        obtain ⟨_,_,px,py⟩ := pair.words
        rw [now] at act
        have both := Applied.fixed (xs := xs) (b := b) act
        rw [List.map_append,← literal (x := x) h img px,← literal (x := y) k img' py] at both
        rw [← List.append_assoc p q]
        rw [show zero + (t + x.1.length + y.1.length) =
          zero+t + ((p ++ q).map Materialization.cost).sum by
          rw [List.map_append,List.sum_append,width,len];omega] at step
        exact ⟨j,z,_ ++ first,later,(List.append_assoc ..).symm,both.append step,after⟩


variable {r : Rig} {commits : Std.TreeMap Nat (Packet r s)}

private theorem headTag {x ys ps tag} (gs : PacketGroups commits cs (x::ys) ps tag) :
    tag = some (x.1.context.calibratedIssueCycle.b,x.1.start.b,x.2) := by
  generalize e : x::ys = rows at gs
  cases gs with
  | nil => contradiction
  | cons part _ _ =>
    cases part <;> obtain ⟨rfl,_⟩ := List.cons.inj e <;> rfl

private theorem collect {off due key rows p ys}
    (part : PacketGroup commits cs off due key rows p)
    (images : ∀ x ∈ rows, RowImage cs b x (emit x))
    (seam : ∀ x, rows.getLast? = some x → ∀ y rest, ys = y :: rest → ¬ Joined (x,off) y) :
    Group cs b emit ys ((off.eval b).cycles+key) (rows.map (·,off)) p.work := by
  induction part with
  | @last row p q _ words width _ _ =>
    rw [← List.append_nil q.work]
    exact .cons rfl words width (images row (.head _)) (fun _ => seam _ rfl) .nil
  | @prepend row q next more work part _ words width joined _ _ ih =>
    rw [joined]
    refine .cons rfl words width (images row (.head _)) ?_ ?_
    · intro e
      exact (part.present (List.map_eq_nil_iff.mp e)).elim
    rw [Int.add_assoc,← Int.natCast_add]
    exact ih (fun x mem => images _ (.tail _ mem)) (fun x e => seam x (by
      rwa [List.getLast?_cons_of_ne_nil part.present]))

theorem packetActions {arm finish drain items steps ps tag i a j es}
    (times : Deadlines b finish drain arm steps ps)
    (groups : PacketGroups commits cs items ps tag)
    (anchors : ∀ x ∈ items, AtDeadline commits x.1 x.2)
    (images : ∀ x ∈ items, RowImage cs b x.1 (emit x.1))
    (eff : Effects cs b zero emit items (B := B) i a j es) :
    Actions xs b zero finish drain arm steps i a j es := by
  induction times generalizing items tag i a es with
  | done gap =>
    cases groups
    cases eff
    exact .done gap
  | @step arm g p steps ps gap _ _ _ ih =>
    cases groups with
    | @cons off due key rows ys _ _ tag part seam after =>
      have mem (x) (hx : x ∈ rows) :
          (x,off) ∈ rows.map (·,off) ++ ys :=
        List.mem_append_left _ (List.mem_map_of_mem hx)
      have start := part.start b (fun x hx => anchors _ (mem x hx))
      have g := collect (ys := ys) part (fun x hx => images _ (mem x hx)) (by
        intro x e y rest eq pair
        obtain ⟨_,_,pay,_⟩ := pair.words
        subst ys
        have ports : stagedPorts x.payload = 0 := by rw [pay];rfl
        apply seam x e pair.early ports
        exact (headTag after).trans (by rw [pair.due,pair.next,← pair.offset]))
      obtain ⟨_,_,_,_,rfl,act,tail⟩ := g.apply (xs := xs) eff
      rw [← start] at act
      exact .step gap act (ih after (fun x h => anchors x (List.mem_append_right _ h))
        (fun x h => images x (List.mem_append_right _ h)) tail)

end Pipeline.RTMQ.Onboard
