import RTMQ.Analysis.Active
import Pipeline.RTMQ.Host.RwgTraversal

open CatSeq Conversion.CatSeqToRTMQ.Host
namespace Pipeline.RTMQ.Host.Coherent
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source BoardSelection IslandScheduler
open CalendarProof ImageReplay

variable {caps : RwgCaps} {cal : Calendar Work} {s : Schema} {r : Rig}
    {keys : List (RFKey r s caps)} {k : RFKey r s caps}
    {items past : List (Item s)} {x y : Item s}
    {b : Binding s} {zero : Int} {cs : Captures s} {emit : Row → List Instr}
    {commits : Std.TreeMap Nat (Packet r s)} {args : Operands} {base : ToneTable}
    {rx : RwgState caps} {marks : Word}

def Spaced (b : Binding s) (commits : Std.TreeMap Nat (Packet r s)) (items : List (Item s)) :=
  items.Pairwise fun x y => ∀ i : Fin 4, Fires commits x.1 i → Touches commits y.1 i →
    begins b x + (parUpdCycles : Int) ≤ begins b y

structure Running (b : Binding s) (zero : Int) (commits : Std.TreeMap Nat (Packet r s))
    (items : List (Item s)) (rx : RwgState caps) (marks : Word) : Prop where
  value : rx.marks = marks
  small : marks &&& 15 = marks
  owned : marks &&& ~~~rx.markOwned = 0
  unused : rx.ttl &&& rx.markOwned = 0
  access : ∀ z ∈ items, ∀ i : Fin 4, Touches commits z.1 i →
    (rx.portReady[i] : Int) ≤ zero + begins b z ∧ (rx.strobeReady[i] : Int) ≤ zero + begins b z

theorem Running.tail (h : Running b zero commits (x::items) rx marks) :
    Running b zero commits items rx marks :=
  {h with access := fun z hz => h.access z (.tail _ hz)}

theorem Running.after {ports : BitVec 4} (h : Running b zero commits (x::items) rx marks)
    (pos : 0 ≤ zero + begins b x)
    (fired : ∀ i : Fin 4, ports.getLsbD i.val → Fires commits x.1 i)
    (spacing : Spaced b commits (x::items)) :
    Running b zero commits items (Rwg.sample rx (zero+begins b x).toNat ports 0 0 0) marks := by
  have same : Rwg.updateMarks rx.marks 0 0 = rx.marks := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Rwg.updateMarks,masked,hi]
    exact fun _ => (by decide : ∀ j : Fin 32, (4294967295#32).getLsbD j.val = true) ⟨i,hi⟩
  refine ⟨same.trans h.value,h.small,h.owned,h.unused,?_⟩
  intro z hz i touch
  by_cases ok : ports.getLsbD i.val
  · have gap := (List.pairwise_cons.mp spacing).1 z hz i (fired i ok) touch
    simp [Rwg.sample,ok]
    omega
  simp at ok
  simpa [Rwg.sample,ok] using h.tail.access z hz i touch

structure DeviceRows (caps : RwgCaps) (cs : Captures s) (b : Binding s) (zero : Int)
    (cal : Calendar Work) (items : List (Item s)) (emit : Row → List Instr)
    (commits : Std.TreeMap Nat (Packet r s)) : Prop
    extends CalendarProof caps cs b zero cal items emit where
  anchors : ∀ z ∈ items, AtDeadline commits z.1 z.2
  quiet : ∀ z ∈ items, High z.1.allocation → commits[z.1.start.b]? = none
  intact : items.Pairwise (Unbroken commits)

def Linked (commits : Std.TreeMap Nat (Packet r s)) (keys : List (RFKey r s caps)) :=
  ∀ k ∈ keys, ∃ p, commits[k.1]? = some p ∧ p.issue = k.2.issue ∧
      RwgOp.lower caps k.2.timed.payload 19 = some p.plan

theorem DeviceRows.time (d : DeviceRows caps cs b zero cal (past ++ x::items) emit commits)
    (link : Linked commits (k::keys)) (endAt : x.1.start.b = x.1.context.calibratedIssueCycle.b)
    (key : x.1.start.b = k.1) :
    begins b x = (k.2.issue.eval b).cycles := by
  obtain ⟨p,hit,issue,_⟩ := link k (.head _)
  rw [← key] at hit
  have off := ((d.anchors x (List.mem_append_right _ (.head _))) endAt).2 p hit
  change x.2 = p.issue - Time.fixed ⟨x.1.start.b⟩ at off
  simp [begins,off,issue]
  exact Int.sub_add_cancel ..


theorem DeviceRows.adjacent (d : DeviceRows caps cs b zero cal (past ++ x::y::items) emit commits)
    (high : High x.1.allocation) (adj : x.1.start.b + 1 = y.1.start.b) (len : x.1.length = 1) :
    x.2 = y.2 ∧ begins b x + 1 = begins b y := by
  have empty := d.quiet x (List.mem_append_right _ (.head _)) high
  have safe := (List.pairwise_cons.mp (List.pairwise_append.mp d.intact).2.1).1 y (.head _)
  have same := safe empty (by rwa [len])
  refine ⟨same,?_⟩
  simp [begins,same,← adj,Int.add_assoc]

def priorTable (base : ToneTable) (args : Operands) (cal : Calendar Work) (key : Nat) :=
  (cal.allocations.filter fun a => a.start.b < key).foldl (stageRow args) base

theorem Clock.table (clock : Clock b zero cal (past ++ x::items)) :
    priorTable base args cal x.1.start.b = (allocs past).foldl (stageRow args) base := by
  unfold priorTable
  rw [← clock.view,List.map_append,List.filter_append]
  congr 1
  rw [List.filter_eq_self.mpr]
  · rw [List.filter_eq_nil_iff.mpr, List.append_nil]
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    have le := before_head ((List.pairwise_append.mp clock.sorted).2.1)
      (List.mem_map_of_mem (f := fun j : Item s => j.1.allocation) hz)
    simpa using (Nat.not_lt.mpr le)
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  exact decide_eq_true (clock.prior z hz)

def digital (b : Binding s) (zero : Int) (marks : Word) (bank : Nat → ToneTable) (k : RFKey r s caps) :
    List Event :=
  let t := (zero + (k.2.issue.eval b).cycles).toNat
  match k.2.timed.payload with
  | .pdmWrite v => [⟨t,.pdm (v &&& 0x7777)⟩]
  | .rwgCommit ports _ _ _ => captures caps (bank k.1) t ports (strobeWord marks ports)
  | _ => []


theorem Linked.tail (h : Linked commits (k::keys)) : Linked commits keys :=
  fun _ hz => h _ (.tail _ hz)

theorem Linked.fires (h : Linked commits (k::keys)) {ports}
    (op : k.2.timed.payload = .rwgCommit ports 0 0 0)
    (key : x.1.start.b = k.1) (endAt : x.1.start.b = x.1.context.calibratedIssueCycle.b) :
    ∀ i : Fin 4, ports.getLsbD i.val → Fires commits x.1 i := by
  obtain ⟨p,hit,_,enc⟩ := h k (.head _)
  rw [op] at enc
  intro i en
  exact ⟨endAt,p,key.symm ▸ hit,by rwa [(commit_issue enc).2.2.1]⟩

theorem DeviceRows.rest (d : DeviceRows caps cs b zero cal (past ++ x::items) emit commits) :
    DeviceRows caps cs b zero cal ((past ++ [x]) ++ items) emit commits := by
  simpa using d

/-- Only SBG strobes change sampled rows or deadlines. Preparatory
instructions may update staging or the selector, but cannot change this view. -/
structure Sampled (x y : RwgState caps) (es : List Event) : Prop where
  ttl : y.ttl = x.ttl
  owned : y.markOwned = x.markOwned
  lanes : ∀ (p : Fin 4) (i : Fin 32), i.val < caps.tonesPerPort →
    Active.latched y p i = es.foldl (Active.onLane Active.latch p i) (Active.latched x p i)

theorem Sampled.refl (x : RwgState caps) : Sampled x x [] := ⟨rfl,rfl,fun _ _ _ => rfl⟩

theorem Sampled.append {x y z : RwgState caps} {es fs}
    (a : Sampled x y es) (b : Sampled y z fs) : Sampled x z (es ++ fs) :=
  ⟨b.ttl.trans a.ttl,b.owned.trans a.owned,fun p i h => by
    rw [List.foldl_append,← a.lanes p i h,b.lanes p i h]⟩

theorem DeviceRows.prepare (d : DeviceRows caps cs b zero cal (past ++ x::items) emit commits)
    (values : ∀ key (lane : Fin 128) (c : Capture s) vars, cs[(key,lane.val)]? = some (c,vars) →
      args key lane = c.concrete b)
    (safe : Running b zero commits (x::items) rx marks) (prep : Preparation x.1.allocation) :
    ∃ out, (Form cs b x (zero + begins b x) rx out
        (held b zero past) (held b zero (past ++ [x])) [] ∧ Action (zero + begins b x) (emit x.1) rx out
        (held b zero past) (held b zero (past ++ [x])) []) ∧
      Running b zero commits items out marks ∧ out.tones = stageRow args rx.tones x.1.allocation ∧
      out.pdm = rx.pdm ∧ Sampled rx out [] := by
  cases prep with
  | tone pay =>
    rename_i t
    let i : Fin 4 := ⟨t.lane.val/32,by omega⟩
    have ready := (safe.access x (.head _) i (.inr ⟨t,pay,rfl⟩)).1
    have access : (rx.portReady.getD (t.lane.val/32) 0 : Int) ≤ zero + begins b x := by
      simpa [Vector.getD,i,show t.lane.val/32 < 4 by omega] using ready
    exact ⟨_,d.tone rx t pay values access,
      ⟨safe.value,safe.small,safe.owned,safe.unused,safe.tail.access⟩,rfl,rfl,⟨rfl,rfl,fun _ _ _ => rfl⟩⟩
  | select lane pay => exact ⟨_,⟨.fixed pay,d.select rx lane pay⟩,safe.tail,(by simp [stageRow,pay]),rfl,.refl _⟩
  | load pay lo hi => exact ⟨_,⟨.fixed pay,d.load rx _ _ pay lo hi⟩,safe.tail,(by simp [stageRow,pay]),rfl,.refl _⟩


def writePdm (prior : Word) (w : ProjectedWrite r s (.rwg caps)) :=
  match w.timed.payload with
  | .pdmWrite v => v &&& 0x7777
  | _ => prior

theorem InOrder.execute (order : InOrder cal keys items)
    (d : DeviceRows caps cs b zero cal (past ++ items) emit commits)
    (values : ∀ key (lane : Fin 128) (c : Capture s) vars, cs[(key,lane.val)]? = some (c,vars) →
      args key lane = c.concrete b)
    (link : Linked commits keys) (safe : Running b zero commits items rx marks)
    (space : Spaced b commits items)
    (table : rx.tones = (allocs past).foldl (stageRow args) base) :
    ∃ out, Effects cs b zero emit items rx (held b zero past) out
      (keys.flatMap (digital b zero marks (priorTable base args cal))) ∧
      Sampled rx out (keys.flatMap (digital b zero marks (priorTable base args cal))) ∧
      out.marks = marks ∧ out.pdm = (keys.map Prod.snd).foldl writePdm rx.pdm ∧
      out.tones = cal.allocations.foldl (stageRow args) base := by
  induction order generalizing past rx with
  | nil =>
    refine ⟨_,.done,.refl _,safe.value,rfl,?_⟩
    rw [← d.toClock.view,List.append_nil]
    exact table
  | setup prep _ ih =>
    obtain ⟨u,act,ok,eq,pdm,ready⟩ := d.prepare values safe prep
    obtain ⟨out,more,frame,mark,final,bankEnd⟩ := ih d.rest link ok (List.pairwise_cons.mp space).2
      (by simp [allocs,eq,table])
    exact ⟨_,.cons act.1 act.2 more,ready.append frame,mark,by rw [← pdm]; exact final,bankEnd⟩
  | @pdm _ _ x k v op key endAt low high _ ih =>
    let u : RwgState caps := {rx with pdm := v &&& 0x7777}
    have ok : Running b zero commits _ u marks :=
      ⟨safe.value,safe.small,safe.owned,safe.unused,safe.tail.access⟩
    obtain ⟨out,more,frame,mark,final,bankEnd⟩ := ih d.rest link.tail ok (List.pairwise_cons.mp space).2
      (by simp [allocs,u,table,stageRow,CalendarEntry.allocation,low])
    have time := d.time link endAt key
    rw [List.flatMap_cons]
    simp only [digital,op,← time]
    exact ⟨_,.cons (.fixed low) (d.pdm rx v low high) more,⟨frame.ttl,frame.owned,frame.lanes⟩,mark,
      by simpa only [List.map_cons,List.foldl_cons,writePdm,op] using! final,bankEnd⟩
  | @pair _ _ x y k v op key endAt adj len due high low _ ih =>
    let u : RwgState caps := {rx with pdm := v &&& 0x7777}
    have ok : Running b zero commits _ u marks :=
      ⟨safe.value,safe.small,safe.owned,safe.unused,safe.tail.tail.access⟩
    obtain ⟨out,more,frame,mark,final,bankEnd⟩ := ih d.rest.rest link.tail ok
      (List.pairwise_cons.mp (List.pairwise_cons.mp space).2).2
      (by simp [allocs,u,table,stageRow,CalendarEntry.allocation,high,low])
    have time := d.rest.time link endAt key
    obtain ⟨same,near⟩ := d.adjacent ⟨_,high⟩ adj len
    rw [List.flatMap_cons]
    simp only [digital,op,← time]
    rw [List.append_assoc] at more
    exact ⟨_,.joined ⟨by omega,by omega,by omega,same,_,_,high,low⟩
      (by rw [len];exact near) (d.pdmPair rx v high low near) more,⟨frame.ttl,frame.owned,frame.lanes⟩,mark,
      by simpa only [List.map_cons,List.foldl_cons,writePdm,op] using! final,bankEnd⟩
  | @strobe _ _ _ _ x k ports op nz key endAt pay mask _ ih =>
    have pos : 0 ≤ zero + begins b x := by
      have pos := d.base x (List.mem_append_right _ (.head _))
      unfold begins;omega
    have fired := link.fires op key endAt
    have ok := safe.after pos fired space
    obtain ⟨out,more,frame,mark,final,bankEnd⟩ := ih d.rest link.tail ok (List.pairwise_cons.mp space).2
      (by simp [allocs,Rwg.sample,table,stageRow,CalendarEntry.allocation,pay])
    have time := d.time link endAt key
    have act := d.strobe rx pay mask nz (by rw [safe.value];exact safe.small)
      (by rw [safe.value];exact safe.owned) safe.unused (by
        intro i hit
        have ready := (safe.access x (.head _) i (.inl (fired i hit))).2
        omega)
    have bank : priorTable base args cal k.1 = rx.tones := by
      rw [← key,d.toClock.table,table]
    rw [List.flatMap_cons]
    simp only [digital,op,← time,bank]
    rw [safe.value] at act
    have sampled : Sampled rx (Rwg.sample rx (zero + begins b x).toNat ports 0 0 0)
        (captures caps rx.tones (zero + begins b x).toNat ports (strobeWord marks ports)) :=
      ⟨rfl,rfl,fun p i hi => Active.latched_sample rx p i hi _ _ _⟩
    exact ⟨_,.cons (.fixed pay) act more,sampled.append frame,mark,
      by simpa only [List.map_cons,List.foldl_cons,writePdm,op] using! final,bankEnd⟩

end Pipeline.RTMQ.Host.Coherent
