import Conversion.CatSeqToRTMQ.Indexed.Point
import Pipeline.RTMQ.Host.Refinement

open CatSeq CatSeq.Source CatSeq.Template RTMQ.Spec RTMQ.IR RTMQ.Lowering
namespace Pipeline.RTMQ.Point
open IslandScheduler RTProgramCompiler CatSeq.CompileM CatSeq.Source.Mono CatSeq.Observation

abbrev Fixed := Block rack (arguments []) (UserOp rack)
abbrev Requests := List (ProgramM.PointEvent rack × Duration)
abbrev PendingPin := Pending .master

def Represents (x : PendingPin) (c : Pin) : Prop :=
  ∃ t i h, c = cmd t i h ∧ x.due.b = t ∧
    x.op = .peripheral (.ttlWrite (bit i) (level i h))

variable {s u : SeqState rack} {b : Binding Schema.empty}

private theorem issue {i : Fin 32} {v : Bool} {t : Duration}
    (zero : s.cursor.b = 0)
    (ok : Core.offset t (ProgramM.dispatch b t rest (.edge (.master (r := rack) 0 rfl i) v)) s = .ok ((),u)) :
    ∃ x, Represents x (cmd t.cycles i v) ∧ u.sites 0 = x :: s.sites 0 ∧
      u.grids = s.grids ∧ u.nodes = s.nodes := by
  obtain ⟨x,time,pay,sites,_,grids,nodes⟩ := ProgramM.issued_master zero ok
  refine ⟨x,⟨_,i,v,rfl,time,?_⟩,sites,grids,nodes⟩
  rw [pay]
  change IslandOp.peripheral (k := .master) (.ttlWrite (bit i ||| 0) (if v then (bit i ||| 0) else 0)) = _
  simp [level]

abbrev RequestsFor := Mono.Rows Represents

theorem RequestsFor.append {ps qs xs ys} (a : RequestsFor ps xs) (b : RequestsFor qs ys) :
    RequestsFor (ps ++ qs) (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h ih

private theorem divide {xs ys : Requests} {cs} (h : Lines (xs ++ ys) cs) :
    ∃ as bs, cs = as ++ bs ∧ Lines xs as ∧ Lines ys bs := by
  induction xs generalizing cs with
  | nil => exact ⟨[],cs,rfl,.nil,h⟩
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | stamp t =>
      obtain ⟨a,b,rfl,p,q⟩ := ih t
      exact ⟨a,b,rfl,.stamp p,q⟩
    | pin t =>
      obtain ⟨a,b,rfl,p,q⟩ := ih t
      exact ⟨_::a,b,rfl,.pin p,q⟩

private theorem gather {xs : Requests} {cs} (h : ProgramM.Issues b s u xs rest)
    (zero : s.cursor.b = 0) (pins : Lines xs cs) :
    ∃ ps, RequestsFor ps cs ∧ u.sites 0 = ps.reverse ++ (show List PendingPin from s.sites 0) ∧
      u.grids = s.grids ∧ u.nodes = s.nodes := by
  induction h generalizing cs with
  | empty => cases pins; exact ⟨[],.nil,rfl,rfl,rfl⟩
  | one ok =>
    cases pins with
    | stamp t => cases t; cases ok; exact ⟨[],.nil,rfl,rfl,rfl⟩
    | pin t =>
      cases t
      obtain ⟨x,h,a,g,n⟩ := issue zero ok
      exact ⟨[x],.cons h .nil,a,g,n⟩
  | stage _ _ ih => exact ih zero pins
  | seq left _ l r =>
    obtain ⟨_,_,rfl,p,q⟩ := divide pins
    obtain ⟨xs,f,ex,gx,nx⟩ := l zero p
    obtain ⟨ys,h,ey,gy,ny⟩ := r (by rw [left.cursor,zero]) q
    exact ⟨xs++ys,RequestsFor.append f h,by rw [ey,ex,List.reverse_append,List.append_assoc],gy.trans gx,ny.trans nx⟩
  | forked _ _ joined l r =>
    obtain ⟨_,_,rfl,p,q⟩ := divide pins
    obtain ⟨xs,f,ex,gx,_⟩ := l zero p
    obtain ⟨ys,h,ey,gy,_⟩ := r zero q
    obtain ⟨_,_,_,_,_,rfl⟩ := Parallel.join_ok joined
    refine ⟨xs++ys,RequestsFor.append f h,?_,?_,rfl⟩ <;>
      simp only [Parallel.combine,ey,ex,gy,gx,Parallel.rightEntry,Parallel.fork,
        List.append_nil,List.nil_append,List.append_assoc,List.reverse_append]


theorem lower_pins {p epoch : Fixed} {reg}
    (one : p.epochs = .last epoch)
    (shape : Mono.Straight Schema.empty epoch)
    (active : Observation.execute Schema.empty.lowerBinding {} 0 [] 0 0 epoch = some reg)
    (ok : ProgramM.lowerRegion x p {env := env,master := some 0} = .ok (y,u)) :
    RequestsFor (u.sites 0).reverse reg.commands ∧ u.cursor.b = reg.cursor.cycles ∧
      0 ≤ reg.cursor.cycles ∧ u.grids = [] ∧ u.nodes = [] := by
  obtain ⟨_,_,proof⟩ := ProgramM.lowerRegion_source ok
  rw [one] at proof
  cases proof with
  | last h =>
    obtain ⟨b,m,_,issued,_,waited⟩ := h
    have be : b = Schema.empty.lowerBinding := by
      cases b
      congr 1
      apply Vector.ext
      intro i hi
      exact Fin.elim0 ⟨i,hi⟩
    subst b
    obtain ⟨time,ls⟩ := shape.lines active
    obtain ⟨ps,items,eq,g,n⟩ := gather issued rfl ls
    erw [time] at waited
    have z : m.cursor.b = 0 := by rw [issued.cursor]
    unfold Core.wait require at waited
    split at waited <;> try contradiction
    cases waited
    simp only [eq,List.append_nil,List.reverse_reverse,z,Int.zero_add]
    exact ⟨items,trivial,of_decide_eq_true (by assumption),g,n⟩


abbrev Row := Device.Row Anchor PendingPin .master
def shifted (a : Anchor) (d : Nat) : Anchor := ⟨a.b - d⟩
def timer := Device.Clock.concrete shifted Anchor.b
abbrev tick (x : Row) := Device.issueKey shifted Anchor.b x
def Valid (x : Row) := x.timed.delay = 0 ∧
  ∃ m v, x.timed.payload = .peripheral (.ttlWrite m v) ∧ Clean m v

private theorem merged {x y z : Row}
    (h : Device.Joined (r := rack) 0 timer x y z)
    (px : Valid x) (py : Valid y) : Valid z := by
  obtain ⟨dx,m,v,hx,clean⟩ := px
  obtain ⟨dy,p,w,hy,_⟩ := py
  cases h with
  | @commit a b op _ _ _ _ pa pb _ merge =>
    rw [hx] at pa
    rw [hy] at pb
    cases pa
    cases pb
    change (if m &&& p == 0 then Except.ok (ε := String)
      (MasterOp.ttlWrite (m ||| p) ((v &&& m) ||| (w &&& p))) else .error "same-cycle pin collision") = .ok op at merge
    split at merge <;> try contradiction
    cases merge
    exact ⟨by simp [Device.combine,TimedOp.withPayload,TimedOp.releaseOwner,dx,dy],
      _,_,rfl,clean_union clean.1⟩

private theorem pending_ok {ps cs xs} {effects}
    (req : RequestsFor ps cs)
    (run : ps.mapM (pendingRow rack.boards[0] effects .master) = .ok xs) :
    (∀ x ∈ xs, x.timed.kind = .commit ∧ Valid x) ∧
    ∀ i t v, (t,v) ∈ xs.flatMap (Device.pinEdits timer Anchor.b i) ↔ Hit cs i t v := by
  induction req generalizing xs with
  | nil => cases run; exact ⟨by simp,by simp [Hit]⟩
  | @cons p c ps cs one _ ih =>
    obtain ⟨t,i,h,rfl,time,pay⟩ := one
    rw [List.mapM_cons] at run
    simp only [pendingRow,pay,bind,Except.bind,pure,Except.pure] at run
    split at run <;> try contradiction
    rename_i y hy
    cases hy
    split at run <;> try contradiction
    rename_i ys rest
    cases run
    obtain ⟨all,seen⟩ := ih rest
    refine ⟨List.forall_mem_cons.mpr ⟨⟨rfl,rfl,_,_,rfl,Mono.singleton i h⟩,all⟩,?_⟩
    intro j u v
    rw [List.flatMap_cons,List.mem_append,seen]
    change ((u,v) ∈ (if (bit i)[j] then [(p.due.b-0,(level i h)[j])] else []) ∨ _) ↔ _
    rw [time,Int.sub_zero,bit_eq]
    have eq : Hit (cmd t i h :: cs) j u v ↔ (t = u ∧ i = j ∧ h = v) ∨ Hit cs j u v := by
      simp [Hit,cmd,TtlOut.master]
      grind
    rw [eq]
    by_cases e : j = i
    · subst j
      have hi : (bit i)[i.val] = true := by simpa using bit_eq i i
      cases h <;> simp [level,hi] <;> grind
    · simp [e,Ne.symm e]


def Same (x : Row) (e : Mono.Edit) :=
  tick x = e.offset ∧ x.timed.desired.b = e.offset ∧
  x.timed.payload = .peripheral (.ttlWrite e.mask e.value)

private theorem edits {ws : List Row}
    (all : ∀ w ∈ ws, Valid w) (order : ws.Pairwise (fun x y => tick x < tick y)) :
    ∃ es, Rows Same ws es ∧ Chronological es ∧ (∀ e ∈ es, Clean e.mask e.value) ∧
      ∀ bit u v, (u,v) ∈ ws.flatMap (Device.pinEdits timer Anchor.b bit) ↔ Hits es bit u v := by
  induction ws with
  | nil => exact ⟨[],.nil,.nil,by simp,by simp [Hits]⟩
  | cons w ws ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp all
    obtain ⟨d,m,v,pay,clean⟩ := h
    obtain ⟨lt,next⟩ := List.pairwise_cons.mp order
    obtain ⟨es,rs,chrono,cleans,seen⟩ := ih rest next
    let e : Mono.Edit := ⟨tick w,m,v⟩
    have desired : w.timed.desired.b = e.offset := by
      simp [e,tick,Device.issueKey,Device.Row.tick,Device.Clock.concrete,shifted,d]
    refine ⟨e::es,.cons ⟨rfl,desired,pay⟩ rs,List.pairwise_cons.mpr ⟨?_,chrono⟩,
      List.forall_mem_cons.mpr ⟨clean,cleans⟩,?_⟩
    · clear ih rest next chrono cleans seen all order
      induction rs with
      | nil => simp
      | @cons p x ps xs h _ ih =>
        obtain ⟨first,tail⟩ := List.forall_mem_cons.mp lt
        exact List.forall_mem_cons.mpr ⟨h.1 ▸ first,ih tail⟩
    intro bit u level
    rw [List.flatMap_cons,List.mem_append,seen]
    have head : Device.pinEdits timer Anchor.b bit w =
        if m[bit] then [(e.offset,v[bit])] else [] := by
      simp only [Device.pinEdits,pay]
      rfl
    rw [head]
    have cons : Hits (e::es) bit u level ↔
        (e.offset = u ∧ m[bit] = true ∧ v[bit] = level) ∨ Hits es bit u level := by
      unfold Hits
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]; rfl
    rw [cons]
    cases h : m[bit.val] <;> simp <;> grind

private theorem normalized {cs ps xs es effects}
    (req : RequestsFor ps cs)
    (desc : Describes cs es)
    (run : ps.mapM (pendingRow rack.boards[0] effects .master) = .ok xs)
    (a : Device.Resolved (r := rack) 0 timer protect entry xs) : Rows Same a.rows es := by
  obtain ⟨all,seen⟩ := pending_ok req run
  have groups := a.masterGroups.1
  have valid : ∀ x ∈ a.rows, Valid x := by
    generalize a.rows = ys at groups ⊢
    induction groups with
    | start perm => exact fun x h => (all x (perm.mem_iff.mp h)).2
    | join l r _ merge ih =>
      simp only [List.forall_mem_append,List.forall_mem_cons] at ih ⊢
      exact ⟨ih.1,merged merge ih.2.1 ih.2.2.1,ih.2.2.2⟩
  obtain ⟨fs,rows,order,clean,pins⟩ := edits valid (a.commit_order (fun x hx => (all x hx).1))
  have eq := unique order desc.order clean (fun e he => (desc.valid e he).1) (by
    intro i t v
    have perm := groups.masterPins Anchor.b
      (fun _ _ h k => Int.le_antisymm (of_decide_eq_true h) (of_decide_eq_true k)) i
    exact (pins i t v).symm.trans (perm.mem_iff.trans ((seen i t v).trans (desc.pins i t v).symm)))
  exact eq ▸ rows


def Matches (shift : Nat) (x : Site .master) (e : Mono.Edit) :=
  x.desired = .fixed (e.offset + shift).toNat ∧ 0 ≤ e.offset + shift ∧
  x.op = .peripheral (.ttlWrite e.mask e.value)

theorem placed {cs shift xs es} (req : RequestsFor (s.sites 0).reverse cs)
    (desc : Describes cs es) (ok : resolveSites (r := rack) 0 s shift = .ok xs) :
    Rows (Matches shift) xs.1 es := by
  unfold resolveSites at ok
  simp only [bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i inputs hi
  split at ok <;> try contradiction
  rename_i result hr
  have rs := normalized req desc hi result
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i sites hs
  cases ok
  have ok := hs
  clear hs
  generalize result.rows = ys at ok rs
  clear hr desc
  induction rs generalizing sites with
  | nil => cases ok;exact .nil
  | @cons p e ps es h _ ih =>
    rw [List.mapM_cons] at ok
    simp only [bind,Except.bind,lowerAnchor,pure,Except.pure,h.2.1,h.2.2] at ok
    split at ok <;> try contradiction
    rename_i _ hh
    split at hh <;> try contradiction
    rename_i _ norm
    split at norm <;> try contradiction
    rename_i nn
    cases norm
    cases hh
    split at ok <;> try contradiction
    rename_i _ tail
    cases ok
    exact .cons ⟨rfl,Int.le_of_not_gt nn,rfl⟩ (ih _ tail)


end Pipeline.RTMQ.Point
