import Pipeline.RTMQ.Onboard.Call

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Preparation Straight CoreDefs
variable {s : Schema} {k : BoardKind} {p : Plan s} {b : Binding s} {args : List Reg}
variable {B : Type} [BoardIO B] {u : State B}

private def Drained (a : AllocState) : Prop := a.readyBy = 0 ∧ a.mulReady = 0 ∧ a.divReady = 0

private theorem fold_state {f : RTFunc k} {body : List (RTStmt k)} {x y}
    (terms : Computes args p b body x y)
    (initial : AllocState) (clean : Drained initial) {final}
    (ok : body.foldlM (allocStmt f) initial = some final) : Drained final := by
  induction terms generalizing initial with
  | nil => change some initial = _ at ok; cases ok;exact clean
  | alu _ _ _ _ _ _ _ ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨a,stmt,rest⟩ := Option.bind_eq_some_iff.mp ok
    apply ih a _ rest
    simp only [allocStmt,issueStmt] at stmt
    obtain ⟨_,_,stmt⟩ := Option.bind_eq_some_iff.mp stmt
    obtain ⟨_,_,stmt⟩ := Option.bind_eq_some_iff.mp stmt
    obtain ⟨_,_,stmt⟩ := Option.bind_eq_some_iff.mp stmt
    cases stmt
    exact clean

private theorem shape {f : RTFunc k} {t : Timer s}
    (built : arithmetic k p t = .ok (f,args)) (b : Binding s) : OneLocalLeaf f := by
  obtain ⟨arity,ss,_,rfl,_⟩ := arithmetic_spec built b
  exact ⟨1,arity,_,_,rfl⟩


private theorem emitted {f : RTFunc k} {t : Timer s}
    (built : arithmetic k p t = .ok (f,args)) (b : Binding s)
    {c : FuncCode k} (emission : LeafEmission f c) :
    ∃ code, c.blocks = #[⟨code,.retLnk⟩] ∧ Leaf k p t args code := by
  obtain ⟨block,a,vs,xs,d,hb,ret,allocated,moved,drain,blockEq⟩ := emission
  have clean : Drained a := by
    obtain ⟨_,expr,_,steps⟩ := allocation_body built b hb allocated
    exact fold_state expr _ ⟨rfl,rfl,rfl⟩ steps
  rw [clean.1,clean.2.1,clean.2.2] at drain
  simp [Scheduling.TimeBoundary.plan,Scheduling.Boundary.padding] at drain
  subst d
  exact ⟨_,blockEq,⟨_,_,_,_,_,built,hb,allocated,ret,moved,rfl⟩⟩


theorem indexed {α β : Type} {xs : Array α} {ys : Array β}
    {f : α → Except String β} (ok : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  obtain ⟨xs⟩ := xs
  change Array.mapM f xs.toArray = _ at ok
  rw [List.mapM_toArray] at ok
  change (xs.mapM f >>= fun zs => Except.ok zs.toArray) = _ at ok
  obtain ⟨zs,h,eq⟩ := Block.bind_ok ok
  cases eq
  simp only [List.size_toArray,List.getElem?_toArray]
  clear ok
  induction xs generalizing zs with
  | nil => change Except.ok [] = _ at h; cases h; simp
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y,hy,rest⟩ := Block.bind_ok h
    obtain ⟨ys,tail,eq⟩ := Block.bind_ok rest
    cases eq
    obtain ⟨size,atIndex⟩ := ih ys tail
    refine ⟨by simp [size],?_⟩
    intro i x hx
    cases i with
    | zero => cases hx;exact ⟨_,rfl,hy⟩
    | succ j => exact atIndex j x hx

theorem library {fs : Array (RTFunc k × List Reg)} {base width lib}
    (ar : p.timers.mapM (arithmetic k p) = .ok fs)
    (compiled : compileRTFunc (fs.map Prod.fst) base slotBase width = some lib)
    (binding : Binding s) :
    fs.size = p.timers.size ∧ lib.blocks.size = p.timers.size ∧
    ∀ j t, p.timers[j]? = some t → ∃ f args code sig,
      fs[j]? = some (f,args) ∧ lib.callTarget? j = some (base+j,sig) ∧
      lib.blocks[j]? = some ⟨code,.retLnk⟩ ∧ Leaf k p t args code := by
  obtain ⟨size,rows⟩ := indexed ar
  have leaves : ∀ f ∈ fs.map Prod.fst, OneLocalLeaf f := by
    intro f hf
    obtain ⟨i,hi⟩ := Array.mem_iff_getElem?.mp hf
    have small := (Array.getElem?_eq_some_iff.mp hi).choose
    rw [Array.size_map,size] at small
    obtain ⟨⟨fn,args⟩,atFs,built⟩ := rows i _ (Array.getElem?_eq_getElem small)
    simp [atFs] at hi
    subst f
    exact shape built binding
  obtain ⟨count,entry⟩ := compileRTFunc_leaves leaves compiled
  refine ⟨size,by rw [count,Array.size_map,size],?_⟩
  intro j t hj
  obtain ⟨⟨f,args⟩,atFs,built⟩ := rows _ _ hj
  obtain ⟨c,dest,block,e⟩ := entry j f (by simp [atFs])
  obtain ⟨code,blocks,proof⟩ := emitted built binding e
  exact ⟨f,args,code,_,atFs,dest,by rw [block,blocks];rfl,proof⟩


end Pipeline.RTMQ.Onboard
