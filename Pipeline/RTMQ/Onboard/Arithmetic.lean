import Pipeline.RTMQ.Onboard.Slots
open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
variable {r : Rig} {s : Schema}


variable {k : BoardKind} {p : Plan s} {t : Timer s} {b : Binding s}

private theorem argSlots {cols : List s.Index} {args}
    (h : cols.mapM p.argument = .ok args) (j : Nat) {i} (col : cols[j]? = some i) :
    ∃ l, args[j]? = some (window l) ∧ p.inputs[l]? = some (.ticks i) := by
  induction cols generalizing j args with
  | nil => simp at col
  | cons c cols ih =>
    rw [List.mapM_cons] at h
    obtain ⟨r,hr,rest⟩ := Block.bind_ok h
    obtain ⟨rs,hrs,eq⟩ := Block.bind_ok rest
    cases eq
    cases j with
    | succ j => exact ih hrs j col
    | zero =>
      cases col
      unfold Plan.argument at hr
      split at hr <;> try contradiction
      rename_i n found
      obtain ⟨hn,sel,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
      refine ⟨n,by cases hr; rfl,?_⟩
      rw [Array.getElem?_eq_getElem hn]
      cases e : p.inputs[n] <;> simp [e] at sel
      rw [sel]

inductive Computes (args : List Reg) (p : Plan s) (b : Binding s) :
    List (RTStmt k) → Word → Word → Prop
  | nil (v) : Computes args p b [] v v
  | alu {ss acc out} (neg : Bool) (j : Fin 8) (l : Nat) (v : Word)
      (arg : args[j.val]? = some (window l)) (input : (p.payload b)[l]? = some v)
      (tail : Computes args p b ss (aluValue (op neg) acc v) out) :
      Computes args p b (.alu (op neg) (.localSlot 0) (.value (.localSlot 0))
        (.value (.arg j)) :: ss) acc out


private theorem eval_terms (b : Binding s) (xs : List (Term s)) {cols : List s.Index} {args}
    (slots : cols.mapM p.argument = .ok args)
    (known : ∀ t ∈ xs, t.1 ∈ cols) {body : List (RTStmt k)}
    (built : xs.mapM (addition cols) = .ok body) (acc : Word) :
    Computes args p b body acc (calculate b acc xs) := by
  induction xs generalizing body acc with
  | nil =>
    change Except.ok [] = _ at built
    cases built
    exact .nil _
  | cons t xs ih =>
    rw [List.mapM_cons] at built
    obtain ⟨stmt,hs,rest⟩ := Block.bind_ok built
    obtain ⟨tail,ht,eq⟩ := Block.bind_ok rest
    cases eq
    have index := List.idxOf_lt_length_iff.mpr (known t (by simp))
    obtain ⟨l,arg,src⟩ := argSlots slots _ ((List.getElem?_eq_getElem index).trans
      (congrArg some (List.getElem_idxOf index)))
    unfold addition at hs
    dsimp at hs
    split at hs <;> try contradiction
    rename_i hj
    cases hs
    exact .alu t.2 ⟨_,hj⟩ l (BitVec.ofInt 32 b.values[t.1].scalar) arg
      (by simp [Plan.payload,src,Codec.word]) (ih (fun x mem => known x (by simp [mem])) ht _)

theorem arithmetic_spec {f : RTFunc k} {args}
    (ok : arithmetic k p t = .ok (f,args)) (b : Binding s) :
    ∃ (arity : Fin 9) (body : List (RTStmt k)), arity.val = args.length ∧
      f = timerLeaf k arity (BitVec.ofInt 32 t.delay.ticks.bias) body ∧
      Computes args p b body (BitVec.ofInt 32 t.delay.ticks.bias) (t.result b) := by
  unfold arithmetic at ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨regs,slots,tail⟩ := Block.bind_ok ok
  obtain ⟨ss,stmts,last⟩ := Block.bind_ok tail
  split at last <;> try contradiction
  cases last
  refine ⟨_,ss,rfl,rfl,?_⟩
  rw [← Timer.arithmetic_agrees]
  exact eval_terms b _ slots (fun z hz => List.mem_eraseDups.mpr
    (List.mem_map.mpr ⟨z,hz,rfl⟩)) stmts _

end Pipeline.RTMQ.Onboard
