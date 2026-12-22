import Pipeline.RTMQ.Onboard.Pending

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Preparation Straight CoreDefs
variable {s : Schema} {k : BoardKind} {p : Plan s} {b : Binding s} {args : List Reg}
variable {B : Type} [BoardIO B] {u : State B}

open ImageReplay CommitLog Host.Coherent
variable [Logged B] [Observer B]
variable {im : Image s} {sym : SymTab} {blocks : Array LinkBlock}

def libBase (p : Plan s) (barrier : Array LinkBlock) :=
  6+p.timers.size+barrier.size+p.blocks.size+1+p.service.size

/-- State the sites by projecting the linked blocks. No block construction
is needed by the proof interface. -/
def Site (blocks : Array LinkBlock) (i : Nat) (body : List Instr) (term : RelocTerm) :=
  ∃ b, blocks[i]? = some b ∧ b.body = body ∧ b.term = term

theorem site_iff {i : Nat} {body term} :
    Site blocks i body term ↔ blocks[i]? = some ⟨body,term⟩ := by
  constructor
  · rintro ⟨⟨_,_⟩,h,rfl,rfl⟩; exact h
  · intro h; exact ⟨_,h,rfl,rfl⟩

structure Chain (k : BoardKind) (p : Plan s) (blocks : Array LinkBlock) (dest : Nat) : Prop where
  call : ∀ (j : Nat) t, p.timers[j]? = some t →
    ∃ args code,
      Site blocks (5+j) (resultCopy p.inputs.size j ++ moves 0 args) (.call (dest+j) (5+j+1)) ∧
      Site blocks (dest+j) code .retLnk ∧ Leaf k p t args code
  last : Site blocks (5+p.timers.size)
    (resultCopy p.inputs.size p.timers.size ++ [runningRsm]) (.barrierHold (6+p.timers.size))

variable {send : List Instr} {calls barrier libraryBlocks : Array LinkBlock}

private theorem headBlock {j : Nat} (le : j ≤ 5+calls.size) :
    (assembled p send calls barrier libraryBlocks)[j]? =
      ((prologue p.inputs.size send ++ calls).push
        ⟨resultCopy p.inputs.size calls.size ++ [runningRsm],.barrierHold (6+calls.size)⟩)[j]? := by
  have sz : (prologue p.inputs.size send).size = 5 := rfl
  unfold assembled
  dsimp only
  rw [Array.getElem?_append_left,Array.getElem?_append_left,Array.getElem?_push,
    ite_eq_right,Array.getElem?_append_left,Array.getElem?_append_left] <;>
    simp only [Array.size_append,Array.size_push,sz] <;> omega

theorem prologue_at {j : Nat} (lt : j < 5) :
    (assembled p send calls barrier libraryBlocks)[j]? = (prologue p.inputs.size send)[j]? := by
  have sz : (prologue p.inputs.size send).size = 5 := rfl
  rw [headBlock (by omega),Array.getElem?_push,ite_eq_right (by rw [Array.size_append,sz];omega),
    Array.getElem?_append_left (by omega)]

theorem timerChain {fs : Array (RTFunc k × List Reg)} {lib}
    (ar : p.timers.mapM (arithmetic k p) = .ok fs)
    (compiled : compileRTFunc (fs.map Prod.fst)
      (6+fs.size+barrier.size+p.blocks.size+1+p.service.size) slotBase (p.inputs.size+fs.size) = some lib)
    (made : fs.zipIdx.mapM (timerBlock lib p.inputs.size 5) = .ok calls)
    (binding : Binding s) :
    calls.size = p.timers.size ∧
      Chain k p (assembled p send calls barrier lib.blocks) (libBase p barrier) := by
  obtain ⟨size,_,entries⟩ := library ar compiled binding
  obtain ⟨count,rows⟩ := indexed made
  rw [Array.size_zipIdx] at count
  rw [size] at count entries
  have sz : (prologue p.inputs.size send).size = 5 := rfl
  refine ⟨count,?_,?_⟩
  · intro j t pos
    have lt := (Array.getElem?_eq_some_iff.mp pos).choose
    obtain ⟨f,args,code,sig,atFs,target,atCode,leaf⟩ := entries j t pos
    obtain ⟨block,hb,row⟩ := rows j ((f,args),j) (by simp [atFs])
    unfold timerBlock at row
    simp only [target] at row
    split at row <;> try contradiction
    cases row
    refine ⟨args,code,site_iff.mpr ?_,site_iff.mpr ?_,leaf⟩
    · rw [headBlock (by omega),Array.getElem?_push,ite_eq_right (by rw [Array.size_append,sz];omega),
        Array.getElem?_append_right (by rw [sz];omega),sz,Nat.add_sub_cancel_left]
      exact hb
    · unfold assembled
      dsimp only
      rw [Array.getElem?_append_right]
      all_goals simp only [Array.size_append,Array.size_push,relocate,Array.size_map,sz,count,libBase]
      · exact (congrArg (fun i : Nat => lib.blocks[i]?) (show _ = j by omega)).trans atCode
      · omega
  · rw [site_iff,headBlock (by omega),Array.getElem?_push,ite_eq_left (by rw [Array.size_append,sz,count]),count]


variable {r : Rig} {fab : SyncFabric r} {i : BoardId r}

structure Linked (fab : SyncFabric r) (i : BoardId r) (p : Plan s) (send : List Instr) (im : Image s)
    (barrier calls lib : Array LinkBlock) (tab : SymTab) : Prop where
  plan : im.plan = p
  release : Barrier.domain fab i .initial .wake = .ok barrier
  count : calls.size = p.timers.size
  chain : Chain r.boards[i].kind p (assembled p send calls barrier lib) (libBase p barrier)
  image : linkProgram (assembled p send calls barrier lib) = some (tab,im.words)
  start : tab.entryPc[6+p.timers.size+barrier.size]? = some im.start
  finish : tab.entryPc[6+p.timers.size+barrier.size+p.blocks.size]? = some im.finish
  ready : tab.entryPc[6+p.timers.size]? = some im.ready

private theorem pcAt {x : Option Nat} {v} (h : x.elim (.error "missing symbol" : Except String Nat)
    .ok = .ok v) : x = some v := by
  cases x <;> cases h
  rfl

theorem linked (ok : compileMember fab i p send = .ok im) (binding : Binding s) :
    ∃ barrier calls lib tab, Linked fab i p send im barrier calls lib tab := by
  obtain ⟨obj,ok,linked⟩ := Block.bind_ok ok
  unfold prepareMember at ok
  obtain ⟨barrier,hb,ok⟩ := Block.bind_ok ok
  obtain ⟨fs,ar,ok⟩ := Block.bind_ok ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i lib hc
  obtain ⟨calls,made,ok⟩ := Block.bind_ok ok
  cases ok
  have ok := linked
  unfold Relocatable.link at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i tab words placed
  obtain ⟨arms,_,ok⟩ := Block.bind_ok ok
  obtain ⟨start,hs,ok⟩ := Block.bind_ok ok
  obtain ⟨finish,hf,ok⟩ := Block.bind_ok ok
  obtain ⟨ready,hr,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  cases ok
  obtain ⟨count,chain⟩ := timerChain (send := send) ar hc made binding
  have length := (indexed ar).1
  refine ⟨barrier,calls,lib.blocks,tab,rfl,hb,count,chain,placed,?_,?_,?_⟩
  · rw [← length];exact pcAt hs
  · rw [← length];exact pcAt hf
  · rw [← length];exact pcAt hr



variable {image : Array Word} {dest : Nat}

private theorem calls_run (chain : Chain k p blocks dest)
    (ok : linkProgram blocks = some (sym,image)) (pc : sym.entryPc[5]? = some u.pc)
    (width : p.inputs.size+p.timers.size ≤ RTMQ.RegisterWindow.driverWidth)
    (entry : Caller u (p.payload b)) (j : Nat) (le : j ≤ p.timers.size) :
    ∃ v, Silent image u v ∧ Protected u v ∧ sym.entryPc[5+j]? = some v.pc ∧
      u.wallClock ≤ v.wallClock ∧ Pending v (p.payload b)
        ((p.timers.toList.take j).map (·.result b)) (resultCopy p.inputs.size j) := by
  induction j with
  | zero =>
    have h := Fetch.id (im := image) u entry.fresh
    exact ⟨u,⟨⟨_,h.run,h.observed⟩,entry.fresh⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      pc,Nat.le_refl _,.first entry⟩
  | succ j ih =>
    obtain ⟨a,first,keep,addr,step,pending⟩ := ih (by omega)
    have inside : j < p.timers.size := le
    obtain ⟨args,code,atBlock,callee,leaf⟩ := chain.call j _ (Array.getElem?_eq_getElem inside)
    have len : ((p.timers.toList.take j).map (·.result b)).length = j := by simp;omega
    have inp : (p.payload b).length = p.inputs.size := by simp [Plan.payload]
    obtain ⟨v,last,frame,back,clock,installed⟩ := Pending.invoke leaf ok addr (site_iff.mp atBlock) (site_iff.mp callee) pending
      (by rw [List.length_append,len,inp];omega)
    rw [len,inp] at installed
    rw [List.take_add_one,List.map_append,Array.getElem?_toList,Array.getElem?_eq_getElem inside]
    exact ⟨v,first.trans last,keep.trans frame,back,by omega,installed⟩


theorem placed_hold {idx target : Nat} {words : List Instr}
    (linked : linkProgram blocks = some (sym,image))
    (block : blocks[idx]? = some ⟨words,.barrierHold target⟩)
    (pc : sym.entryPc[idx]? = some atPc) :
    EncodedAt image atPc (words ++ [.nop .hold]) ∧
    sym.entryPc[target]? = some (atPc+words.length+1) ∧ atPc+words.length+1 < ichCapacity := by
  obtain ⟨pos⟩ := linkProgram_slice linked block
  have eq := pos.entry
  rw [pc] at eq
  cases eq
  obtain ⟨v,res,tail⟩ := Option.map_eq_some_iff.mp pos.resolved
  obtain ⟨_,adj,eq⟩ := Option.bind_eq_some_iff.mp res
  cases eq
  have h := pos.encoded
  rw [← tail] at h
  exact ⟨h,adjacent_sound adj⟩

theorem placed_timer {idx target : Nat} {r : Reg}
    (linked : linkProgram blocks = some (sym,image))
    (block : blocks[idx]? = some ⟨[],.preparedWait r target⟩)
    (pc : sym.entryPc[idx]? = some atPc) :
    EncodedAt image atPc [timerLoadReg r,timerHold] ∧
    sym.entryPc[target]? = some (atPc+2) ∧ atPc+2 < ichCapacity := by
  obtain ⟨pos⟩ := linkProgram_slice linked block
  have eq := pos.entry
  rw [pc] at eq
  cases eq
  obtain ⟨v,res,tail⟩ := Option.map_eq_some_iff.mp pos.resolved
  obtain ⟨_,adj,eq⟩ := Option.bind_eq_some_iff.mp res
  cases eq
  have h := pos.encoded
  rw [← tail] at h
  exact ⟨h,adjacent_sound adj⟩

theorem Linked.prepare {lib}
    (h : Linked fab i p send im barrier calls lib sym)
    (pc : sym.entryPc[5]? = some u.pc)
    (width : p.inputs.size+p.timers.size ≤ RTMQ.RegisterWindow.driverWidth)
    (start : Caller u (p.payload b)) :
    ∃ v, Silent im.words u v ∧ Prepared v (p.values b) ∧ v.pc = im.ready ∧
      readyValues v.toCoreState (p.inputs.size+p.timers.size) = some (p.values b) ∧
      u.wallClock+2 ≤ v.wallClock ∧ v.ext = u.ext ∧ v.cursor = u.cursor ∧
      v.tcsMem.getD 30 0 = u.tcsMem.getD 30 0 ∧ v.tcsReady.getD 30 0 = u.tcsReady.getD 30 0 ∧
      v.tcsReady.getD 1 0 = u.tcsReady.getD 1 0 := by
  obtain ⟨a,first,frame,addr,dt,old⟩ := calls_run h.chain h.image pc width start _ (Nat.le_refl _)
  obtain ⟨placed,dest,bound⟩ := placed_hold h.image (site_iff.mp h.chain.last) addr
  simp only [List.length_append,List.length_singleton,← Nat.add_assoc] at bound dest
  rw [h.ready] at dest
  have all : p.timers.toList.take p.timers.size = p.timers.toList := by simpa only [Array.length_toList] using (List.take_length (l := p.timers.toList))
  rw [all] at old
  obtain ⟨v,last,ready,retPc,clock,ext,cur,mem,raw,one⟩ := old.hold
    (by simpa [Plan.payload] using width) bound placed
  refine ⟨v,first.trans last,ready,retPc.trans (Option.some.inj dest).symm,?_,by omega,
    ext.trans frame.ext,cur.trans frame.cursor,mem.trans frame.link,raw.trans frame.ready,one.trans frame.one⟩
  have got := ready.slots.readback
  simp only [List.length_append,List.length_map,Plan.payload,Array.length_toList] at got
  exact got

end Pipeline.RTMQ.Onboard
