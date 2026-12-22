import Pipeline.RTMQ.Onboard.Stack
import Pipeline.RTMQ.Onboard.Chain

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Preparation Straight CoreDefs
variable {s : Schema} {k : BoardKind} {p : Plan s} {b : Binding s} {args : List Reg}
variable {B : Type} [BoardIO B] {u : State B}

open ImageReplay CommitLog Host.Coherent
variable [Logged B] [Observer B]
variable {im : Image s} {sym : SymTab} {blocks : Array LinkBlock}

variable {r : Rig} {fab : SyncFabric r} {i : BoardId r} {send : List Instr}
variable {barrier calls lib : Array LinkBlock}

theorem placed_next {image : Array Word} {idx target : Nat} {words : List Instr}
    (linked : linkProgram blocks = some (sym,image))
    (block : blocks[idx]? = some ⟨words,.fallthrough target⟩)
    (pc : sym.entryPc[idx]? = some atPc) :
    Window image atPc words ∧ sym.entryPc[target]? = some (atPc+words.length) ∧
      atPc+words.length < ichCapacity := by
  obtain ⟨pos⟩ := linkProgram_slice linked block
  have eq := pos.entry
  rw [pc] at eq
  cases eq
  obtain ⟨v,res,tail⟩ := Option.map_eq_some_iff.mp pos.resolved
  obtain ⟨_,adj,eq⟩ := Option.bind_eq_some_iff.mp res
  cases eq
  have h := pos.encoded
  rw [← tail] at h
  obtain ⟨dst,valid,adj⟩ := Option.bind_eq_some_iff.mp adj
  obtain ⟨d,entry,valid⟩ := Option.bind_eq_some_iff.mp valid
  obtain ⟨_,room,eq⟩ := Option.bind_eq_some_iff.mp valid
  cases eq
  have same : dst = pos.pc+words.length := by simpa [guard] using adj
  rw [← same]
  exact ⟨⟨by simpa using h,pos.bound,pos.independent⟩,entry,by simp [guard] at room;exact room.2⟩

private theorem enterClean (n : Nat) : NoPdm (enter n) := by
  intro i hi pre
  simp [enter,writeWord] at hi
  rcases hi with rfl|⟨_,_,rfl⟩|rfl|rfl|⟨_,rfl⟩|⟨_,_,rfl⟩|rfl <;> rfl

/-- External handoff after addressed deposits, before fetching the slot
CALL. No condition on the contents or deadlines of the destination slots. -/
structure Ingress (sym : SymTab) (u : State B) (payload : List Word) : Prop where
  pc : sym.entryPc[2]? = some u.pc
  quiet : Quiet u
  aligned : Fresh u
  link : linkReadable u
  clean : u.chiStaged = none
  bank : bankReady u.toCoreState 0
  data : Buffer u.toCoreState 32 payload u.wallClock
  ones : u.tcsReady.getD 1 0 ≤ u.wallClock
  upper : u.rsm.extractLsb' 20 12 = 0
  clear : u.pendingResume = false

theorem Linked.enterSlot (h : Linked fab i p send im barrier calls lib sym)
    (start : Ingress sym u (p.payload b)) (small : p.inputs.size ≤ liveLimit) :
    ∃ v, Silent im.words u v ∧ Caller v (p.payload b) ∧ sym.entryPc[5]? = some v.pc ∧
      u.wallClock+10 ≤ v.wallClock ∧ v.ext = u.ext ∧ v.cursor = u.cursor ∧
      sym.entryPc[3]? = some (u.pc+1) ∧ u.pc+1 < ichCapacity ∧
      Preparation.Cell v.toCoreState 30 (BitVec.ofNat 32 (u.pc+1)) v.wallClock ∧
      v.tcsReady.getD 1 0 ≤ v.wallClock := by
  have call : (assembled p send calls barrier lib)[2]? = some ⟨[] ++ moves 0 [],.call 4 3⟩ := by
    rw [prologue_at (by decide)];rfl
  have init : (assembled p send calls barrier lib)[4]? =
      some ⟨enter (p.payload b).length,.fallthrough 5⟩ := by
    rw [prologue_at (by decide),show (p.payload b).length = p.inputs.size by simp [Plan.payload]];rfl
  obtain ⟨target,fn,back,fit,_,_,atCall⟩ := linked_call h.image start.pc call
  have direct := placed_next h.image init fn
  obtain ⟨code,next,room⟩ := direct
  have ok : target.toNat < ichCapacity := by omega
  have jump := call_step u target start.quiet (by simp [highForPtr,start.clean]) ok
  have run := Silent.one start.aligned atCall start.quiet jump rfl rfl
  let a := jumpState u target.toNat
  have bank : bankReady a.toCoreState 0 :=
    ⟨start.bank.1,Nat.le_trans start.bank.2.1 (Nat.le_add_right ..),
      Nat.le_trans start.bank.2.2 (Nat.le_add_right ..)⟩
  have data : Buffer a.toCoreState 32 (p.payload b) a.wallClock :=
    fun j x hx => ⟨(start.data j x hx).1,Nat.le_trans (start.data j x hx).2 (Nat.le_add_right ..)⟩
  obtain ⟨v,steps,pc,clock,q,link,clean,live,ready,ext,cur,mask,pending,saved,one⟩ :=
    enter_run (by simpa [Plan.payload] using small) (jump_quiet start.quiet ok)
      room (jump_link start.link) bank data
  have fetch := Window.quiet (s := a) code steps pc run.fresh (congrArg CohExt.board ext) (enterClean _)
  have dt : u.wallClock+10 ≤ v.wallClock := by rw [clock];exact Nat.le_add_right ..
  refine ⟨v,run.trans ⟨⟨_,fetch.run,fetch.observed⟩,fetch.fresh⟩,⟨q,fetch.fresh,link,clean,live,ready,by rw [mask]; exact start.upper,
    pending.trans start.clear⟩,
    ?_,dt,ext,cur,back,fit,saved,?_⟩
  · rw [pc];exact next
  · rw [one];exact Nat.le_trans start.ones (Nat.le_trans (Nat.le_add_right ..) dt)


/-- From the slot CALL to the prepared hold. Readback is derived from
this shot's deposits, including when all old timer cells are arbitrary. -/
theorem Linked.prepared (h : Linked fab i p send im barrier calls lib sym)
    (start : Ingress sym u (p.payload b)) (small : p.inputs.size ≤ liveLimit)
    (width : p.inputs.size+p.timers.size ≤ RTMQ.RegisterWindow.driverWidth) :
    ∃ v, Silent im.words u v ∧ Prepared v (p.values b) ∧ v.pc = im.ready ∧
      readyValues v.toCoreState (p.inputs.size+p.timers.size) = some (p.values b) ∧
      u.wallClock+12 ≤ v.wallClock ∧ v.ext = u.ext ∧ v.cursor = u.cursor ∧
      sym.entryPc[3]? = some (u.pc+1) ∧ u.pc+1 < ichCapacity ∧
      Preparation.Cell v.toCoreState 30 (BitVec.ofNat 32 (u.pc+1)) v.wallClock ∧
      v.tcsReady.getD 1 0 ≤ v.wallClock := by
  obtain ⟨a,call,q,pc,t0,x,c,back,fit,saved,one⟩ := h.enterSlot start small
  obtain ⟨v,run,ready,hpc,read,t1,ext,cur,addr,raw,stable⟩ := h.prepare pc width q
  refine ⟨v,call.trans run,ready,hpc,read,by omega,ext.trans x,cur.trans c,back,fit,
    ⟨addr.trans saved.1,?_⟩,?_⟩
  · rw [raw];exact Nat.le_trans saved.2 (by omega)
  · rw [stable];omega

variable {xs : List Word}
def loaded (xs : List Word) (n : Nat) (old : Vector Word n := .replicate n 0) : Vector Word n :=
  Vector.ofFn fun i => if i.val < 32 then (if i.val = 1 then -1 else 0)
    else xs[i.val-32]?.getD old[i]

theorem loaded_cell {i n : Nat} {old : Vector Word n} {v : Word} (get : xs[i]? = some v) (lt : 32+i < n) :
    (loaded xs n old).getD (32+i) 0 = v := by
  simp [loaded,Vector.getD,lt,get,show ¬32+i < 32 by omega]

def supplied (pc : Nat) (xs : List Word) (x : B) (tick : Nat) (old : Vector Word 4096 := .replicate 4096 0) : State B :=
  {pc,wallClock := tick,fetchAt := tick,ext.board := x,tcsMem := loaded xs 4096 old}

/-- Stale slot values are admissible. Only the current payload is deposited
in the low input bank, leaving every previous slot word intact. -/
theorem loaded_slot (old : Vector Word 4096) (small : xs.length ≤ liveLimit)
    (j : Fin 4096) (far : slotBase ≤ j.val) :
    (loaded xs 4096 old)[j] = old[j] := by
  change 192 ≤ j.val at far
  change xs.length ≤ 26 at small
  simp [loaded,show ¬j.val < 32 by omega,List.getElem?_eq_none (show xs.length ≤ j.val-32 by omega)]

private theorem blank (n i : Nat) :
    (Vector.replicate n (0 : Nat)).getD i 0 = 0 := by
  simp [Vector.getD,Array.getElem?_replicate]
  split <;> rfl

omit [Observer B] in
theorem supplied_ingress {pc : Nat} (loc : sym.entryPc[2]? = some pc)
    (cap : pc < ichCapacity) (xs : List Word) (small : xs.length ≤ liveLimit)
    (x : B) (clear : Logged.log x = []) (tick : Nat) (old : Vector Word 4096 := .replicate 4096 0) :
    Ingress sym (supplied pc xs x tick old) xs := by
  change xs.length ≤ 26 at small
  refine ⟨loc,⟨⟨rfl,rfl,rfl,cap⟩,rfl⟩,?_,?_,rfl,
    ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩,?_,by change (Vector.replicate 4096 0).getD 1 0 ≤ tick;rw [blank];omega,by change (0#32).extractLsb' 20 12 = 0;decide,rfl⟩
  · change ImageReplay.Earlier (Logged.log x) tick; rw [clear]; simp [ImageReplay.Earlier]
  · unfold linkReadable
    simp only [supplied,blank,Nat.max_self,Nat.zero_le]
  · intro n v hn
    have lt := (List.getElem?_eq_some_iff.mp hn).choose
    unfold Preparation.Cell
    simp only [supplied,blank,Nat.zero_le,and_true]
    exact loaded_cell hn (by omega)

end Pipeline.RTMQ.Onboard
