import Conversion.CatSeqToRTMQ.Observation.Master
import Pipeline.RTMQ.Interface

namespace CatSeq.Experiment
open Source RTMQ.IR RTMQ.Spec RTMQ.Lowering IslandScheduler
variable {r : Rig}

/-- The first detached object profile covers one rigid Master island.
External block IDs immediately follow the client and index the ABI table.
Every CALL retains its own continuation block. -/
structure Object (r : Rig) where
  private mk ::
  board : BoardId r
  client : Array LinkBlock
  imports : Array (MasterPulse r)
  hasImports : imports.isEmpty = false

/-- IC1 binds only closed Master symbols. A private provider, a register
transfer and a symbolic width have incompatible entry conventions. -/
def publicCall : ProgramM.PointEvent r → Except String (Option (MasterPulse r))
  | .external (.invoke q site) .. => do
    let .external p ← Transport.selectFixed .detached q site
    return some p
  | .widthCall profile domain width gap => do
    nomatch ← Transport.selectWidth .detached profile domain width gap
  | .external (.compound _) .. => .error "RF compound requires an RWG board"
  | .device .. | .stamp _ => .ok none
  | _ => .error "unsupported detached operation"

/-- First lexical use fixes the relocation index, even when the left
branch of a fork executes later. The occurrence tree still contains every
use. Only the public symbol table is deduplicated. -/
private def intern (board : BoardId r) (acc : Array (MasterPulse r)) (p : MasterPulse r) :
    Except String (Array (MasterPulse r)) := do
  unless p.board == board do throw "incompatible external signature"
  if acc.contains p then return acc
  unless (← MasterPulse.decode r p.record) == p do throw "incompatible external signature"
  if acc.any p.sameSpecialization then throw "conflicting external references"
  return acc.push p

private def bindRows (board : BoardId r) (acc : Array (MasterPulse r)) :
    List (ProgramM.PointEvent r × α) → Except String (Array (MasterPulse r))
  | [] => .ok acc
  | (e,_)::rows => do
    match ← publicCall e with
    | none => bindRows board acc rows
    | some p => bindRows board (← intern board acc p) rows

/-- The source view keeps repeated external occurrences and rejects a
private callee anywhere in the client, including in a parallel sibling. -/
def References (rows : List (ProgramM.PointEvent r × α)) (table : Array (MasterPulse r)) :=
  (∀ row ∈ rows, ∃ ref, publicCall row.1 = .ok ref) ∧
  ∀ p, p ∈ table ↔ ∃ row ∈ rows, publicCall row.1 = .ok (some p)

/-- Every relocation slot has the declared owner and a canonical validated
record. No two slots, even with different costs, alias one specialization. -/
structure Catalog (board : BoardId r) (table : Array (MasterPulse r)) : Prop where
  decoded : ∀ p ∈ table, p.board = board ∧ MasterPulse.decode r p.record = .ok p
  distinct : table.toList.Pairwise fun p q => ¬ q.sameSpecialization p

private theorem intern_catalog {acc out : Array (MasterPulse r)} {p : MasterPulse r}
    (ok : intern board acc p = .ok out) (prior : Catalog board acc) :
    Catalog board out := by
  simp only [intern,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' first | contradiction | split at ok
  · cases ok; exact prior
  cases ok
  rename_i owner _ v decoded same clean
  refine ⟨fun q mem => ?_,?_⟩
  · rcases Array.mem_push.mp mem with old | rfl
    · exact prior.decoded q old
    simp_all
  · rw [Array.toList_push, List.pairwise_append]
    refine ⟨prior.distinct,by simp,?_⟩
    intro q mem x hx
    have := List.mem_singleton.mp hx; subst x
    obtain ⟨i,hi,rfl⟩ := Array.getElem_of_mem (by simpa using mem : q ∈ acc)
    exact Array.any_eq_false.mp (by simpa using clean : acc.any p.sameSpecialization = false) i hi

private theorem catalog_rows {acc out : Array (MasterPulse r)}
    {rows : List (ProgramM.PointEvent r × α)} (ok : bindRows board acc rows = .ok out)
    (init : Catalog board acc) : Catalog board out := by
  induction rows generalizing acc with
  | nil => simp [bindRows] at ok; exact ok ▸ init
  | cons row rows ih =>
    obtain ⟨e,t⟩ := row
    rw [bindRows] at ok
    obtain ⟨ref,_,rest⟩ := Block.bind_ok ok
    cases ref with
    | none => exact ih rest init
    | some =>
      obtain ⟨_,added,rest⟩ := Block.bind_ok rest
      exact ih rest (intern_catalog added init)

private theorem intern_mem {acc out : Array (MasterPulse r)} {p : MasterPulse r}
    (ok : intern board acc p = .ok out) (q : MasterPulse r) :
    q ∈ out ↔ q ∈ acc ∨ p = q := by
  simp only [intern,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' first | contradiction | split at ok
  · cases ok
    have present : p ∈ acc := by simpa using (by assumption : acc.contains p = true)
    exact ⟨Or.inl,fun h => h.elim id (fun eq => eq ▸ present)⟩
  · cases ok
    simp [eq_comm]

private theorem bound_rows {acc out : Array (MasterPulse r)}
    {rows : List (ProgramM.PointEvent r × α)}
    (ok : bindRows board acc rows = .ok out) :
    (∀ row ∈ rows, ∃ ref, publicCall row.1 = .ok ref) ∧
    ∀ p, p ∈ out ↔ p ∈ acc ∨ ∃ row ∈ rows, publicCall row.1 = .ok (some p) := by
  induction rows generalizing acc with
  | nil => simp [bindRows] at ok; subst out; simp
  | cons row rows ih =>
    obtain ⟨e,t⟩ := row
    rw [bindRows] at ok
    obtain ⟨ref, admitted, rest⟩ := Block.bind_ok ok
    cases ref with
    | none =>
      obtain ⟨tail, found⟩ := ih rest
      simp [admitted,found]
      exact fun a b => tail (a,b)
    | some q =>
      obtain ⟨next, added, rest⟩ := Block.bind_ok rest
      obtain ⟨tail, found⟩ := ih rest
      simp [admitted,found,intern_mem added, or_assoc]
      exact fun a b => tail (a,b)

/-- Read exactly the clock rows which will be issued. No source evaluator
or function installation is needed to recover an external relocation. -/
def importsFor {body : UserBlock r (arguments [])} (segment : ControlIR.Timed body)
    (board : BoardId r) := bindRows board #[] segment.clock.events

/-- A slot is allocated exactly at first use. The equality can be reduced
without executing the string decoder once the table is admitted. -/
theorem importsFor_slots {body : UserBlock r (arguments [])} {segment : ControlIR.Timed body}
    {table} (ok : importsFor segment board = .ok table) :
    table = segment.clock.events.foldl (fun acc row =>
      match publicCall row.1 with
      | .ok (some p) => if acc.contains p then acc else acc.push p
      | _ => acc) #[] := by
  unfold importsFor at ok
  suffices ∀ (rows : List (ProgramM.PointEvent r × Template.Time Template.Schema.empty)) (acc : Array (MasterPulse r)), bindRows board acc rows = .ok table →
      table = rows.foldl (fun acc row =>
        match publicCall row.1 with
        | .ok (some p) => if acc.contains p then acc else acc.push p
        | _ => acc) acc by exact this _ _ ok
  intro rows
  induction rows with
  | nil => intro acc h; exact (Except.ok.inj h).symm
  | cons row rows ih =>
    intro acc h
    obtain ⟨e,t⟩ := row
    rw [bindRows] at h
    obtain ⟨ref,found,h⟩ := Block.bind_ok h
    rw [List.foldl_cons]
    simp only [found]
    cases ref with
    | none => exact ih _ h
    | some p =>
      obtain ⟨next,added,tail⟩ := Block.bind_ok h
      have edge : next = if acc.contains p then acc else acc.push p := by
        simp only [intern,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at added
        repeat' first | contradiction | split at added
        all_goals cases added;split <;> first | rfl | contradiction
      subst next
      exact ih _ tail

theorem importsFor_exact {body : UserBlock r (arguments [])} {segment : ControlIR.Timed body}
    {table} (ok : importsFor segment board = .ok table) (b : Template.Binding Template.Schema.empty) :
    References (body.reference b 0 0).events table := by
  rw [← segment.observations b]
  obtain ⟨admit,all⟩ := bound_rows ok
  refine ⟨fun row mem => ?_,fun p => ?_⟩
  · obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    exact admit x h
  · rw [all p]
    simp only [Array.not_mem_empty,false_or]
    constructor
    · rintro ⟨row,h,hp⟩
      exact ⟨_,List.mem_map_of_mem h,hp⟩
    · rintro ⟨row,h,hp⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact ⟨x,hx,hp⟩

def compile (program : ProgramM r Unit) (board : BoardId r) : Except String (Object r) := do
  let (_,region) ← program.planned
  let segment ← ControlIR.timed region "expected one rigid island"
  let imports ← importsFor segment board
  if present : imports.isEmpty then throw "no imported CALL"
  else
    let catalog ← imports.mapM CompileM.LocalService.importPulse
    let action : CompileM r Unit := do
      ProgramM.rigid segment
      CompileM.flushIsland
    let result ← action.run {
      imports := imports.toList
      services := fun i id => if i == board then catalog[id]? else none}
    let [.island m] := result.2.nodes | throw "expected one rigid island"
    unless (List.finRange r.boards.size).all (fun i => i == board || (m.sites i).isEmpty) do
      throw "foreign board in single-board program"
    let (_,segments,_) ← (scheduleAgainst .loopFixed3Word m board fun first =>
      some ((),fun id => catalog[id]?.map fun c => (first+id,c.signature))).mapError (diagnose m board)
    let blocks := segments.zipIdx.map fun (seg,id) => seg.block id 0
    return ⟨board, (blocks ++ [LinkBlock.mk [] .haltHold]).toArray, imports, Bool.eq_false_iff.mpr present⟩

/-- A successful client issues exactly the timed source used for binding.
Both its initial environment and the scheduling signatures come entirely
from public records. Private providers first enter at relocation. -/
theorem compiled {program : ProgramM r Unit} {board : BoardId r} {o : Object r}
    (ok : compile program board = .ok o) :
    o.board = board ∧ Catalog board o.imports ∧ ∃ region, program.planned = .ok ((),region) ∧
      (∀ b, References (region.reference b 0 0).events o.imports) ∧
      ∃ (t : ControlIR.Timed region), ∃ catalog state m, ∃ segments : List (Segment .loopFixed3Word pointDomain.span),
        importsFor t board = .ok o.imports ∧
        o.imports.mapM CompileM.LocalService.importPulse = .ok catalog ∧
        (let start : SeqState r := {
          imports := o.imports.toList
          services := fun i id => if i == board then catalog[id]? else none}
         ProgramM.rigid t start = .ok ((),state) ∧ ProgramM.IndexedEpoch region start state) ∧
        (∃ s, CompileM.flushIsland state = .ok ((),s) ∧ s.nodes = [.island m]) ∧
        (∀ i, i ≠ board → m.sites i = []) ∧
        (∃ x y, scheduleAgainst .loopFixed3Word m board (fun first =>
          some ((),fun id => catalog[id]?.map fun c => (first+id,c.signature))) = .ok (x,segments,y)) ∧
        o.client = (segments.zipIdx.map (fun item => item.1.block item.2 0) ++
          [LinkBlock.mk [] .haltHold]).toArray := by
  unfold compile at ok
  obtain ⟨⟨_,region⟩,run,ok⟩ := Block.bind_ok ok
  obtain ⟨t,_,ok⟩ := Block.bind_ok ok
  obtain ⟨imports,table,ok⟩ := Block.bind_ok ok
  dsimp only at ok
  split at ok
  · contradiction
  obtain ⟨catalog,services,ok⟩ := Block.bind_ok ok
  obtain ⟨⟨_,s⟩,action,ok⟩ := Block.bind_ok ok
  simp only [StateT.run,bind,StateT.bind] at action
  obtain ⟨⟨_,state⟩,exec,flush⟩ := Block.bind_ok action
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i m nodes
  split at ok <;> try contradiction
  rename_i isolated
  obtain ⟨⟨x,segments,y⟩,scheduled,ok⟩ := Block.bind_ok ok
  cases ok
  refine ⟨rfl,catalog_rows table ⟨by simp,by simp⟩,region,run,importsFor_exact table,t,catalog,state,m,segments,table,services,
    ⟨exec,(ProgramM.rigid_sound exec).2⟩,⟨s,flush,nodes⟩,?_,⟨x,y,?_⟩,rfl⟩
  · intro i ne
    simp at isolated
    exact (isolated i).resolve_left ne
  simp only [Except.mapError] at scheduled
  split at scheduled <;> try contradiction
  cases scheduled
  assumption

structure Binding (r : Rig) where
  pc : Nat
  provider : MasterPulse.Provider r

def Binding.words (b : Binding r) : Array Word :=
  let body := b.provider.body
  (body.prefixWords ++ [body.retWord]).toArray.map encode

namespace Placement

variable {bs : List (Binding r)}

def resolve (bs : List (Binding r)) : List (MasterPulse r) → Option (List Nat)
  | [] => some []
  | p::ps => do
    let [b] := bs.filter (fun b => b.provider.abi == p) | none
    return b.pc :: (← resolve bs ps)

theorem selected {ps addrs} (h : resolve bs ps = some addrs) {j : Nat} {p : MasterPulse r}
    (imp : ps[j]? = some p) :
    ∃ b ∈ bs, b.provider.abi = p ∧ addrs[j]? = some b.pc := by
  induction ps generalizing addrs j with
  | nil => simp at imp
  | cons a ps ih =>
    rw [resolve] at h
    cases he : bs.filter (fun b => b.provider.abi == a) with
    | nil => simp [he] at h
    | cons b tail =>
      cases tail with
      | cons => simp [he] at h
      | nil =>
        simp only [he] at h
        obtain ⟨rest,q,h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        cases j with
        | succ j => exact ih q imp
        | zero =>
          simp at imp
          subst a
          have mem := List.mem_filter.mp (show b ∈ bs.filter (fun b => b.provider.abi == p) by rw [he];simp)
          exact ⟨b,mem.1,eq_of_beq mem.2,rfl⟩

def place (offset : Nat) (sofar : Array Word) : List (Binding r) → Option (Array Word)
  | [] => some sofar
  | b::bs => do
    guard (offset+sofar.size ≤ b.pc && b.pc + b.words.size ≤ ichCapacity)
    place offset (sofar ++ Array.replicate (b.pc-(offset+sofar.size)) (encode (.nop .next)) ++ b.words) bs

theorem placed {offset : Nat} {sofar rest : Array Word} (h : place offset sofar bs = some rest)
    (prefixWords : Array Word) (size : prefixWords.size = offset) :
    (∀ i < sofar.size, rest[i]? = sofar[i]?) ∧
    ∀ b ∈ bs, b.provider.abi.Installed (prefixWords ++ rest) b.pc := by
  induction bs generalizing sofar with
  | nil => cases h; simp
  | cons b bs ih =>
    rw [place] at h
    obtain ⟨_,guarded,h⟩ := Option.bind_eq_some_iff.mp h
    have legal : offset+sofar.size ≤ b.pc ∧ b.pc + b.words.size ≤ ichCapacity := by
      simpa [guard] using guarded
    let padded := sofar ++ Array.replicate (b.pc-(offset+sofar.size)) (encode (.nop .next))
    have pad : offset+padded.size = b.pc := by simp [padded];omega
    obtain ⟨keep,others⟩ := ih (sofar := padded ++ b.words) h
    constructor
    · intro i hi
      have hp : i < padded.size := by simp [padded];omega
      rw [keep i (by simp;omega),Array.getElem?_append_left hp]
      exact Array.getElem?_append_left hi
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · apply a.provider.refines
        · have bound := legal.2
          simp [Binding.words,IsoBody.prefixWords,a.provider.leaf] at bound
          omega
        intro j hj
        have word : j < a.words.size := by simpa [Binding.words] using hj
        rw [Array.getElem?_append_right (by omega),size,
          show a.pc+j-offset = padded.size+j by omega,keep _ (by simp;omega),
          Array.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
        simp only [Binding.words,Array.getElem?_map,List.getElem?_toArray,List.getElem?_eq_getElem hj,Option.map_some]
      · exact others _ tail

theorem length (pc : Nat) (blocks : List LinkBlock) : (layout pc blocks).1.length = blocks.length := by
  induction blocks generalizing pc <;> simp_all [layout]

end Placement

/-- Resolve against installed PCs without calling a compiler or scheduler.
Construct the offline image with the client at zero and disjoint provider
regions. The installed byte comparison is a separate admission step. -/
def Object.link (o : Object r) (bindings : List (Binding r)) (entryStk callerWidth : Nat := 0) :
    Except String (Array Word) := do
  unless entryStk + 32 + callerWidth ≤ tcsCapacity do throw "caller exceeds stack"
  unless bindings.length == o.imports.size do throw "wrong number of bindings"
  let base := buildSymTab o.client
  let some addresses := Placement.resolve bindings o.imports.toList
    | throw "unresolved or incompatible symbol"
  let some rest := Placement.place base.totalWords #[] (bindings.mergeSort (fun a b => a.pc ≤ b.pc))
    | throw "overlap or address overflow"
  let sym := SymTab.mk (base.entryPc ++ addresses.toArray) (base.totalWords+rest.size)
  let some words := linkerEmit sym 0 o.client.toList | throw "invalid relocation"
  return words.toArray ++ rest

variable {o : Object r} {bindings : List (Binding r)} {im : Array Word}
  {entryStk callerWidth j k ret : Nat} {body : List Instr} {p : MasterPulse r}

def Object.site (o : Object r) (j bodyLen : Nat) :=
  ((buildSymTab o.client).entryPc[j]?.map (·+bodyLen))

private theorem emitted (link : o.link bindings entryStk callerWidth = .ok im) :
    ∃ addresses rest words,
      Placement.resolve bindings o.imports.toList = some addresses ∧
      Placement.place (buildSymTab o.client).totalWords #[]
        (bindings.mergeSort (fun a b => a.pc ≤ b.pc)) = some rest ∧
      linkerEmit ⟨(buildSymTab o.client).entryPc ++ addresses.toArray,
        (buildSymTab o.client).totalWords + rest.size⟩ 0 o.client.toList = some words ∧
      im = words.toArray ++ rest := by
  unfold Object.link at link
  simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at link
  repeat' first | contradiction | split at link
  rename_i _ addresses resolve _ rest place _ words emit
  cases link
  exact ⟨_,_,_,resolve,place,emit,rfl⟩

open Observation in
/-- Static layout of a closed pulse client. Each row consumes one occurrence
and one actual relocation. The last gap runs up to the terminal hold. -/
inductive Placed (o : Object r) (epoch finish : Nat) :
    Nat → Nat → List (ProgramM.PointEvent r × Duration) → List PinWrite → Prop where
  | done {j wall : Nat} (gap : Nat) (fit : gap ≤ 2^32)
      (block : o.client[j]? = some ⟨Gap.emit .fixed gap,.fallthrough (j+1)⟩)
      (last : o.client[j+1]? = some ⟨[],.haltHold⟩)
      (size : o.client.size = j+2) (time : wall + gap = finish) :
      Placed o epoch finish j wall [] []
  | call {j wall : Nat} {e : ProgramM.PointEvent r} {t : Duration} {rest edits : List _} (p : MasterPulse r) (k gap : Nat)
      (ref : publicCall e = .ok (some p)) (slot : o.imports[k]? = some p)
      (fit : gap ≤ 2^32)
      (block : o.client[j]? = some ⟨Gap.emit .fixed gap,.call (o.client.size+k) (j+1)⟩)
      (back : j+1 < o.client.size)
      (issue : (↑(wall+gap) : Int) + p.origin = epoch + t.cycles)
      (tail : Placed o epoch finish (j+1) (wall+gap+p.completion) rest edits) :
      Placed o epoch finish j wall ((e,t)::rest)
        (let tick := (issueTick epoch t 0 (r.boards[p.board].issueDelay p.pin.val)).toNat
         ⟨tick,p.pin,true⟩ :: ⟨tick+p.width,p.pin,false⟩ :: edits)

/-- Every imported occurrence, including a repeat in either fork arm,
has a certified implementation in the actual linked image. No premise
about a particular relocation block or a provider source is required. -/
theorem installed_occurrence {program : ProgramM r Unit} {board : BoardId r}
    {region : UserBlock r (arguments [])} {row}
    (ok : compile program board = .ok o) (src : program.planned = .ok ((),region))
    (b : Template.Binding Template.Schema.empty)
    (occurs : row ∈ (region.reference b 0 0).events) (ref : publicCall row.1 = .ok (some p))
    (link : o.link bindings entryStk callerWidth = .ok im) :
    p.board = board ∧ MasterPulse.decode r p.record = .ok p ∧
    ∃ k pc : Nat, o.imports[k]? = some p ∧ p.Installed im pc := by
  obtain ⟨_,catalog,x,planned,refs,_⟩ := compiled ok
  have eq := (Except.ok.inj (planned.symm.trans src))
  cases eq
  have mem := ((refs b).2 p).mpr ⟨row,occurs,ref⟩
  obtain ⟨owner,record⟩ := catalog.decoded _ mem
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp (show p ∈ o.imports.toList by simpa)
  obtain ⟨_,_,words,resolved,place,emit,rfl⟩ := emitted link
  obtain ⟨binding,present,same,_⟩ := Placement.selected resolved hk
  have size : words.toArray.size = (buildSymTab o.client).totalWords := by
    simpa [buildSymTab] using linkerEmit_length _ _ _ _ emit
  refine ⟨owner,record,k,binding.pc,by simpa using hk,?_⟩
  rw [← same]
  exact (Placement.placed place _ size).2 binding ((List.mergeSort_perm _ _).mem_iff.mpr present)

theorem Object.boundCall
    (link : o.link bindings entryStk callerWidth = .ok im)
    (block : o.client[j]? = some ⟨body,.call (o.client.size+k) ret⟩)
    (localRet : ret < o.client.size)
    (imported : o.imports[k]? = some p) :
    ∃ atPc pc, o.site j body.length = some atPc ∧
      (buildSymTab o.client).entryPc[ret]? = some (atPc+1) ∧
      atPc+1 < ichCapacity ∧ im[atPc]? = some (encode (.clo ptrAddr (BitVec.ofNat 20 pc) .pause)) ∧ p.Installed im pc := by
  obtain ⟨addresses,rest,words,resolve,place,emit,rfl⟩ := emitted link
  obtain ⟨b,hb,abi,slot⟩ := Placement.selected resolve (j := k) (p := p) (by simpa using imported)
  have card : (buildSymTab o.client).entryPc.size = o.client.size := by
    simp [buildSymTab,Placement.length]
  obtain ⟨pc,tail,start,resolved,_,bound,code⟩ := linkerEmit_at _ _ _ _ emit j
    ⟨body,.call (o.client.size+k) ret⟩ (by simpa using block)
  obtain ⟨addr,target,back,room,rfl⟩ := resolve_call resolved
  have same : b.pc = addr.toNat := by
    simp only [Array.getElem?_append_right (by omega : (buildSymTab o.client).entryPc.size ≤ o.client.size+k),
      card,Nat.add_sub_cancel_left,List.getElem?_toArray,slot,Option.some.injEq] at target
    exact target
  rw [Nat.zero_add] at room
  refine ⟨pc+body.length,b.pc,?_,?_,room,?_,?_⟩
  · simp [site,buildSymTab,start]
  · rw [Array.getElem?_append_left (by omega)] at back
    simpa using back
  · change pc+(body.length+1) ≤ words.length at bound
    change words.extract pc (pc+(body.length+1)) = (body ++ [_]).map encode at code
    have last := congrArg (fun l : List Word => l[body.length]?) code
    rw [same,BitVec.ofNat_toNat,Array.getElem?_append_left (by simp;omega)]
    simpa [List.extract,List.getElem?_take,List.getElem?_drop,List.getElem?_append_right] using last
  · have size : words.toArray.size = (buildSymTab o.client).totalWords := by
      simpa [buildSymTab] using linkerEmit_length _ _ _ _ emit
    rw [← abi]
    exact (Placement.placed place _ size).2 b ((List.mergeSort_perm _ _).mem_iff.mpr hb)

theorem Object.boundHalt {pos : Nat}
    (link : o.link bindings entryStk callerWidth = .ok im)
    (block : o.client[j]? = some ⟨body,.fallthrough (j+1)⟩)
    (last : o.client[j+1]? = some ⟨[],.haltHold⟩)
    (start : (buildSymTab o.client).entryPc[j]? = some pos) :
    pos + body.length < ichCapacity ∧ im[pos+body.length]? = some (encode (.nop .hold)) := by
  obtain ⟨_,_,words,_,_,emit,rfl⟩ := emitted link
  obtain ⟨pc,_,entry,term,_⟩ := linkerEmit_at _ _ _ _ emit j
    ⟨body,.fallthrough (j+1)⟩ (by simpa using block)
  have eq : pos = pc := by simpa [buildSymTab,entry] using start.symm
  subst pos
  obtain ⟨v,h,_⟩ := Option.map_eq_some_iff.mp term
  rw [resolveSized] at h
  obtain ⟨_,adj,_⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨target,room⟩ := adjacent_sound adj
  obtain ⟨off,tail,final,halt,_,bound,code⟩ := linkerEmit_at _ _ _ _ emit (j+1)
    ⟨[],.haltHold⟩ (by simpa using last)
  have card : (buildSymTab o.client).entryPc.size = o.client.size := by
    simp [buildSymTab,Placement.length]
  have localId := (Array.getElem?_eq_some_iff.mp last).choose
  rw [Array.getElem?_append_left (by omega)] at target
  have aligned : off = pc+body.length := by simpa [buildSymTab,final] using target
  have stop : tail = [.nop .hold] := (Option.some.inj halt).symm
  subst tail
  change off+1 ≤ words.length at bound
  change words.extract off (off+1) = [encode (.nop .hold)] at code
  rw [Nat.zero_add] at room
  refine ⟨room,?_⟩
  rw [← aligned,Array.getElem?_append_left (by simp;omega)]
  have only := congrArg (fun xs : List Word => xs[0]?) code
  simpa [List.extract,List.getElem?_take,List.getElem?_drop] using only

/-- Any straight client proof at a resolved block entry executes on the
linked bytes, including the continuation immediately after a service. -/
theorem Object.fetchBlock {term : RelocTerm} {u v : Master.State}
    (link : o.link bindings entryStk callerWidth = .ok im)
    (block : o.client[j]? = some ⟨body,term⟩)
    (atPc : (buildSymTab o.client).entryPc[j]? = some u.pc)
    (room : u.pc + body.length ≤ ichCapacity)
    (run : runBody u body = some v) : runImage im body.length u = some v := by
  obtain ⟨_,rest,words,_,_,emit,rfl⟩ := emitted link
  obtain ⟨pc,tail,start,_,ok,bound,code⟩ := linkerEmit_at _ _ _ _ emit j ⟨body,term⟩
    (by simpa using block)
  have eq : u.pc = pc := by simpa [buildSymTab,start] using atPc.symm
  refine runBody_fetch _ _ _ _ ?_ (List.all_eq_true.mp ok) room run
  intro i hi
  rw [eq]
  change pc+(body.length+term.wordCount) ≤ words.length at bound
  change words.extract pc (pc+(_+_)) = (body ++ tail).map encode at code
  have selected := congrArg (fun xs : List Word => xs[i]?) code
  simp only [List.getElem?_map,List.getElem?_append_left hi,List.getElem?_eq_getElem hi,Option.map_some] at selected
  rw [Array.getElem?_append_left (by simp;omega)]
  simpa [List.extract,List.getElem?_take,List.getElem?_drop,show i < body.length+term.wordCount by omega] using selected

/-- Already-compiled client and real symbol relocations, with independent
choices of provider implementation and entry address. -/
theorem Object.substitute {other : List (Binding r)} {image : Array Word} {s : Master.State}
    (left : o.link bindings entryStk callerWidth = .ok im)
    (right : o.link other entryStk callerWidth = .ok image)
    (block : o.client[j]? = some ⟨body,.call (o.client.size+k) ret⟩)
    (localRet : ret < o.client.size) (imported : o.imports[k]? = some p)
    (site : o.site j body.length = some s.pc) (legal : p.acceptsEntry s callerWidth) :
    ∃ u v, Call.Return im s u p.timing.completion ∧ Call.Return image s v p.timing.completion ∧
      u.ext.board = v.ext.board ∧ u.wallClock = v.wallClock ∧ u.pc = v.pc ∧
      u.stk = v.stk ∧ kernelValues u = kernelValues v ∧
      (buildSymTab o.client).entryPc[ret]? = some u.pc := by
  obtain ⟨a,_,sa,back,_,x,hx⟩ := Object.boundCall left block localRet imported
  obtain ⟨b,_,sb,_,_,y,hy⟩ := Object.boundCall right block localRet imported
  have ha : a = s.pc := Option.some.inj (sa.symm.trans site)
  have hb : b = s.pc := Option.some.inj (sb.symm.trans site)
  subst a b
  obtain ⟨u,v,ru,rv,obs,time,pc,stack,values⟩ := p.substitute hx hy legal x y
  exact ⟨u,v,ru,rv,obs,time,pc,stack,values,by rw [ru.resume];exact back⟩

/-- A client continuation may quantify over the contract alone. Its
execution starts at the actual symbol in this image. -/
theorem Object.continueCall {after : LinkBlock} {s : Master.State} {post : Master.State → Prop}
    (link : o.link bindings entryStk callerWidth = .ok im)
    (block : o.client[j]? = some ⟨body,.call (o.client.size+k) ret⟩)
    (next : o.client[ret]? = some after) (imported : o.imports[k]? = some p)
    (site : o.site j body.length = some s.pc) (legal : p.acceptsEntry s callerWidth)
    (cont : ∀ v, Call.Return im s v p.timing.completion → v.ext.board = p.resultBoard s →
      v.pc + after.body.length ≤ ichCapacity ∧ ∃ w, runBody v after.body = some w ∧ post w) :
    ∃ n w, runImage im n s = some w ∧ post w := by
  obtain ⟨atPc,_,start,back,_,word,h⟩ :=
    Object.boundCall link block (Array.getElem?_eq_some_iff.mp next).choose imported
  have eq := Option.some.inj (start.symm.trans site)
  subst atPc
  obtain ⟨v,ret,out⟩ := h.run _ _ legal word
  obtain ⟨room,w,run,holds⟩ := cont v ret out
  obtain ⟨n,fetch⟩ := ret.fetched
  have pos := ret.resume.symm ▸ back
  have afterFetch := Object.fetchBlock link (body := after.body) (term := after.term)
    next pos room run
  exact ⟨n+after.body.length,w,by rw [runImage_add,fetch];exact afterFetch,holds⟩

/-- Identity of the detached client, including its relocations and imports.
The entry PCs and provider implementations are deliberately absent. -/
def Object.digest (o : Object r) : Except String String := do
  let mut data : Array Word := #[]
  for b in o.client do
    let term ← match b.term with
      | .fallthrough next => pure [0,next]
      | .call sym ret => pure [1,sym,ret]
      | .haltHold => pure [2]
      | _ => throw "unexpected detached terminator"
    data := data.push (BitVec.ofNat 32 b.body.length) ++ b.body.toArray.map encode ++
      term.toArray.map (BitVec.ofNat 32)
  for p in o.imports do
    data := data ++ p.contractId.toList.toArray.map (fun c => BitVec.ofNat 32 c.toNat)
  return Artifact.sha256Hex data

/-- Exact independent readback at installation. The public digest alone
cannot substitute for the chosen provider bytes. -/
def Object.checkImage (o : Object r) (bindings : List (Binding r)) (image : Array Word)
    (stk width : Nat) : Except String (PLift (o.link bindings stk width = .ok image)) :=
  match _h : o.link bindings stk width with
  | .error e => .error e
  | .ok expected =>
    if eq : expected = image then .ok ⟨congrArg Except.ok eq⟩
    else .error "stale image"

/-- Optional single-execution diagnostic. This is separate from admission.

At each relocation check the actual entry against the public precondition,
then carry the linked execution witness's exit into the continuation. -/
def Object.diagnose (o : Object r) (bindings : List (Binding r)) (image : Array Word)
    (initial : NodeState MasterExt) (callerWidth : Nat := 0) :
    Except String (NodeState MasterExt) := do
  unless initial.pc == 0 do throw "wrong entry"
  discard (o.checkImage bindings image initial.stk.toNat callerWidth)
  let pcs := (buildSymTab o.client).entryPc
  let mut s := initial
  for (block,j) in o.client.toList.zipIdx do
    unless pcs[j]? == some s.pc do throw "wrong client block"
    let some before := runImage image block.body.length s | throw "invalid caller body"
    unless o.site j block.body.length == some before.pc do throw "wrong terminator"
    match block.term with
    | .fallthrough next =>
      unless pcs[next]? == some before.pc do throw "wrong fallthrough"
      s := before
    | .call sym ret =>
      if sym < o.client.size then throw "unexpected internal call"
      let some p := o.imports[sym - o.client.size]? | throw "unbound symbol"
      let some b := bindings.find? (·.provider.abi == p) | throw "missing provider"
      unless p.acceptsEntry before callerWidth do throw "illegal call entry"
      let some proof := checkLinkedCall image b.pc b.provider.body before callerWidth (p.observes before)
        | throw "linked execution violates contract"
      unless pcs[ret]? == some proof.exit.pc do throw "wrong continuation"
      s := proof.exit
    | .haltHold =>
      let some exit := runImage image 1 before | throw "invalid final hold"
      unless exit.holdAt.isSome do throw "caller failed to park"
      return exit
    | _ => throw "invalid detached control flow"
  throw "missing terminal hold"

end CatSeq.Experiment
