import Pipeline.RTMQ.Onboard.Library

open CatSeq
namespace Pipeline.RTMQ.Onboard
open Template Source RTMQ.Spec RTMQ.IR RTMQ.Lowering RTMQ.Controller.Onboard
open Preparation Straight CoreDefs
variable {s : Schema} {k : BoardKind} {p : Plan s} {b : Binding s} {args : List Reg}
variable {B : Type} [BoardIO B] {u : State B}

open ImageReplay CommitLog Host.Coherent
variable [Logged B] [Observer B]
variable {im : Array Word} {sym : SymTab} {blocks : Array LinkBlock}

theorem splitEncoded {pc xs ys} (placed : EncodedAt im pc (xs ++ ys)) :
    EncodedAt im pc xs ∧ EncodedAt im (pc+xs.length) ys := by
  constructor
  · intro j h
    have eq := placed j (by simp;omega)
    rw [List.getElem_append_left h] at eq
    exact eq
  · intro j h
    have eq := placed (xs.length+j) (by simp [h])
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at eq
    simpa [Nat.add_assoc] using eq

theorem firstWord {pc i} (placed : EncodedAt im pc [i]) :
    im[pc]? = some (encode i) := placed 0 (by simp)

theorem linked_return {dest pc : Nat} {code : List Instr} (ok : linkProgram blocks = some (sym,im))
    (entry : sym.entryPc[dest]? = some pc)
    (atBlock : blocks[dest]? = some ⟨code,.retLnk⟩) :
    pc+code.length < ichCapacity ∧ EncodedAt im pc code ∧ im[pc+code.length]? = some (encode ret) := by
  obtain ⟨pos⟩ := linkProgram_slice ok atBlock
  have eq := pos.entry
  rw [entry] at eq
  cases eq
  have placed := pos.encoded
  have last : pos.tail = [ret] := (Option.some.inj pos.resolved).symm
  rw [last] at placed
  have pair := splitEncoded placed
  exact ⟨pos.bound,pair.1,firstWord pair.2⟩


theorem linked_call {dest back idx pc : Nat} {pending : List Instr}
    (ok : linkProgram blocks = some (sym,im))
    (entry : sym.entryPc[idx]? = some pc)
    (atBlock : blocks[idx]? = some ⟨pending ++ moves 0 args,.call dest back⟩) :
    ∃ addr : BitVec 20, sym.entryPc[dest]? = some addr.toNat ∧
      sym.entryPc[back]? = some (pc+pending.length+args.length+1) ∧
      pc+pending.length+args.length+1 < ichCapacity ∧
      EncodedAt im pc pending ∧ EncodedAt im (pc+pending.length) (moves 0 args) ∧
      im[pc+pending.length+args.length]? = some (encode (.clo ptrAddr addr .pause)) := by
  obtain ⟨pos⟩ := linkProgram_slice ok atBlock
  have eq := pos.entry
  rw [entry] at eq
  cases eq
  obtain ⟨addr,fn,backPc,room,tail⟩ := resolve_call pos.resolved
  have placed := pos.encoded
  rw [tail] at placed
  obtain ⟨body,last⟩ := splitEncoded placed
  obtain ⟨p,a⟩ := splitEncoded body
  have len : pos.pc + (pending ++ moves 0 args).length =
      pos.pc + pending.length + args.length := by simp [moves,Nat.add_assoc]
  exact ⟨addr,fn,by rw [← len];exact backPc,by rw [← len];exact room,p,a,
    by rw [← len]; exact firstWord last⟩

theorem Leaf.linked {code done} (leaf : Leaf k p t args code)
    {idx dest back pc : Nat} {pending : List Instr}
    (ok : linkProgram blocks = some (sym,im))
    (entry : sym.entryPc[idx]? = some pc)
    (atBlock : blocks[idx]? = some ⟨pending ++ moves 0 args,.call dest back⟩)
    (callee : blocks[dest]? = some ⟨code,.retLnk⟩)
    (atMove : u.pc = pc+pending.length)
    (q : Caller u (p.payload b))
    (width : (p.payload b ++ done).length ≤ RTMQ.RegisterWindow.driverWidth)
    (pendingValues : Filled u.toCoreState (p.payload b ++ done) (u.wallClock+1)) :
    ∃ v, Silent im u v ∧ Caller v (p.payload b ++ done) ∧ Protected u v ∧
      sym.entryPc[back]? = some v.pc ∧ v.wallClock = u.wallClock+args.length+10+code.length+10 ∧
      readTcs v.toCoreState (argReg 0) = some (t.result b) := by
  obtain ⟨addr,fn,cont,room,_,passed,call⟩ := linked_call ok entry atBlock
  obtain ⟨start,body,tail⟩ := linked_return ok fn callee
  rw [← atMove] at room cont call passed
  obtain ⟨v,run,c,h,retPc,clock,out⟩ := leaf.execute q width pendingValues addr start room passed call body tail
  exact ⟨v,run,c,h,retPc.symm ▸ cont,clock,out⟩

end Pipeline.RTMQ.Onboard
