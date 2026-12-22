import Conversion.CatSeqToRTMQ.Observation.Dac
import RTMQ.Peripheral.Flex.Selection
import RTMQ.Peripheral.DA8

namespace CatSeq.Observation.Flex
open RTMQ.Spec RTMQ.Assembly.FlexSelect RTMQ.IR

/-- The two signed FIFO tests and predicates of validateEdge and
validateMessage. The scratch high word is stable over the observation. -/
def dispatch (head pins expected tail received generation : Word) : SelectionResult :=
  if aluValue .lst head 0 = -1 then
    if aluValue .equ received (aluValue .add generation 1) = -1 then .message else .conflict
  else if aluValue .and_ (aluValue .and_ (aluValue .equ pins expected) (aluValue .lst tail 0))
      (aluValue .equ received generation) = -1 then .edge else .conflict

/-- Absence of a new frame leaves the old generation in scratch.
Duplicate generations are indistinguishable on simultaneous delivery.
At most one enabled edge is present and the FIFO tail is empty. -/
theorem classify (stamp : RTMQ.Spec.Flex.Stamp) (pin gen : Word)
    (edge : Bool) (msg : Option Word)
    (wake : edge || msg.isSome) (fresh : ∀ v ∈ msg, v ≠ gen) :
    selectResult edge gen msg = some
      (dispatch (if edge then stamp.zeroExtend 32 else 0x80000000)
        pin pin 0x80000000 (msg.getD gen) gen) := by
  obtain ⟨empty,full⟩ := empty_flag stamp
  cases edge
  · cases msg with
    | none => contradiction
    | some v =>
      simp only [selectResult,dispatch,Bool.false_eq_true,ite_false,Option.getD_some,empty,
        ite_true,message_gate]
      by_cases eq : v = gen + 1 <;> simp [eq]
  · cases msg with
    | none =>
      simp only [selectResult,dispatch,ite_true,Option.getD_none,full,edge_gate]
      simp +ground
    | some v =>
      have changed := fresh v rfl
      simp only [selectResult,dispatch,full,Option.getD_some,ite_true,edge_gate,changed]
      simp +ground

open RTMQ.DA8
variable {r : Rig}

private theorem project_push (i : BoardId r) (ch : Channel) (v : BitVec 20)
    (log : Array (Nat × RTMQ.Spec.Flex.Event)) (t : Nat) :
    dacProjection i (log.push (t,.latch ch.val v)).toList =
      (dacProjection i log.toList).map (· ++ [⟨i,ch,t,v⟩]) := by
  rw [Array.toList_push,dac_projection_append]
  cases dacProjection i log.toList <;> simp [dacProjection]

/-- Follow one source code from a 24-bit data frame through completion.
If /LDAC is high, no physical output event has occurred yet. -/
theorem completed (i : BoardId r) (b : RTMQ.Spec.Flex.State) (ch : Channel)
    (port : RTMQ.Spec.Flex.Spi) (atTick : Nat) (v : RTMQ.Dac20.Microvolts)
    (wire : b.ldac ch.val = some (ldacPin ch)) (fits : ch.val < b.spi.size) :
    let code := RTMQ.Dac20.code v
    let out := complete b ch.val ⟨atTick,RTMQ.Dac20.msbWord v,frameBits⟩ port
    (FrameSource.literal (RTMQ.Dac20.frame v)).segment = .literal (RTMQ.Dac20.msbWord v) ∧
    out.spi[ch.val]!.input = code ∧ out.spi.size = b.spi.size ∧
    dacProjection i out.trace.toList =
      if high b (ldacPin ch) then dacProjection i b.trace.toList
      else (dacProjection i b.trace.toList).map (· ++ [⟨i,ch,atTick,code⟩]) := by
  refine ⟨(data_source v).1,?_⟩
  unfold RTMQ.Dac20.msbWord RTMQ.Dac20.frame
  rw [data_complete b ch port atTick (RTMQ.Dac20.code v) wire]
  split
  · simp [fits, dac_projection_append, dacProjection]
  · rw [project_push]
    simp [fits,dac_projection_append,dacProjection]

/-- The selected COU write, including inactive writes, interpreted in
hardware order. The model passes a full post-mask word to BoardIO. -/
theorem strobe (i : BoardId r) (s : CoreState) (b : RTMQ.Spec.Flex.State) (ch : Channel)
    (mask word : Word) (bankId : Nat) (sel : bank s 0x25 = bankId)
    (valid : bankId < b.caps.nCou) (lane : ch.val < b.spi.size)
    (alone : ∀ j, j < b.spi.size → j ≠ ch.val → falling b bankId word j = false) :
    ∃ out, BoardIO.put s b 0x25 mask word = some out ∧
      dacProjection i out.trace.toList =
        if falling b bankId word ch.val then
          (dacProjection i b.trace.toList).map (· ++ [⟨i,ch,s.wallClock,b.spi[ch.val]!.input⟩])
        else dacProjection i b.trace.toList := by
  rw [cou_strobe s b ch mask word bankId sel valid lane alone]
  refine ⟨_,rfl,?_⟩
  split
  · exact project_push i ch _ _ _
  · rfl

theorem staged_commit (i : BoardId r) (s : CoreState) (b : RTMQ.Spec.Flex.State) (ch : Channel)
    (port : RTMQ.Spec.Flex.Spi) (atTick : Nat) (v : RTMQ.Dac20.Microvolts)
    (wire : b.ldac ch.val = some (ldacPin ch)) (fits : ch.val < b.spi.size)
    (staged : high b (ldacPin ch)) (order : atTick ≤ s.wallClock)
    (mask word : Word) (bankId : Nat) (sel : bank s 0x25 = bankId) :
    let next := complete b ch.val ⟨atTick,RTMQ.Dac20.msbWord v,frameBits⟩ port
    bankId < next.caps.nCou →
    (∀ j, j < next.spi.size → j ≠ ch.val → falling next bankId word j = false) →
    falling next bankId word ch.val →
    ∃ out, BoardIO.put s next 0x25 mask word = some out ∧ atTick ≤ s.wallClock ∧
      dacProjection i out.trace.toList =
        (dacProjection i b.trace.toList).map (· ++ [⟨i,ch,s.wallClock,RTMQ.Dac20.code v⟩]) := by
  intro next valid alone hit
  obtain ⟨_,input,size,tr⟩ := completed i b ch port atTick v wire fits
  obtain ⟨out,op,log⟩ := strobe i s next ch mask word bankId sel valid
    (by rw [size];exact fits) alone
  refine ⟨out,op,order,?_⟩
  rw [log,ite_eq_left hit,input,tr,ite_eq_left staged]

end CatSeq.Observation.Flex
