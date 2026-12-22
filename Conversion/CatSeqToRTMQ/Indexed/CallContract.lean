import Scheduling.Dialect.Call
import Conversion.CatSeqToRTMQ.Func.Call
import Conversion.CatSeqToRTMQ.Indexed.State

namespace CatSeq.Source
open RTMQ.Spec RTMQ.IR RTMQ.Lowering

/-- The projection records both sides of the calibration equation for each
control region, including arms not taken by a particular invocation. -/
def issued (origin : Int) (region : RTDefinition.Region) : List Int :=
  region.edges.map fun (t, delay) => (t : Int) - delay - origin

structure BoardContract (r : Rig) (plan : CallRegions r) (origin : Int) where
  member : RTDefinition.Member r
  signature : RTCallContract
  inputCount : signature.inputs.val = member.args.length
  occupancy : signature.roundtripCycles? = some member.duration
  locals : List Reg
  aligned : (RTDefinition.allRegions plan).map (RTDefinition.sourceIssues member.handle.board) =
    member.regions.toList.map (issued origin)

def BoardContract.inputs (c : BoardContract r p origin) :=
  c.member.args.zip ((List.finRange 8).take c.member.args.length |>.map argReg)

def BoardContract.preload (c : BoardContract r p origin) := CallABI.literalCycles c.member.args.length
def BoardContract.timing (c : BoardContract r p origin) : Scheduling.CallTiming :=
  CallPlan.prepared {origin,duration := p.endTick,completion := c.member.duration} c.preload

def BoardContract.exitTail (c : BoardContract r p origin) := c.timing.tail

theorem BoardContract.abi (c : BoardContract r p origin)
    (words : List Word) (valid : words.length = c.signature.inputs.val) :
    (literalArgWords words).length = c.preload ∧
    c.timing.completion = (literalArgWords words).length + c.member.duration ∧
    ∀ j : Fin 8, ∀ a, c.member.args[j.val]? = some a →
      c.inputs[j.val]? = some (a,BitVec.ofNat 8 (argAddress j.val)) := by
  rw [literalArgWords_length,valid,c.inputCount]
  refine ⟨rfl,rfl,?_⟩
  intro j a hit
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have bound : j.val < c.inputs.length := by simp [inputs];omega
  rw [List.getElem?_eq_getElem bound]
  have eq := List.getElem?_eq_getElem lt
  rw [eq] at hit
  simp [inputs,List.getElem_zip,Option.some.inj hit,argReg]

theorem BoardContract.tail_eq (c : BoardContract r p origin) :
    c.exitTail = (c.member.duration - origin - (p.endTick : Int)).toNat := by
  simp [exitTail, timing, Scheduling.CallTiming.tail, Scheduling.CallTiming.effect,
    Scheduling.CallTiming.release, CallPlan.prepared]
  omega

theorem BoardContract.edge_time (c : BoardContract r p origin)
    {region start tick delay : Nat} {edges : RTDefinition.Region}
    (h : c.member.regions.toList[region]? = some edges) (edge : (tick,delay) ∈ edges.edges) :
    ∃ xs, ((RTDefinition.allRegions p).map (RTDefinition.sourceIssues c.member.handle.board))[region]? =
      some xs ∧ ∃ due ∈ xs, (start : Int) + due = start - origin + tick - delay := by
  rw [c.aligned, List.getElem?_map, h]
  refine ⟨issued origin edges, rfl, (tick : Int) - delay - origin,
    List.mem_map.mpr ⟨(tick,delay),edge,rfl⟩, ?_⟩
  omega

/-- Conversely, a source deadline cannot disappear during projection. -/
theorem BoardContract.edge_present (c : BoardContract r p origin) {region : Nat}
    {xs : List Int} {due : Int}
    (h : ((RTDefinition.allRegions p).map (RTDefinition.sourceIssues c.member.handle.board))[region]? =
      some xs) (mem : due ∈ xs) :
    ∃ edges, c.member.regions.toList[region]? = some edges ∧
      ∃ edge ∈ edges.edges, (edge.1 : Int) - edge.2 = origin + due := by
  rw [c.aligned, List.getElem?_map] at h
  obtain ⟨edges, got, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨edge, present, rfl⟩ := List.mem_map.mp mem
  exact ⟨edges,got,edge,present,by cases edge; dsimp; omega⟩

structure Contract (r : Rig) where
  family : RTDefinition.Family r
  plan : CallRegions r
  boards : List (BoardContract r plan family.sourceOriginFromCall)
  logical : family.sourceDuration = plan.endTick
  owner : Option (BoardId r)
  passes : Passes

end CatSeq.Source
