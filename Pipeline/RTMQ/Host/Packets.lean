import Pipeline.RTMQ.Host.CoherentExecution

open CatSeq
namespace Pipeline.RTMQ.Host.Coherent
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source Conversion.CatSeqToRTMQ.Host

open CommitLog ImageReplay
variable {B : Type} [BoardIO B] [Logged B] [Observer B] {caps : RwgCaps} {s : Schema} {r : Rig}

def span (a : Island r s) (b : Binding s) : Nat := (a.bind b).duration.cycles.toNat

def origin (a : Island r s) (b : Binding s) (time : Nat) : Int :=
  time + (a.origin.eval b).cycles

theorem idle {a : Island (rack caps) s} {b : Binding s}
    {entry : BoardId (rack caps) → BoardCarry (rack caps) s} {i : BoardId (rack caps)}
    {x : B} {time : Nat} (placed : a.Placed entry i) (empty : a.boards i = []) :
    Realizes b a i (span a b) x x time := by
  intro xs code
  have times := a.deadlines i b (placed.ordinary (by rw [empty]; rfl))
  rw [empty] at times
  have quiet {drain : FetchGap s} {steps arm finish}
      (ready : Deadlines b finish drain arm steps ([] : List (Packet (rack caps) s)))
      (stream : Stream b drain steps xs) :
      Segment xs (finish-arm).toNat x x time := by
    cases ready with
    | done gap ok =>
      cases stream with
      | done lo hi =>
        rw [← gap]
        exact Segment.delay _ _ hi _ _
  have ticks : span a b = ((a.finish.eval b).cycles - -(a.origin.eval b).cycles).toNat := by
    change ((a.origin.eval b).cycles + (a.finish.eval b).cycles).toNat = _
    omega
  rw [ticks]
  exact quiet times code


abbrev Region (caps : RwgCaps) (s : Schema) := UserBlock (rack caps) {schema := s}

end Pipeline.RTMQ.Host.Coherent
