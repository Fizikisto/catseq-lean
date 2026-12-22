import Pipeline.RTMQ.Host
import RTMQ.Conversion.ProgramToMachine.BarrierExecution

/-! A modeled RTLink broadcast to an RWG and an RSP. The route is
fixed. Neither the islands nor the bindings nor entry clocks are fixed. -/
open CatSeq
namespace Pipeline.RTMQ.Host.Coherent
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source Barrier

variable {s : Schema} {caps : RwgCaps}

abbrev rfRack (k : RwgCaps) (extra : List BoardDescriptor) : Rig :=
  ⟨⟨⟨.master,0,fun _ => 0⟩ :: ⟨.rwg k,0,fun _ => 0⟩ :: extra⟩⟩

abbrev rfId (k : RwgCaps) (extra : List BoardDescriptor) : BoardId (rfRack k extra) :=
  ⟨1,by change 1 < extra.length+1+1;omega⟩

abbrev rack (k : RwgCaps) := rfRack k [⟨.rsp,0,fun _ => 0⟩]

def route : BarrierRoute := ⟨.rtlink,{},0,0,4,0⟩
def fabric (k : RwgCaps) : BroadcastPlan (rack k) :=
  ⟨0,rfl,fun _ _ => route,65535,7,16⟩

def inbox (k : RwgCaps) : EventSource (rack k) := .message ⟨0,13⟩
-- The active route releases at tick 15 after the 11-word frame.
def alignment := (Barrier.delay 15 11).toOption.get (by rfl)
def dispatch := sendRt 65535 7 .wake ++ alignment
def resume (tag : Fin 8192) := park tag ++ postWake tag.val .wake

private def part {s : Schema} (xs : List Instr) (ok : bodyAllowed xs) (t : RelocTerm) : Part s :=
  fixed (ProgramCFG.fixedOfAllowed xs ok) t

theorem receiver (w : BoardId (rack caps)) (worker : w ≠ 0) (terminal : Bool) :
    fragment (fabric caps) w .steady .wake terminal = .ok #[
      ⟨arm 7 .rtlink,.barrierHold 1⟩,⟨postWake 7 .wake,.fallthrough 2⟩,⟨[],.fallthrough 3⟩] := by
  have opt : w = 1 ∨ w = 2 := by
    have bound : w.val < 3 := w.isLt
    have ne : w.val ≠ 0 := fun e => worker (Fin.ext e)
    exact (show w.val = 1 ∨ w.val = 2 by omega).imp Fin.ext Fin.ext
  rcases opt with rfl|rfl <;> cases terminal <;> rfl'

theorem leader (k : RwgCaps) (terminal : Bool) :
    fragment (fabric k) 0 .steady .wake terminal = .ok #[
      ⟨sendRt 65535 7 .wake,.fallthrough 1⟩,⟨alignment,.fallthrough 2⟩] := by
  cases terminal <;> rfl'

private theorem worker {ps qs : Array (Part s)} (b : Binding s)
    {i : BoardId (rack caps)} (w : i ≠ 0)
    (ok : control (fabric caps) i ps (.waitScpData 13) = .ok qs) :
    ∃ ds, qs.toList = ps.toList ++ ds ∧ Straight b ds (resume 7) := by
  let a := part (s := s) (arm 7 .rtlink) rfl (.barrierHold (ps.size+1))
  let c := part (s := s) (postWake 7 .wake) rfl (.fallthrough (ps.size+2))
  let d := part (s := s) [] rfl (.fallthrough (ps.size+3))
  unfold control at ok
  rw [RTProgramCompiler.workerCut (fab := fabric caps) _ (by change 65535 < 65536;decide) w
    (tag := 13) (by decide) (receiver i w false)] at ok
  with_unfolding_all change Except.ok (((ps.push a).push c).push d) = .ok qs at ok
  cases ok
  refine ⟨[a,c,d],by simp,?_⟩
  exact ((Straight.barrier b a (n := ps.size+1) rfl).append
    (Straight.fall b c (n := ps.size+2) rfl)).append (Straight.fall b d (n := ps.size+3) rfl)


private theorem stopWorker {ps qs : Array (Part s)} (b : Binding s)
    {i : BoardId (rack caps)} (w : i ≠ 0)
    (ok : control (fabric caps) i ps .shutdown = .ok qs) :
    ∃ ds, qs.toList = ps.toList ++ ds ∧ Straight b ds (resume 7 ++ Straight.shutdown) := by
  let a := part (s := s) (arm 7 .rtlink) rfl (.barrierHold (ps.size+1))
  let c := part (s := s) (postWake 7 .wake) rfl (.fallthrough (ps.size+2))
  let d := part (s := s) [] rfl (.fallthrough (ps.size+3))
  let e := part (s := s) [lowRsm 0] rfl .haltHold
  unfold control at ok
  rw [RTProgramCompiler.workerStop (fab := fabric caps) _ (by change 65535 < 65536;decide)
    (receiver i w true)] at ok
  with_unfolding_all change Except.ok ((((ps.push a).push c).push d).push e) = .ok qs at ok
  cases ok
  refine ⟨[a,c,d,e],by simp,?_⟩
  exact (((Straight.barrier b a (n := ps.size+1) rfl).append
    (Straight.fall b c (n := ps.size+2) rfl)).append (Straight.fall b d (n := ps.size+3) rfl)).append
      (Straight.halt b e rfl)

private theorem sender {ps qs : Array (Part s)} (b : Binding s)
    (ok : control (fabric caps) 0 ps (.waitScpData 13) = .ok qs) :
    ∃ ds, qs.toList = ps.toList ++ ds ∧ Straight b ds (resume 13 ++ dispatch) := by
  let a := part (s := s) (arm 13 .rtlink) rfl (.barrierHold (ps.size+1))
  let c := part (s := s) (postWake 13 .wake) rfl (.fallthrough (ps.size+2))
  let d := part (s := s) (sendRt 65535 7 .wake) rfl (.fallthrough (ps.size+3))
  let e := part (s := s) (alignment) rfl (.fallthrough (ps.size+4))
  change control (fabric caps) (fabric caps).master ps (.waitScpData 13) = _ at ok
  unfold control at ok
  rw [RTProgramCompiler.leaderCut (fab := fabric caps) _ (by change 65535 < 65536;decide)
    (tag := 13) (by decide) (leader caps false)] at ok
  with_unfolding_all change Except.ok ((((ps.push a).push c).push d).push e) = .ok qs at ok
  cases ok
  refine ⟨[a,c,d,e],by simp,?_⟩
  exact ((Straight.barrier b a (n := ps.size+1) rfl).append
    (Straight.fall b c (n := ps.size+2) rfl)).append ((Straight.fall b d (n := ps.size+3) rfl).append
      (Straight.fall b e (n := ps.size+4) rfl))

private theorem stopSender {ps qs : Array (Part s)} (b : Binding s)
    (ok : control (fabric caps) 0 ps .shutdown = .ok qs) :
    ∃ ds, qs.toList = ps.toList ++ ds ∧ Straight b ds (dispatch ++ Straight.shutdown) := by
  let a := part (s := s) (sendRt 65535 7 .wake) rfl (.fallthrough (ps.size+1))
  let c := part (s := s) (alignment) rfl (.fallthrough (ps.size+2))
  let d := part (s := s) [lowRsm 0] rfl .haltHold
  change control (fabric caps) (fabric caps).master ps .shutdown = _ at ok
  unfold control at ok
  rw [RTProgramCompiler.leaderStop (fab := fabric caps) _ (by change 65535 < 65536;decide)
    (leader caps true)] at ok
  with_unfolding_all change Except.ok (((ps.push a).push c).push d) = .ok qs at ok
  cases ok
  refine ⟨[a,c,d],by simp,?_⟩
  exact ((Straight.fall b a (n := ps.size+1) rfl).append
    (Straight.fall b c (n := ps.size+2) rfl)).append (Straight.halt b d rfl)


def startCode (i : BoardId (rack caps)) :=
  if i = 0 then resume 13 ++ dispatch else resume 7

def stopCode (i : BoardId (rack caps)) :=
  (if i = 0 then dispatch else resume 7) ++ Straight.shutdown

def sequence (i : BoardId (rack caps)) (xs ys : List Instr) :=
  Straight.startup ++ xs ++ startCode i ++ ys ++ stopCode i

theorem layout_code {a b : Binding s} {old : Shot (rack caps) s}
    {schedule : Schedule (rack caps) s} {head body : Island (rack caps) s}
    (compiled : compile schedule a (some (fabric caps)) = .ok old)
    (sync : schedule.epochs = .sync head (inbox caps) (.last body)) (i : BoardId (rack caps)) :
    ∃ xs ys, IslandStream head i b xs ∧ IslandStream body i b ys ∧
      (old.bind b).materialize.boards[i.val].2.data = ((sequence i xs ys).map encode).toArray ∧
      (sequence i xs ys).length ≤ ichCapacity := by
  obtain ⟨ps,ok,img,linked,e⟩ := compiled_board compiled i
  obtain ⟨before,armed,after,done,initial,first,second,xs,ys,cut,stop,hp,hf,start,
      fst,stream,hs,snd,stream'⟩ := layout_message b (tag := 13) rfl sync ok
  have sections :
      (∃ ds, armed.toList = before.toList ++ ds ∧ Straight b ds (startCode i)) ∧
      (∃ ds, done.toList = after.toList ++ ds ∧ Straight b ds (stopCode i)) := by
    by_cases h : i = 0
    · subst i
      exact ⟨sender b cut,stopSender b stop⟩
    · simp only [startCode,stopCode,h,↓reduceIte]
      exact ⟨worker b h cut,stopWorker b h stop⟩
  obtain ⟨⟨_,armedCode,c⟩,⟨_,doneCode,d⟩⟩ := sections
  have words : Straight b ps (sequence i xs ys) := by
    rw [hp,doneCode,hs,armedCode,hf]
    exact ((((start.append fst).append c).append snd).append d)
  obtain ⟨eq,size⟩ := words.prepared linked
  refine ⟨xs,ys,stream,stream',?_,size⟩
  unfold Update.materialize
  dsimp only
  rw [Vector.getElem_ofFn,Image.exactWords]
  change (full old.boards[i].1.body b).toArray = _
  rw [e,eq]


theorem streamIndependent {b : Binding s} {a : Island (rack caps) s}
    {i : BoardId (rack caps)} {xs} (h : IslandStream a i b xs) :
    xs.all Instr.pcIndependent := Stream.independent h

theorem independent {i : BoardId (rack caps)} {xs ys : List Instr}
    (x : xs.all Instr.pcIndependent) (y : ys.all Instr.pcIndependent) :
    (sequence i xs ys).all Instr.pcIndependent := by
  have first : (startCode i).all Instr.pcIndependent := by
    unfold startCode
    split <;> rfl
  have last : (stopCode i).all Instr.pcIndependent := by
    unfold stopCode
    split <;> rfl
  simp only [sequence,List.all_append,x,y,first,last,Bool.and_true]
  rfl

end Pipeline.RTMQ.Host.Coherent
