import Conversion.CatSeqToRTMQ.Host.Island
import RTMQ.Conversion.BoardToSchedule.RwgSparse

namespace CatSeq.Source
open RTMQ.IR RTMQ.Spec RTMQ.Lowering RTMQ.Lowering.Rwg Template
variable {s : Schema} {r : Rig} {c : RfChan r} {t : Tone {schema := s}} {x : Capture s}

/-- A cold static template has the same reload obligation at every binding. -/
theorem compileTone_cold (ok : compileTone c t = .ok x) (b : Binding s) :
    let full := BitVec.ofNat 4 (2^(c.caps.maxRampOrder.val+1)-1)
    x.lane = c.sbg ∧ (x.concrete b).fte.extractLsb' 28 4 = full ∧
    (x.concrete b).ape.extractLsb' 28 4 = full ∧
    (x.concrete b).ft1 = 0 ∧ (x.concrete b).ap1 = 0 := by
  unfold compileTone at ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  obtain ⟨_,_,ok⟩ := Block.bind_ok ok
  cases h : c.safety == .muteOnStop <;> simp only [h, Bool.false_eq_true, ite_false, ite_true] at ok <;> cases ok
  refine ⟨rfl,?_,SbgAxis.firstLoad c.caps (0,0) false,rfl,rfl⟩
  change (SbgAxis.resolve {} c.caps (0,0) (RwgControl.control 0) false |||
    (if t.reset then 16 else 0)).extractLsb' 28 4 = _
  cases t.reset <;> simp [BitVec.extractLsb'_or] <;>
    exact SbgAxis.firstLoad c.caps (0,0) false

/-- A contiguous first load followed by the port-zero AMK. The packet
correspondence, image slice, execution up to the issue and successful
peripheral write are explicit premises. No claim about arbitrary gaps,
sparse preloads, or calibration of the physical cable is made here. -/
theorem Block.coldCapture {p : UserBlock r {schema := s}} {a : Island r s}
    {entry : BoardId r → BoardCarry r s} (ok : p.compile entry = .ok a)
    (b : Binding s) (tick : Time s)
    (source : (.device (.rf c (.set t.freq t.amp t.phase t.reset)),tick) ∈ a.trace.events)
    (tone : compileTone c t = .ok x)
    (q : Packet r s) (placed : q ∈ a.boards c.board)
    (due : q.issue = localIssue (tick - Time.fixed c.sbgDelay) r.boards[c.board] c.port.val)
    (prep : PeripheralPlan)
    (lower : RwgOp.lower c.caps (.rwgStage c.sbg (x.concrete b)) 19
      (({} : StagingBank).known c.sbg) = some prep)
    (body : (q.bind b).prepare = prep.words)
    (issue : (q.bind b).issue = .amk sbgAddr (.xp 1 0) (.imm 1) .next)
    (im : Array Word) (start u out : Machine c.caps)
    (code : EncodedAt im start.pc (q.bind b).prepare)
    (limit : start.pc + (q.bind b).prepare.length ≤ ichCapacity)
    (run : runBody start (q.bind b).prepare = some u)
    (atIssue : (u.wallClock : Int) = ((a.origin + q.issue).eval b).cycles)
    (port : c.sbg.val / 32 = 0) (enabled : c.sbg.val % 32 < c.caps.tonesPerPort)
    (strobe : EncodedAt im u.pc [(q.bind b).issue]) (bound : u.pc + 1 ≤ ichCapacity)
    (commit : stepInstr u (q.bind b).issue = some out) :
    (.device (.rf c (.set t.freq t.amp t.phase t.reset)),tick.eval b) ∈
      (p.reference b 0 0).events ∧
    a.Placed entry c.board ∧
    ((a.origin.eval b + q.issue.eval b),q.bind b) ∈ (a.bind b).boards c.board ∧
    (q.bind b).issue = .amk sbgAddr (.xp 1 0) (.imm 1) .next ∧
    (u.wallClock : Int) + r.boards[c.board].trigSkew + r.boards[c.board].outputDelay c.port.val =
      (a.origin.eval b).cycles + (tick.eval b).cycles - c.sbgDelay.cycles ∧
    runImage im (q.bind b).prepare.length start = some u ∧
    runImage im 1 u = some out ∧
    ∃ rows, out.ext.board.captured[c.sbg] = some rows ∧
      rows = captureTarget c.caps (slice start.ext.board.tones c.sbg) (x.concrete b).rows ∧
      rows[1].extractLsb' 28 4 = BitVec.ofNat 4 (2^(c.caps.maxRampOrder.val+1)-1) ∧
      rows[6].extractLsb' 28 4 = BitVec.ofNat 4 (2^(c.caps.maxRampOrder.val+1)-1) := by
  obtain ⟨ref,plan,_⟩ := compile_placed ok c.board b
  refine ⟨?_,plan,?_,issue,?_,?_⟩
  · rw [← ref]
    exact List.mem_map.mpr ⟨_,source,rfl⟩
  · exact List.mem_map.mpr ⟨_,placed,rfl⟩
  · rw [atIssue,due]
    exact localIssue_sound tick a.origin c.sbgDelay _ c.port.val b
  rw [body] at code limit run ⊢
  have valid := empty_valid start.ext.board.tones
  obtain ⟨fetch,st⟩ := (Staged.start c.caps valid).lower _ _ _ _ im lower code limit run
  have last : runImage im 1 u = some out := by
    apply runBody_fetch [(q.bind b).issue] im u out strobe _ bound
    · change (stepInstr u (q.bind b).issue).bind some = _
      rw [commit]; rfl
    · intro i hi
      obtain rfl := List.mem_singleton.mp hi
      rw [issue]
      decide
  rw [issue] at commit
  obtain ⟨core,_,put⟩ := strobe_step u out commit
  have sample := st.capture {} valid core _ _ put (by
    intro h
    have := congrArg (fun w : Word => w.getLsbD 0) h
    simp [masked] at this)
    c.sbg enabled (by rw [port]; simp [masked])
  simp only [↓reduceIte] at sample
  obtain ⟨_,freq,amp,_⟩ := compileTone_cold tone b
  refine ⟨fetch,last,_,sample,rfl,?_,?_⟩
  · simpa [captureTarget,ToneSpec.rowWritable,ToneSpec.rows] using freq
  · simpa [captureTarget,ToneSpec.rowWritable,ToneSpec.rows] using amp

end CatSeq.Source
