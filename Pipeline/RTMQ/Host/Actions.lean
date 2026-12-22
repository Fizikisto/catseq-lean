import RTMQ.Conversion.ScheduleToMachine.RspSequence
import Conversion.CatSeqToRTMQ.Host.Bank
import Pipeline.RTMQ.Host.RowStream

namespace Pipeline.RTMQ.Host.Coherent
open RTMQ.Spec RTMQ.IR RTMQ.Lowering CommitLog ImageReplay

variable {B : Type} [BoardIO B] [Logged B] [Observer B]

private def prefixOnly : Instr → Bool
  | .chi .. | .sfs _ (.direct _) => true
  | _ => false

omit [Observer B] in
private theorem prefix_run {s u : Straight.State B} {xs : List Instr}
    (idle : s.ext.deadline = none) (allowed : ∀ i ∈ xs, prefixOnly i)
    (run : runBody s xs = some u) :
    entries s = entries u ∧ u.wallClock = s.wallClock+xs.length := by
  induction xs generalizing s with
  | nil => cases run; exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    change ((stepInstr s i).bind (fun t => runBody t xs)) = _ at run
    obtain ⟨t,step,rest⟩ := Option.bind_eq_some_iff.mp run
    have first := allowed i (by simp)
    have next : i.flow = .next := by
      cases i <;> first | rfl | contradiction
    have keep : Post (CoreDefs.issue s i) (fun p => p.2 = false ∧ p.1.ext.deadline = s.ext.deadline ∧ entries s = entries p.1) := by
      cases i <;> try contradiction
      case chi a v =>
        intro p h
        simp only [CoreDefs.issue,bind,pure,Option.bind_eq_some_iff] at h
        obtain ⟨_,_,_,_,h⟩ := h
        cases h
        refine ⟨rfl,?_⟩
        simp only [entries,stageHigh,Peripherals.stage]
        repeat' first | exact ⟨rfl,rfl⟩ | exact ⟨rfl,Logged.stage ..⟩ | split
      case' sfs target => cases target <;> try contradiction
      all_goals unfold CoreDefs.issue
      all_goals repeat' first | exact post_pure _ _ ⟨rfl,rfl,rfl⟩ | (apply post_bind; intro)
    unfold stepInstr stepLocal at step
    obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨⟨a,j⟩,issue,step⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨rfl,eq,logs⟩ := keep _ issue
    change Peripherals.settle (finish s a i false) true = some t at step
    have clear : a.ext.deadline = none := eq ▸ idle
    rw [settle_idle (finish s a i false) clear] at step
    cases step
    obtain ⟨ext,clock⟩ := ih (s := finish s a i false) clear (fun k hk => allowed k (List.mem_cons_of_mem _ hk)) rest
    exact ⟨logs.trans ext,by simp [clock,finish,next,Nat.add_assoc,Nat.add_comm 1]⟩

private theorem observeLast {s u : Straight.State B} {xs : List Instr} {i : Instr}
    {y : B} {es : Array Event} (ready : Straight.Ready s) (fresh : Fresh s)
    (step : Straight.Transfer s u (xs ++ [i]) y)
    (allowed : ∀ j ∈ xs, prefixOnly j)
    (endLog : Earlier (Logged.log y) (s.wallClock+xs.length+1))
    (obs : ∀ pre, Observer.observe (s.wallClock+xs.length) pre i y = .ok es) :
    Fresh u ∧ bodyTrace (xs ++ [i]) s = some (u,es.toList) := by
  constructor
  · unfold Fresh entries
    rw [step.board,step.clock,List.length_append,List.length_singleton,← Nat.add_assoc]
    exact endLog
  have run := step.steps
  unfold runBody at run
  rw [List.foldlM_append] at run
  obtain ⟨v,pre,last⟩ := Option.bind_eq_some_iff.mp run
  have view := prefix_run (s := s) (xs := xs) ready.idle allowed pre
  have noPdm : NoPdm xs := by
    intro j hj c
    have := allowed _ hj
    cases j <;> first | rfl | contradiction
  have silent := body_quiet (s := s) (xs := xs) pre view.1.symm fresh noPdm
  have final : stepInstr v i = some u := by
    change ((stepInstr v i).bind some) = some u at last
    simpa using last
  have seen : Observer.observe v.wallClock v.toCoreState i u.ext.board = .ok es := by
    rw [view.2,step.board]; exact obs _
  have done := body_cons final seen (xs := []) (es := []) (u := u) rfl
  simpa using body_append silent done

omit [Logged B] [Observer B] in
theorem keepMemory {s u : Straight.State B} {xs y}
    (step : Straight.Transfer s u xs y) (literal : ∀ j ∈ xs, ∀ r n, j ≠ .glo r n) :
    u.tcsMem = s.tcsMem ∧ u.tcsReady = s.tcsReady := by
  have keep (i) := step.keep i (fun r n h => False.elim (literal _ h r n rfl))
  exact ⟨Vector.ext (fun i hi => (keep ⟨i,hi⟩).1),
    Vector.ext (fun i hi => (keep ⟨i,hi⟩).2)⟩

omit [Observer B] [Logged B] in
private theorem retained {s u : Straight.State B} {xs y a}
    (step : Straight.Transfer s u xs y) (live : Live.holds a s)
    (cur : u.cursor = s.cursor) (literal : ∀ j ∈ xs, ∀ r n, j ≠ .glo r n) :
    Live.holds a u := by
  obtain ⟨mem,reg⟩ := keepMemory step literal
  unfold Live.holds
  rw [cur,mem,reg]; exact live

variable {caps : RwgCaps}

theorem Action.pdm (x : RwgState caps) (v : Word) (a : Live) (t : Nat)
    (short : Bool) (upper : short → v.extractLsb' 20 12 = 0) :
    let high := if short then [] else [Instr.chi pdmAddr (v.extractLsb' 20 12)]
    Action ((t : Int) - high.length) (high ++ [.clo pdmAddr (v.extractLsb' 0 20) .next])
      x {x with pdm := v &&& 0x7777} a a [⟨t,.pdm (v &&& 0x7777)⟩] := by
  intro high s q past board clock live room
  obtain rfl : x = s.ext.board := board.symm
  have issue : s.wallClock + high.length = t := by omega
  have ok : ∃ u, Straight.Transfer s u (high ++ [.clo pdmAddr (v.extractLsb' 0 20) .next])
        {s.ext.board with pdm := v &&& 0x7777} ∧ u.cursor = s.cursor := by
    cases short
    · exact Rwg.pdm_ready q (dst := 19) (v := v) rfl room
    · exact Rwg.pdm_narrow_ready q v (upper rfl) room
  obtain ⟨u,h,cur⟩ := ok
  have addr : ∀ j ∈ high, prefixOnly j := by
    unfold high; split <;> simp [prefixOnly]
  have saved := retained h live cur (by
    unfold high;split <;> simp)
  have log : Earlier (Logged.log ({s.ext.board with pdm := v &&& 0x7777} : RwgState caps))
      (s.wallClock + high.length + 1) := Earlier.later past (by omega)
  have seen := observeLast q past h addr log (fun pre => ImageReplay.pdm _ _ pre _ rfl)
  rw [issue] at seen
  exact ⟨u,h,seen.1,saved,seen.2⟩

theorem Action.strobe (x : RwgState caps) (t : Nat) (ports rst m v : BitVec 4)
    (a : Live) (mask : AmkMask) (value : AmkSrc)
    (nz : sbgBits ports rst m ≠ 0)
    (ready : x.marks &&& 15 = x.marks)
    (owned : Rwg.updateMarks x.marks m v &&& ~~~x.markOwned = 0)
    (unused : x.ttl &&& x.markOwned = 0)
    (outputs : (x.marks ^^^ Rwg.updateMarks x.marks m v) &&& x.dio.getD 0 0 = 0)
    (elapsed : ∀ p : Fin 4, (ports ||| rst).getLsbD p.val → x.strobeReady[p] ≤ t)
    (args : ∀ s : Straight.State (RwgState caps), a.holds s → s.wallClock = t →
      Straight.maskValue s mask = some (sbgBits ports rst m) ∧
      Straight.sourceValue s value = some (sbgBits ports rst v)) :
    let ctrl := masked (x.marks <<< 16) (sbgBits ports rst m) (sbgBits ports rst v)
    Action t [.amk sbgAddr mask value .next] x (Rwg.sample x t ports rst m v) a a
      (captures caps x.tones t ports ctrl) := by
  intro ctrl s q past board clock live room
  have now : s.wallClock = t := by omega
  subst x
  have ok : Rwg.MayStrobe s.ext.board t ports rst m v := by
    refine ⟨ready,owned,unused,outputs,?_,elapsed⟩
    intro same
    obtain ⟨e,he,eq⟩ := Option.map_eq_some_iff.mp same
    have lt := past e he
    omega
  obtain ⟨hm,hv⟩ := args s live now
  obtain ⟨u,h,c⟩ := Rwg.amk_step s q _ _ nz
    (out := Rwg.sample s.ext.board t ports rst m v)
    (by intro core _ time;rw [← now,← time]; exact Rwg.sample_put _ _ (by rw [time,now];exact ok)) hm hv room
  have saved := retained h live c (by simp)
  have endLog : Earlier (Logged.log (Rwg.sample s.ext.board t ports rst m v)) (s.wallClock+0+1) := by
    change Earlier (Rwg.sample s.ext.board t ports rst m v).trace _
    simp [Earlier,Rwg.sample,now]
  have obs := observeLast (xs := []) (i := .amk sbgAddr mask value .next) q past h (by simp)
    endLog (fun pre => by
      change Observer.observe (s.wallClock+0) _ _ _ = _
      rw [Nat.add_zero,now]
      exact ImageReplay.strobe _ t pre _ rfl ports rst m v ready)
  exact ⟨u,h,obs.1,saved,by simpa using obs.2⟩


private theorem vacant {s : Rsp.Machine} (past : Fresh s) (t : Nat)
    (h : s.wallClock ≤ t) : Rsp.Free s.ext.board t := by
  intro same
  obtain ⟨e,he,eq⟩ := Option.map_eq_some_iff.mp same
  have lt := past e he
  omega

def servoLive (i : Fin 2) (last : Option CsrAddr) : Live := fun c _ _ =>
  ∀ a, last = some a → (c.getD a.toNat 0).toNat = i.val

theorem Action.flags (x : RspState) (t : Nat) (adc : Bool) (v : Word) (dst : Reg)
    (a : Live) :
    Action ((t : Int)-1) ((RspOp.control adc v).lower dst).words x (Rsp.flags x t adc v) a a
      [⟨t,if adc then .extAdc (v &&& 0xfff00003) else .extDds (v &&& 0x3fffffff)⟩] := by
  intro s q past board clock live room
  subst x
  have now : t = s.wallClock+1 := by omega
  subst t
  obtain ⟨u,h,cur⟩ := Rsp.flags_ready s q dst adc v (vacant past _ (by omega)) (by
    cases adc <;> exact room)
  have saved := retained h live cur (by
    intro j hj
    let addr := if adc then extAdcAddr else extDdsAddr
    have mem : j ∈ [Instr.chi addr (v.extractLsb' 20 12), .clo addr (v.extractLsb' 0 20) .next] := by
      cases adc <;> exact hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> simp)
  have log : Earlier (Rsp.flags s.ext.board (s.wallClock+1) adc v).trace (s.wallClock+1+1) := by
    cases adc <;> simp [Earlier,Rsp.flags]
  refine ⟨u,h,?_,saved,?_⟩
  · unfold Fresh entries
    rw [h.board,h.clock]
    cases adc <;> exact log
  · cases adc
    · exact (observeLast (xs := [.chi extDdsAddr (v.extractLsb' 20 12)])
        (i := .clo extDdsAddr (v.extractLsb' 0 20) .next) q past h
        (by simp [prefixOnly]) log (ImageReplay.flags _ _ false _ · _)).2
    · exact (observeLast (xs := [.chi extAdcAddr (v.extractLsb' 20 12)])
        (i := .clo extAdcAddr (v.extractLsb' 0 20) .next) q past h
        (by simp [prefixOnly]) log (ImageReplay.flags _ _ true _ · _)).2


theorem Action.dac (x : RspState) (t : Nat) (i : Fin 6) (v : BitVec 20) (dst : Reg)
    (lane : Fin 2) (last : Option CsrAddr) (other : last ≠ some dacInpAddr) :
    Action ((t : Int)-2) ((RspOp.dacInp i v).lower dst).words x (Rsp.dac x t i v)
      (servoLive lane last) (servoLive lane last) [⟨t,.dac i.val (v.zeroExtend 32)⟩] := by
  intro s q past board clock live room
  subst x
  have now : t = s.wallClock+2 := by omega
  subst t
  obtain ⟨u,h,cur⟩ := Rsp.dac_ready s q dst i v (vacant past _ (by omega)) room
  have saved : (servoLive lane last).holds u := by
    intro a eq
    have ne : a.toNat ≠ dacInpAddr.toNat := fun e => other (eq.trans (congrArg some (BitVec.eq_of_toNat_eq e)))
    rw [cur]
    simp [dacInpAddr] at ne
    simp [Vector.getD,Vector.set!,Ne.symm ne,a.isLt]
    simpa [Vector.getD,a.isLt] using live a eq
  have log : Earlier (Rsp.dac s.ext.board (s.wallClock+2) i v).trace (s.wallClock+2+1) := by
    unfold Rsp.dac; split <;> simp [Earlier]
  have obs := observeLast (xs := [selectBank dacInpAddr i,.chi dacInpAddr ((v.zeroExtend 32).extractLsb' 20 12)])
      (i := .clo dacInpAddr ((v.zeroExtend 32).extractLsb' 0 20) .next) q past h
      (by simp [prefixOnly,selectBank]) log (ImageReplay.dac _ _ i v · _)
  exact ⟨u,h,obs.1,saved,obs.2⟩


theorem Action.latch (x : RspState) (t : Nat) (i : Fin 2) (a : ServoAnchor) (live : Live) :
    let out := Rsp.latch x t i a
    Action ((t : Int) - (compactWrite a.addr a.value).length)
      (selectBank a.addr i.val :: compactWrite a.addr a.value) x out live free
      [⟨t,match a with
        | .route _ => .route i.val a.value out.lanes
        | _ => .gate i.val a.value out.lanes⟩] := by
  intro out s q past board clock _ room
  have now : t = s.wallClock + (compactWrite a.addr a.value).length := by omega
  obtain ⟨u,h⟩ := Rsp.latch_ready s q i a t now (vacant past _ (by omega)) (by simpa [Nat.add_comm 1] using room)
  rw [board] at h
  refine ⟨u,h,?_,trivial,?_⟩
  · unfold Fresh entries
    rw [h.board,h.clock,List.length_cons,← Nat.add_assoc,← now]
    change Earlier (Rsp.latch x t i a).trace _
    simp [Earlier,Rsp.latch]
  · unfold out
    generalize hw : compactWrite a.addr a.value = ws at h now ⊢
    unfold compactWrite at hw
    split at hw
    · subst ws
      have log : Earlier (Rsp.latch x t i a).trace (s.wallClock+1+1) := by
        simp [Earlier,Rsp.latch,now]
      rw [now] at h ⊢
      rw [now] at log
      exact (observeLast (xs := [selectBank a.addr i.val]) (i := .clo a.addr (a.value.truncate 20) .next)
        q past h (by simp [prefixOnly,selectBank]) log (ImageReplay.latch x _ i a · _)).2
    · subst ws
      have log : Earlier (Rsp.latch x t i a).trace (s.wallClock+2+1) := by
        simp [Earlier,Rsp.latch,now,writeWord]
      rw [now] at h ⊢
      rw [now] at log
      exact (observeLast (xs := [selectBank a.addr i.val,.chi a.addr (a.value.extractLsb' 20 12)])
        (i := .clo a.addr (a.value.extractLsb' 0 20) .next)
        q past h (by simp [prefixOnly,selectBank]) log (ImageReplay.latch x _ i a · _)).2


theorem silent {s u : Straight.State B} {xs y}
    (h : Straight.Transfer s u xs y) (past : Fresh s)
    (log : Logged.log y = Logged.log s.ext.board) (quiet : NoPdm xs) :
    Fresh u ∧ bodyTrace xs s = some (u,[]) := by
  have same : entries u = entries s := by unfold entries; rw [h.board,log]
  exact ⟨by unfold Fresh; rw [same,h.clock]; exact Earlier.later past (by omega),body_quiet h.steps same past quiet⟩

theorem Action.setting (x : RspState) (i : Fin 2) (d : DspSetting)
    (last : Option CsrAddr) (t : Nat) :
    let xs := (servoAtoms i last [d]).flatten
    Action ((t : Int)+1-xs.length) xs x (Rsp.setting x t i d) (servoLive i last)
      (servoLive i (some (rspSelector d.reg.addr))) [] := by
  intro xs s q past board clock live room
  subst x
  obtain ⟨u,h,next⟩ := Rsp.setting_ready s q i d last live t (by unfold xs at clock; omega) room
  have no : NoPdm (servoAtoms i last [d]).flatten := by
    have ne : d.reg.addr ≠ pdmAddr := by generalize d.reg = reg; cases reg <;> decide
    simp only [servoAtoms,compactWrite]
    split <;> split <;> simp [NoPdm,writeWord,selectBank,writesPdm] <;> exact fun _ => ne
  have obs := silent h past rfl no
  exact ⟨u,h,obs.1,next,obs.2⟩


theorem Action.select (x : RwgState caps) (lane : Fin 128) (a z : Live)
    (advance : AfterSelect lane a z) (t : Int) :
    Action t [Rwg.select lane] x x a z [] := by
  intro s q past board _ live room
  subst x
  obtain ⟨u,h,sel⟩ := Rwg.select_ready s q lane room
  have obs := silent h past rfl (by simp [NoPdm,Rwg.select,writesPdm])
  obtain ⟨mem,reg⟩ := keepMemory h (by simp [Rwg.select])
  refine ⟨u,h,obs.1,?_,obs.2⟩
  unfold Live.holds; rw [mem,reg]
  exact advance _ _ _ live _ sel

theorem Action.row (x : RwgState caps) (r : ToneRow) (a z : Live) (t : Int)
    (legal : Rwg.Legal caps r)
    (sel : r.narrowLiteral = false → r.select = false → ∀ c m ready, a c m ready → retains r.lane c)
    (advance : AfterSelect r.lane a z)
    (time : (x.portReady.getD (r.lane.val/32) 0 : Int) ≤ t) :
    Action t r.words x (Rwg.setRow x r) a z [] := by
  intro s q past board now live room
  subst x
  obtain ⟨u,h,next⟩ := Rwg.row_ready s q r legal (fun m n => sel m n _ _ _ live)
    (by omega) room
  have no : NoPdm r.words := by
    have ne : pofAddr + BitVec.ofNat 8 r.row.val ≠ pdmAddr :=
      (by decide : ∀ j : Fin 11, pofAddr + BitVec.ofNat 8 j.val ≠ pdmAddr) r.row
    unfold ToneRow.words
    split <;> try split
    all_goals simp [NoPdm,writeWord,selectBank,writesPdm] <;> exact fun _ => ne
  have obs := silent h past rfl no
  obtain ⟨mem,reg⟩ := keepMemory h (by
    unfold ToneRow.words
    split <;> try split
    all_goals simp [writeWord,selectBank])
  refine ⟨u,h,obs.1,?_,obs.2⟩
  unfold Live.holds; rw [mem,reg]
  exact advance _ _ _ live _ next

theorem Action.load (x : RwgState caps) (reg : Reg) (v : Word) (a z : Live) (t : Int)
    (lo : 2 ≤ reg.toNat) (hi : reg.toNat < fixedGprLimit)
    (advance : ∀ c m r, a c m r →
      z c (m.set! reg.toNat v) (r.set! reg.toNat (t.toNat+immWidth v+1))) :
    Action t (loadImm reg v) x x a z [] := by
  intro s q past board now live room
  subst x t
  rw [loadImm_length] at room
  obtain ⟨u,h,cur,mem,reg⟩ := Straight.load s q reg v lo hi room
  have obs := silent h past rfl (by unfold loadImm;split <;> simp [NoPdm,loadWord,writesPdm])
  refine ⟨u,h,obs.1,?_,obs.2⟩
  unfold Live.holds; rw [mem,reg,cur]
  exact advance _ _ _ live

end Pipeline.RTMQ.Host.Coherent
