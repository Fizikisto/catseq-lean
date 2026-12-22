import Pipeline.RTMQ.Host.Live
import Pipeline.RTMQ.Host.RspProjection

open CatSeq Conversion.CatSeqToRTMQ.Host
namespace Pipeline.RTMQ.Host.Coherent
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source BoardSelection IslandScheduler
open Rwg CalendarProof

variable {caps : RwgCaps} {s : Schema}
abbrev Symbolic (caps : RwgCaps) (s : Schema) := UserTrace (rack caps) {schema := s} (Time s)

structure Supported (state : RspState) (t : UserTrace (rack caps) {schema := s} Duration) : Prop where
  master : ∀ z ∈ t.events, owner z.1 ≠ some 0
  rf : ∀ z ∈ t.events, owner z.1 = some 1 → ∃ c a, z.1 = .device (.rf c a)
  rsp : ∀ z ∈ t.events, owner z.1 = some 2 →
    ∃ op cmd, z.1 = .device op ∧ Response.Request state op cmd

theorem Supported.inputs {rx : RspState} {t : Symbolic caps s} {b : Binding s}
    (support : Supported rx (t.eval b)) :
    (∀ e ∈ t.events.zipIdx, RFInput (1 : BoardId (rack caps)) e) ∧
    (∀ e ∈ t.events.zipIdx, Response.Supports rx e) := by
  have mem (e : BoardSelection.Input (rack caps) s) (he : e ∈ t.events.zipIdx) :
      (e.1.1,e.1.2.eval b) ∈ (t.eval b).events := by
    exact List.mem_map.mpr ⟨e.1,List.fst_mem_of_mem_zipIdx he,rfl⟩
  exact ⟨fun e he => support.rf _ (mem e he),fun e he => support.rsp _ (mem e he)⟩

def lastGate (v : Word) (op : RF.Issue) : Word :=
  match op.op with
  | .pdmWrite bits => bits &&& 0x7777
  | _ => v

theorem gate_final {prior edits slots final}
    (h : RF.Timeline prior edits slots final) :
    slots.foldl lastGate (prior &&& 0x7777) = final &&& 0x7777 := by
  induction h with
  | nil => rfl
  | cons _ one _ ih => cases one <;> exact ih

/-- Only source events, calibrated simultaneous edits and public times.
The execution witness cannot supply a timeline or a packet list as a premise. -/
def RFHistory {extra : List BoardDescriptor} (rx : RwgState caps) (b : Binding s)
    (zero : Int) (es : List (RF.InputAt (rfRack caps extra) s))
    (ry : RwgState caps) (er : List ImageReplay.Event) : Prop :=
  ∃ edits ordered slots pdm,
    RF.Requests (rfId caps extra) b {} (fun _ => none) es edits ∧
    List.Perm ordered edits ∧ RF.Timeline rx.pdm ordered slots pdm ∧
    slots.Pairwise (fun x y => x.cycle < y.cycle) ∧
    (∀ x ∈ slots, 0 ≤ zero + x.cycle) ∧
    (∀ x ∈ slots, (x.bank.map Prod.fst).Nodup) ∧
    (∀ x ∈ slots, ∀ entry ∈ x.bank, ∀ i : Fin 11, i = 1 ∨ i = 6 →
      validControl caps.maxRampOrder.val entry.2.rows[i]) ∧
    Applied caps zero rx.tones edits er ∧
    (∀ (p : Fin 4) (i : Fin 32), i.val < caps.tonesPerPort → ∀ x,
      ImageReplay.Active.run p i x er = running caps zero rx.tones p i (slice rx.tones) x slots) ∧
    Sampled rx ry er ∧ ry.marks = rx.marks ∧ ry.pdm = pdm &&& 0x7777 ∧
    ry.tones = snapshot caps rx.tones (slots.foldl updateTable (slice rx.tones)) ∧
    er = render caps zero rx.marks rx.tones (slice rx.tones) slots

def RFReference {extra : List BoardDescriptor} (rx : RwgState caps) (b : Binding s)
    (zero : Int) (body : UserBlock (rfRack caps extra) {schema := s})
    (ry : RwgState caps) (er : List ImageReplay.Event) : Prop :=
  RFHistory rx b zero (body.reference b 0 0).events ry er

def Reference (rx : RwgState caps) (px : RspState) (b : Binding s)
    (zero : Int) (body : Region caps s) (ry : RwgState caps) (py : RspState) (er ep : List ImageReplay.Event) : Prop :=
  RFReference rx b zero body ry er ∧ Response.Reference px zero (body.reference b 0 0).events py ep

theorem projectRF {extra : List BoardDescriptor} {body : UserBlock (rfRack caps extra) {schema := s}}
    {q : Island (rfRack caps extra) s} {b : Binding s} {rx : RwgState caps} {time : Nat}
    (ok : body.compile (fun _ => {}) = .ok q)
    (start : RFEntry rx time)
    (rf : ∀ e ∈ q.trace.events.zipIdx, RFInput (rfId caps extra) e) :
    ∃ outR er, RFReference rx b (origin q b time) body outR er ∧
      ScheduledRows b q (rfId caps extra) rx outR time er := by
  obtain ⟨ref,place,_⟩ := Block.compile_placed ok (rfId caps extra) b
  change q.trace.eval b = _ at ref
  obtain ⟨ws,outR,proj,valid,frame,marks,pdm,bank,eff⟩ := rf_projected place start rf b
  obtain ⟨edits,orderedEdits,req,perm,delivered⟩ := rf_source b proj rf
  refine ⟨_,
    requested (fun c => c.concrete b) b (origin q b time) rx.marks
      rx.tones (slice rx.tones) ws,?_,eff⟩
  obtain ⟨lo,ordered⟩ := place.window proj b
  rw [ref] at req
  let word := fun c : Capture s => c.concrete b
  let slots := ws.map (RF.issue word b)
  have gated := gate_final delivered
  have initial : rx.pdm = 0x1111 := start.parked
  rw [← initial] at delivered
  have distinct : ∀ x ∈ slots, (x.bank.map Prod.fst).Nodup := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    simpa only [RF.issue,RF.intent,List.map_map,Function.comp_def] using proj.distinct w hw
  refine ⟨edits,orderedEdits,slots,_,req,perm,delivered,List.pairwise_map.mpr ordered,?_,
    distinct,?_,?_,?_,frame,marks,?_,?_,rfl⟩
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    have lower : -(q.origin.eval b).cycles ≤ (w.issue.eval b).cycles := lo w hw
    change 0 ≤ (time : Int) + (q.origin.eval b).cycles + (w.issue.eval b).cycles
    omega
  · intro x hx entry member i ctrl
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
    obtain ⟨kind,_,proof⟩ := (valid w hw).2.2 c hc
    simpa only [kind] using proof.valid b i ctrl
  · intro t p i v hit hi
    exact applied (origin q b time) rx.marks rx.tones delivered
      distinct t p i v (perm.mem_iff.mpr hit) hi
  · intro p i hi x
    exact live_history (origin q b time) rx.marks rx.tones p i hi _ x slots
  · rw [pdm,initial]
    rw [List.foldl_map] at gated
    have gate (v : Word) (w : RF.Write (rfRack caps extra) s caps) :
        lastGate v (RF.issue (fun c => c.concrete b) b w) = writePdm v w := by
      simp only [RF.issue,lastGate,writePdm]
      cases w.timed.payload <;> rfl
    simp only [gate] at gated
    exact gated
  · unfold slots
    rw [List.foldl_map]
    simp only [update_eq]
    exact bank

theorem projectDevices {body : Region caps s} {q : Island (rack caps) s} {b : Binding s}
    {rx : RwgState caps} {px : RspState} {time : Nat}
    (ok : body.compile (fun _ => {}) = .ok q)
    (start : RFEntry rx time)
    (support : Supported px (body.reference b 0 0)) :
    q.boards 0 = [] ∧ ∃ outR outP er ep,
      Reference rx px b (origin q b time) body outR outP er ep ∧
      ScheduledRows b q 1 rx outR time er ∧ ScheduledRows b q 2 px outP time ep := by
  obtain ⟨ref,made,_⟩ := Block.compile_placed ok 0 b
  change q.trace.eval b = _ at ref
  rw [← ref] at support
  have lead := made.unused (fun z hz => support.master _ (List.mem_map_of_mem hz))
  obtain ⟨rf,rsp⟩ := support.inputs
  obtain ⟨_,_,h,eff⟩ := projectRF (b := b) ok start rf
  obtain ⟨outP,ep,history,resp⟩ := Response.rsp_projected px b time
    (Block.compile_placed ok 2 b).2.1 rsp
  rw [ref] at history
  exact ⟨lead,_,_,_,_,⟨h,history⟩,eff,resp⟩

/-- One silent prefix and one device epoch. The rebound public timing supplies
the physical epoch origin and length. Every binding uses the same symbolic
source events, and neither worker supplies any scheduling or run premise. -/
theorem compileTemplate_devices {program : Builder (rack caps) {schema := s} α}
    {a b : Binding s} {result : α} {old : Shot (rack caps) s}
    {tree head body : Region caps s} {m r p e}
    (run : program.run = .ok (result,tree))
    (epoch : tree.epochs = .sync head (inbox caps) (.last body))
    (silent : (head.reference b 0 0).events = [])
    (compiled : compileTemplate (fabric caps) program a = .ok (result,old))
    (env : Environment (caps := caps) e (head.reference b 0 0).cursor.cycles.toNat m r p)
    (start : RFEntry r.ext.board e.epoch)
    (support : Supported p.ext.board (body.reference b 0 0)) :
    let im := imagesOf old b
    ∃ pre post er ep u v w,
      (old.bind b).materialize.timing = .sync pre (inbox caps) (.last post) ∧
      0 ≤ (head.reference b 0 0).cursor.cycles ∧ 0 ≤ post.duration.value.cycles ∧
      post.cursor.value = (body.reference b 0 0).cursor ∧
      Reference r.ext.board p.ext.board b
        (e.epoch + post.origin.value.cycles) body v.ext.board w.ext.board er ep ∧
      MachineRTProgramRun (fabric caps) im (states m r p) (states u v w) ∧
      Leader (im 0) e post.duration.value.cycles.toNat m u ∧
      Worker (im 1) e post.duration.value.cycles.toNat r v v.ext.board er ∧
      Worker (im 2) e post.duration.value.cycles.toNat p w w.ext.board ep := by
  obtain ⟨_,plan,built,placed,code,_,_,bound⟩ := compileTemplate_sound compiled
  rw [run] at built
  cases built
  rw [epoch] at placed
  obtain ⟨h,q,sync,cold,ok⟩ := Program.sync_compiled placed
  obtain ⟨empty,carry,dt⟩ := Block.compile_quiet cold b silent
  rw [carry] at ok
  rw [← dt] at env
  have unused (i) : h.boards i = [] :=
    (Block.compile_placed cold i b).2.1.unused (by simp [empty])
  obtain ⟨ref,made,_⟩ := Block.compile_placed ok 0 b
  obtain ⟨lead,outR,outP,er,ep,reference,eff,resp⟩ := projectDevices ok start support
  obtain ⟨u,v,w,path,master,rwg,servo⟩ := coordinated code sync env
    (idle (Block.compile_placed cold 0 b).2.1 (unused 0))
    (idle (Block.compile_placed cold 1 b).2.1 (unused 1))
    (idle (Block.compile_placed cold 2 b).2.1 (unused 2))
    (idle made lead) eff.realize resp.realize
  have elapsed (a : Island (rack caps) s) (idle : a.boards 0 = []) :
      0 ≤ (a.bind b).duration.cycles := by
    have h := a.board_sound 0 b
    rw [idle] at h
    change -(a.origin.eval b).cycles ≤ (a.finish.eval b).cycles at h
    change 0 ≤ (a.origin.eval b).cycles + (a.finish.eval b).cycles
    omega
  have first := elapsed h (unused 0)
  rw [dt] at first
  have length : (Timing.ofIsland b q).duration.value.cycles = (q.bind b).duration.cycles := by
    change ((q.origin + q.finish).eval b).cycles = _
    rw [Time.eval_add]
    rfl
  have duration : (Timing.ofIsland b q).duration.value.cycles.toNat = span q b := by
    exact congrArg Int.toNat length
  have time := (bound b).2.1
  rw [sync] at time
  refine ⟨Timing.ofIsland b h,Timing.ofIsland b q,
    er,ep,u,v,w,time,first,length.symm ▸ elapsed q lead,congrArg (·.cursor) ref,
    ?_,path,?_,?_,?_⟩
  · rw [rwg.exit.state,servo.exit.state]
    exact reference
  · rw [duration]; exact master
  · rw [rwg.exit.state,duration]
    exact rwg
  · rw [servo.exit.state,duration]
    exact servo

open Barrier ImageReplay CommitLog
variable {B : Type} [BoardIO B] [Logged B] [Observer B] {im : Array Word}

structure Parked (im : Array Word) (s u : Straight.State B) (k : Nat) (tag : Fin 8192) : Prop where
  prefixRun : Fetch im s u
  armed : Armed u tag
  time : u.wallClock = s.wallClock+2+k+5
  data : u.ext.board = s.ext.board
  sent : u.ext.sent = s.ext.sent
  stack : Straight.Frame s u
  blocked : ∀ n, runImage im (n+1) u = none

private theorem parked {xs ys k tag} {x : Straight.State B}
    (w : Window im 0 (Straight.startup ++ xs ++ (park tag ++ ys)))
    (init : Straight.Launch x) (past : Fresh x)
    (sel : ∀ board : B, BoardIO.selector board scpAddr = scpAddr)
    (wait : Segment xs k x.ext.board x.ext.board (x.wallClock+2)) :
    ∃ u, Parked im x u k tag := by
  obtain ⟨v,a,next,q,_,clock,board,sent,f⟩ :=
    boot w (by rw [List.length_append];exact Nat.add_pos_left (show 0 < 5 by decide) _) init past wait
  have cap := next.room
  rw [List.length_append] at cap
  change v.pc+(5+ys.length) ≤ _ at cap
  obtain ⟨p,pre,armed,pc,t,b,h,g,_⟩ := park_run v tag q (by omega) (sel _)
  exact ⟨p,a.thenDo (next.take pre pc a.fresh b (arm_clean tag)).1,armed,by omega,b.trans board,h.trans sent,
    f.trans g,no_fetch armed.held im⟩


theorem compileTemplate_await {program : Builder (rack caps) {schema := s} α}
    {a b : Binding s} {result : α} {old : Shot (rack caps) s}
    {tree head body : Region caps s} {m : NodeState MasterExt}
    {r : NodeState (RwgExt caps)} {p : NodeState RspExt}
    (run : program.run = .ok (result,tree))
    (epoch : tree.epochs = .sync head (inbox caps) (.last body))
    (silent : (head.reference b 0 0).events = [])
    (compiled : compileTemplate (fabric caps) program a = .ok (result,old))
    (m0 : Straight.Launch m) (r0 : Straight.Launch r) (p0 : Straight.Launch p)
    (mf : Fresh m) (rf : Fresh r) (pf : Fresh p) :
    let im := imagesOf old b
    let k := (head.reference b 0 0).cursor.cycles.toNat
    ∃ u v w, MachineRTProgramRun (fabric caps) im (states m r p) (states u v w) ∧
      Parked (im 0) m u k 13 ∧ Parked (im 1) r v k 7 ∧ Parked (im 2) p w k 7 := by
  obtain ⟨_,plan,built,placed,code,_,_,_⟩ := compileTemplate_sound compiled
  rw [run] at built
  cases built
  rw [epoch] at placed
  obtain ⟨h,q,sync,cold,_⟩ := Program.sync_compiled placed
  obtain ⟨empty,_,dt⟩ := Block.compile_quiet cold b silent
  have unused (i) : h.boards i = [] :=
    (Block.compile_placed cold i b).2.1.unused (by simp [empty])
  have parkedAt {T : Type} [BoardIO T] [Logged T] [Observer T]
      (i : BoardId (rack caps)) (x : Straight.State T) (launch : Straight.Launch x) (past : Fresh x)
      (sel : ∀ data : T, BoardIO.selector data scpAddr = scpAddr) :
      ∃ u, Parked (imagesOf old b i) x u (head.reference b 0 0).cursor.cycles.toNat
        (if i = 0 then 13 else 7) := by
    obtain ⟨xs,ys,first,second,img,cap⟩ := layout_code (b := b) code sync i
    have win := window first second img cap
    have wait := idle (Block.compile_placed cold i b).2.1 (unused i) (x := x.ext.board)
      (time := x.wallClock+2) xs first
    rw [← dt]
    by_cases leader : i = 0
    · subst i
      simp only [sequence,startCode,↓reduceIte,resume,List.append_assoc] at win ⊢
      rw [← List.append_assoc Straight.startup xs] at win
      exact parked win launch past sel wait
    · simp only [sequence,startCode,leader,↓reduceIte,resume,List.append_assoc] at win ⊢
      rw [← List.append_assoc Straight.startup xs] at win
      exact parked win launch past sel wait
  obtain ⟨u,hm⟩ := parkedAt 0 m m0 mf (fun _ => rfl)
  obtain ⟨v,hr⟩ := parkedAt 1 r r0 rf (fun _ => rfl)
  obtain ⟨w,hp⟩ := parkedAt 2 p p0 pf (fun _ => rfl)
  exact ⟨_,_,_,fetchAll hm.prefixRun hr.prefixRun hp.prefixRun,hm,hr,hp⟩

open ProgramCFG CoreDefs

/-- A different valid mailbox tag can deposit data but cannot release
    this epoch. The monitored tag is 13 on the leader. -/
theorem other_mail {s : Master.State} (q : Barrier.Armed s 13) (tag : BitVec 20)
    (valid : tag.toNat < 8192) (other : tag ≠ 13) (t d : Nat) (a b : Word) (later : s.wallClock ≤ t) :
    ∃ u, receiveData s t tag a b d = some u ∧ u.holdAt = s.holdAt ∧
      u.pc = s.pc ∧ u.pendingResume = s.pendingResume ∧ u.ext.board = s.ext.board := by
  have neq : matchesMonitor (0x80000000 ||| BitVec.ofNat 32 (13 : Fin 8192).val)
      (tag.setWidth 32) = false := by
    unfold matchesMonitor
    change (true && ((13#20) == (tag.setWidth 32).extractLsb' 0 20)) = false
    simp [BitVec.extractLsb',Nat.mod_eq_of_lt (show tag.toNat < 4294967296 by omega)]
    exact Ne.symm other
  rw [← q.monitor] at neq
  simp [receiveData,valid,externalArrival,later,q.held,guard,settleTimer,q.idle,Id.run,pure,
    codedEvent,q.enabled]
  split
  · rename_i yes; exact False.elim (Bool.noConfusion (neq.symm.trans yes))
  · exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

def Mail (old : Shot (rack caps) s) (b : Binding s) (m : NodeState MasterExt)
    (r : NodeState (RwgExt caps)) (p : NodeState RspExt)
    (k : Nat) (body : Region caps s) (event : Option Input) : Prop :=
  let im := imagesOf old b
  match event with
  | none =>
    ∃ x y z, MachineRTProgramRun (fabric caps) im (states m r p) (states x y z) ∧
      Parked (im 0) m x k 13 ∧ Parked (im 1) r y k 7 ∧ Parked (im 2) p z k 7
  | some e =>
    ∃ pre post er ep u v z, (old.bind b).materialize.timing = .sync pre (inbox caps) (.last post) ∧
      Reference r.ext.board p.ext.board b
        ((e.arrival+e.release+16 : Nat) + post.origin.value.cycles) body v.ext.board z.ext.board er ep ∧
      MachineRTProgramRun (fabric caps) im (states m r p) (states u v z) ∧
      Leader (im 0) e post.duration.value.cycles.toNat m u ∧
      Worker (im 1) e post.duration.value.cycles.toNat r v v.ext.board er ∧
      Worker (im 2) e post.duration.value.cycles.toNat p z z.ext.board ep

/-- One external history for both the reference epoch and the three
    machine paths. Absence requires no RF continuation premise. -/
theorem compileTemplate_mail {program : Builder (rack caps) {schema := s} α}
    {a b : Binding s} {result : α} {old : Shot (rack caps) s}
    {tree head body : Region caps s} {m r p} (event : Option Input)
    (run : program.run = .ok (result,tree))
    (epoch : tree.epochs = .sync head (inbox caps) (.last body))
    (silent : (head.reference b 0 0).events = [])
    (compiled : compileTemplate (fabric caps) program a = .ok (result,old))
    (m0 : Straight.Launch m) (r0 : Straight.Launch r) (p0 : Straight.Launch p)
    (mf : Fresh m) (rf : Fresh r) (pf : Fresh p)
    (valid : ∀ e ∈ event, Environment (caps := caps) e (head.reference b 0 0).cursor.cycles.toNat m r p ∧
      RFEntry r.ext.board e.epoch ∧ Supported p.ext.board (body.reference b 0 0)) :
    Mail old b m r p (head.reference b 0 0).cursor.cycles.toNat body event := by
  cases event with
  | none => exact compileTemplate_await run epoch silent compiled m0 r0 p0 mf rf pf
  | some e =>
    obtain ⟨env,start,support⟩ := valid e rfl
    obtain ⟨a,b,er,ep,u,v,z,timing,_,_,_,ref,path,ex⟩ := compileTemplate_devices
      run epoch silent compiled env start support
    exact ⟨a,b,er,ep,u,v,z,timing,ref,path,ex⟩

end Pipeline.RTMQ.Host.Coherent
