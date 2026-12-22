import Conversion.CatSeqToRTMQ.Control.LocalCall
import Conversion.CatSeqToRTMQ.Indexed.Dispatch
import RTMQ.Conversion.ScheduleToMachine.BoardPlan
import RTMQ.Assembly.Arithmetic

namespace CatSeq.Entry
open Source RTMQ RTMQ.IR RTMQ.Lowering RTMQ.Spec RTMQ.Assembly

/-- Concrete observations retain source order and their original call
identity until the ordinary point compiler consumes them. -/
inductive Observation (r : Rig) where
  | point (atTick : Int) (event : ProgramM.PointEvent r)
  | clobber (atTick : Int) (wires : List (WireEndpoint r))

/-- A register ABI invocation at the undated start of a frame launches
immediately. At a positive source time its body origin is a deadline. -/
def startAt (used tick : Nat) (t : Scheduling.CallTiming) : Except String Nat :=
  let start := (tick : Int) - t.origin - used
  if tick = 0 then .ok 0
  else if start < 0 then .error "entry deadline missed"
  else .ok start.toNat

theorem origin_exact (used tick : Nat) (t : Scheduling.CallTiming) (positive : tick ≠ 0)
    (ok : startAt used tick t = .ok start) :
    (used : Int) + start + t.origin = tick := by
  simp [startAt, positive] at ok
  split at ok <;> simp_all <;> omega

/-- Serial launches at an undated cursor share the same calendar with
dated work. Only earlier serial blocks contribute to immediateOffset. -/
structure BoundCall (r : Rig) where
  tick : Nat
  immediateOffset : Nat
  service : LocalCall.Service r

def BoundCall.reservation (call : BoundCall r) (used : Nat) :
    Except String IslandScheduler.Transfer := do
  let t := call.service.abi.timing
  if call.tick > 0 && !call.service.abi.entry.uniform then throw "non-uniform loop phase at timed CALL"
  let start ← startAt used call.tick t
  return ⟨start + call.immediateOffset,t.release⟩

/-- Relate an accepted control reservation to both the calibrated
source deadline and the first legal continuation. -/
theorem BoundCall.reserved {c : BoundCall r} {used : Nat} {dst : IslandScheduler.Transfer}
    (ok : c.reservation used = .ok dst) :
    let t := c.service.abi.timing
    (c.tick = 0 → dst.start = c.immediateOffset) ∧
    (c.tick ≠ 0 → c.service.abi.entry.uniform ∧
      (used : Int) + dst.start + t.origin = (c.tick : Int) + c.immediateOffset) ∧
    dst.width = LocalCall.completion c.service.abi.entry.inputs.length c.service.cost c.service.abi.entry.outputs.length ∧
    (∀ target tail pad, Scheduling.TimeBoundary.deadline.plan target (dst.start+dst.width) tail =
      some pad ↔ dst.start + t.release + pad + tail = target) ∧
    (∀ kind : Scheduling.TimeBoundary, kind ≠ .deadline → ∀ target tail pad,
      kind.plan target (dst.start+dst.width) tail = some pad ↔
      dst.start + t.release + pad + tail = max target (dst.start + t.release + tail)) := by
  unfold reservation at ok
  dsimp only at ok ⊢
  split at ok
  · contradiction
  rename_i good
  cases h : startAt used c.tick c.service.abi.timing with
  | error e => rw [h] at ok;contradiction
  | ok start =>
    rw [h] at ok
    cases ok
    refine ⟨?_,?_,c.service.occupancy,
      fun _ _ _ => Scheduling.deadline_iff ..,fun _ e _ _ _ => Scheduling.drain_earliest e ..⟩
    · intro now
      simp [startAt,now] at h
      simp [h]
    · intro positive
      have := origin_exact used _ _ positive h
      simp [Nat.pos_of_ne_zero positive] at good
      refine ⟨good,?_⟩
      dsimp only
      omega

/-- Keep logical time in epoch coordinates between spans. The point
compiler uses span-relative clocks, including negative offsets. -/
private def translate (times : EndpointMap r Anchor) (offset : Int) : EndpointMap r Anchor :=
  times.entries.fold (fun acc (key,t) => acc.insert key ⟨t.b + offset⟩) {}

/-- The frame saves the link at STK+32 and arguments above it before
entering the TTL body. All mask loads must remain in fixed scratch.
No other TCS writer or stack adjustment belongs to this body. -/
def maskSlot (dst : Reg) := CallABI.maskPairs.any fun x => dst == x || dst == x+1

def ttlScratch : Instr → Bool
  | .glo dst _ | .ghi dst _ => maskSlot dst
  | .chi dst _ | .clo dst .. | .amk dst .. => dst != stkAddr
  | _ => false

theorem scratch_separated (s : CoreState) (dst live : Reg)
    (ok : maskSlot dst) (frame : fixedGprLimit ≤ live.toNat)
    (saved : tcsIndex s live false = some j) :
    tcsIndex s dst true ≠ some j := by
  have lt : dst.toNat < fixedGprLimit := by
    simp [maskSlot,CallABI.maskPairs] at ok
    rcases ok with (h|h)|(h|h)|(h|h)|h|h <;> subst dst <;> decide
  simp [tcsIndex,lt]
  simp [tcsIndex,Nat.not_lt.mpr frame,bind,Option.bind] at saved
  split at saved <;> simp_all <;> split at saved <;> simp_all <;> omega

/-- Returning spans have a symbolic origin and a reserved transfer.
Running spans already have a fixed cursor and a caller history. -/
inductive Span (r : Rig) : Type → Type where
  | returning {ps} {region : Block r (arguments ps)} (label : String)
      (plan : ControlIR.Timed region) (args : Array Reg) : Span r (Nat × Nat × Wiring r)
  | running (used target : Nat) (rows : Array (Observation r)) (calls : Array (BoundCall r))
      (spent : Nat) (history : EndpointHistory r Anchor) : Span r (Nat × EndpointHistory r Anchor)

/-- The only scheduled bridge into local control. The surrounding frame
owns the prefix and the return convention. -/
def placeSpan (i : BoardId r) {α : Type} : Span r α → Code α
  | .returning label segment args => do
    let b ← liftM (Template.Schema.empty.bind [])
    let ((p,claims),_) ← liftM ((projectFixed b label segment {} true).run [])
    unless p.branch.isNone && p.selected.all (fun (_,a) =>
        a.board == i && (a.command matches .ttl _ (.literal _))) do
      throw "unsupported entry effect or timing scope"
    let inputs : Fin 9 ← if h : args.size < 9 then pure ⟨args.size,h⟩ else throw "local argument window exceeded"
    let placed ← liftM (RTDefinition.PreparedSlice.place (kind := fun _ : Unit => r.boards[i].kind)
      .registerTtl p [] [⟨(),.port i {} (some inputs)⟩])
    let [⟨_,slice⟩] := placed.slices | throw "expected one service"
    let #[block] := slice.fn.blocks | throw "expected one service block"
    let #[span] := slice.regions | throw "expected one service span"
    unless slice.fn.leaf && block.params == inputs && args.all (fixedGprLimit ≤ ·.toNat) do
      throw "invalid returning TTL frame"
    let some code := LocalTiming.allocate slice.fn {} block.body | throw "invalid service allocation"
    unless code.cycles == span.finish do throw "service allocation disagrees with placement"
    unless code.words.all ttlScratch do throw "returning TTL clobbers its frame"
    emit code.words.toList
    return (span.finish,span.lead,claims.wiring)
  | .running used target rows calls spent history => do
    let transfers ← liftM (calls.mapM (·.reservation used))
    let width := target - used
    let b ← liftM (Template.Schema.empty.bind [])
    let base : Int := spent + used
    let action : CompileM r (EndpointHistory r Anchor) := do
      modify fun s => {s with rf.wiring := history.wiring, latest := translate history.latest (-base)}
      for row in rows do
        match row with
        | .point tick event =>
          let t : Duration := ⟨tick - used⟩
          -- ControlIR requires projection for RF. Local frames cannot forward ramp bases.
          CompileM.Core.offset t (ProgramM.dispatch b t [] event)
        | .clobber tick wires =>
          -- Identical exit convention to CompileM.runContract. Keep this
          -- effect between its source neighbors, separate from the transfer.
          CompileM.Core.offset ⟨tick - used⟩ (CompileM.Internal.invalidate wires)
      CompileM.Core.wait ⟨width⟩
      let s ← get
      return ⟨s.rf.wiring,translate s.latest base⟩
    let env : RTProgramCompiler.RigEnv r := fun _ => {callerWidth := RegisterWindow.driverWidth}
    let (next, .island m, ⟨env,cache⟩) ← liftM (action.elaborateForLink env (some i))
      | throw "expected one scheduled control span"
    for j in List.finRange r.boards.size do
      unless j == i || (m.sites j).isEmpty do throw "remote scheduled edge"
    let lead := m.lead + (m.logicalDuration.b - width)
    unless lead == 0 do throw "entry deadline missed"
    let some lib := RTProgramCompiler.resolveLibrary (env i) (cache i) 0
      | throw "invalid control span library"
    let (_,placed,_) ← liftM ((IslandScheduler.schedulePrefix .loopFixed3Word m i
      (fun _ => some ((),lib.callTarget?)) transfers).mapError
      (IslandScheduler.diagnose m i))
    let id := (← get).localGroups.size
    unless lib.blocks.isEmpty do
      modify fun s => {s with localGroups := s.localGroups.push ⟨"span",lib.blocks,lib.stack.peakSpan⟩}
    for (pieces,dst) in placed.finish [] do
      let words := pieces.flatMap (·.emit 0)
      unless words.length ≤ ichCapacity do throw "timed span exceeds entry capacity"
      emit words
      match dst with
      | none => pure ()
      | some (.inr index) =>
        let some call := calls[index]? | throw "unbound local transfer"
        call.service.emit
      | some (.inl call) =>
        let site ← here
        modify fun s => {s with localCalls := (site,id,call.entry) :: s.localCalls}
        finish (.call call.entry (site+1))
    return (used + placed.occupied.b,next)

end CatSeq.Entry
