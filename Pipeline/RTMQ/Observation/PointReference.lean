import Pipeline.RTMQ.Observation.PointTiming
import Pipeline.RTMQ.Host.Devices
namespace Pipeline.RTMQ.Point
open CatSeq CatSeq.Source CatSeq.Template RTMQ.Spec RTMQ.IR RTMQ.Lowering
open Host.Coherent IslandScheduler ImageReplay CommitLog
variable {caps : RwgCaps} {k : BoardKind} {shift base t : Nat}

open Conversion.CatSeqToRTMQ.Host BoardSelection Rwg CalendarProof
variable {es : Events caps} {gs : List Switch} {ds : List SetDac}
    {zero : Int} {x y : RwgState caps} {prior : Word} {er : List ImageReplay.Event}

def Switch.intent (g : Switch) : RF.Intent :=
  ⟨.pdmWrite (pdmValue g.port g.enabled),Source.portMask g.port,[]⟩

def intents (gs : List Switch) := gs.map (fun g => (g.tick,g.intent))

/-- Drop the Point effect parameter only for the three supported constructors. -/
inductive Shared : Events caps → List (RF.InputAt (rack caps) Schema.empty) → Prop where
  | done : Shared [] []
  | device {op : Op (rack caps) (Expr {schema := Schema.empty})} {t} {xs : Events caps} {ys}
      (tail : Shared xs ys) : Shared ((.device op,t)::xs) ((.device op,t)::ys)
  | stamp {t n} {xs : Events caps} {ys}
      (tail : Shared xs ys) : Shared ((.stamp n,t)::xs) ((.stamp n,t)::ys)

theorem Commands.shared (c : Commands es gs ds) (px : RspState)
    (facts : Facts (rack caps) {schema := Schema.empty}) :
    ∃ inputs, Shared es inputs ∧ RF.Requests (rfId caps _) Schema.empty.lowerBinding facts
      (fun _ => none) inputs (intents gs) ∧ Response.Requests px inputs (analogs ds) := by
  induction c generalizing facts with
  | done => exact ⟨_,.done,.done,.nil⟩
  | @gate l t v _ _ _ _ ih =>
    let op : DeviceOp (rack caps) Schema.empty := .rf l.rf (.gate v)
    obtain ⟨inputs,h,r,p⟩ := ih (op.transfer facts).1
    refine ⟨_,.device h,?_,.skip (by intro h;cases h) p⟩
    have act := RF.Edit.gate (rest := inputs) (b := Schema.empty.lowerBinding) (facts := facts)
      (c := l.rf) (t := t) (xs := fun _ => none) (after := (op.transfer facts).1)
      (i := rfId caps _) rfl v .ordinary rfl
    have stamp : RF.due (rfId caps _) t op = t.cycles := by
      change t.cycles-0-0-0 = _
      omega
    have result := RF.Requests.next act r
    erw [stamp] at result
    exact result
  | analog _ ih =>
    obtain ⟨inputs,h,r,p⟩ := ih facts
    exact ⟨_,.device h,.next (.skip (by intro h;cases h)) r,.localWrite rfl .dac p⟩
  | stamp _ ih =>
    obtain ⟨inputs,h,r,p⟩ := ih facts
    exact ⟨_,.stamp h,.next (.skip (by intro h;cases h)) r,.skip (by intro h;cases h) p⟩


theorem GateExecution.Gates.history (h : GateExecution.Gates zero prior gs x y er)
    (initial : x.pdm = prior &&& 0x7777) :
    ∃ slots w, RF.Timeline prior (intents gs) slots w ∧
      slots.map RF.Issue.cycle = gs.map Switch.tick ∧ (∀ slot ∈ slots, slot.bank = []) ∧
      Sampled x y er ∧ y.marks = x.marks ∧ y.pdm = w &&& 0x7777 ∧ y.tones = x.tones ∧
      er = render caps zero x.marks x.tones (slice x.tones) slots := by
  induction h with
  | done => exact ⟨_,_,.nil,rfl,by simp,.refl _,rfl,initial,rfl,rfl⟩
  | @next v s y events g gs _ ih =>
    obtain ⟨slots,w,trace,cy,empty,sampled,marks,pdm,tones,obs⟩ := ih rfl
    have one : RF.Combines v [g.intent] (.pdmWrite (g.write v)) (g.write v) := by
      apply RF.Combines.gate
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨_,rfl,RF.masked ..⟩
    refine ⟨_,_,.cons (t := g.tick) (by simp) one trace,by rw [List.map_cons,cy];rfl,
      List.forall_mem_cons.mpr ⟨rfl,empty⟩,⟨sampled.ttl,sampled.owned,?_⟩,marks,pdm,tones,?_⟩
    · exact fun p i hi => sampled.lanes p i hi
    · rw [obs];rfl

theorem GateExecution.Gates.reference {inputs : List (RF.InputAt (rack caps) Schema.empty)}
    (h : GateExecution.Gates zero x.pdm gs x y er) (initial : x.pdm = 0x1111)
    (req : RF.Requests (rfId caps _) Schema.empty.lowerBinding {} (fun _ => none) inputs (intents gs))
    (order : gs.Pairwise (fun x y => x.tick < y.tick))
    (nonneg : ∀ t ∈ gs.map Switch.tick, 0 ≤ zero+t) :
    RFHistory x Schema.empty.lowerBinding zero inputs y er := by
  obtain ⟨slots,w,trace,cy,empty,sampled,marks,pdm,tones,obs⟩ := h.history (by rw [initial];rfl)
  have distinct : ∀ v ∈ slots, (v.bank.map Prod.fst).Nodup := fun v hv => by rw [empty v hv];exact .nil
  refine ⟨_,_,_,_,req,.refl _,trace,?_,?_,distinct,?_,?_,?_,sampled,marks,pdm,?_,obs⟩
  · apply (List.pairwise_map (f := RF.Issue.cycle) (R := (· < ·))).mp
    rw [cy,List.pairwise_map];exact order
  · intro v hv
    exact nonneg _ (cy ▸ List.mem_map_of_mem hv)
  · intro v hv a ha
    rw [empty v hv] at ha
    contradiction
  · rw [obs];exact applied _ _ _ trace distinct
  · rw [obs];exact fun p i hi z => live_history _ _ _ p i hi _ z slots
  · have idle : slots.foldl updateTable (slice x.tones) = slice x.tones := by
      clear cy obs trace distinct
      induction slots with
      | nil => rfl
      | cons a as ih =>
        rw [List.foldl_cons,updateTable,empty a (.head _)]
        exact ih (fun v hv => empty v (.tail _ hv))
    rw [tones,idle]
    ext i j
    simp [snapshot,slice]


theorem Commands.reference {cursor n origin : Nat} {duration : Int} {px py : RspState} {ep}
    (c : Commands es gs ds) (order : Ordered gs ds) (time : Timing.Span gs ds duration origin n)
    (initial : x.pdm = 0x1111)
    (gates : GateExecution.Gates ((cursor:Int)+origin) x.pdm gs x y er)
    (obs : Response.Observed ((cursor:Int)+origin) (Response.view px) (analogs ds) (Response.view py) ep) :
    ∃ inputs, Shared es inputs ∧ RFHistory x Schema.empty.lowerBinding ((cursor:Int)+origin) inputs y er ∧
      Response.Reference px ((cursor:Int)+origin) inputs py ep := by
  obtain ⟨inputs,h,r,p⟩ := c.shared px {}
  obtain ⟨_,lo,hi,_⟩ := (time.origin_le _).mp (Int.le_refl _)
  refine ⟨_,h,gates.reference initial r order.rf (fun a ha => by have := lo a ha;omega),
    _,_,p,.refl _,List.pairwise_map.mpr order.dac,?_,obs⟩
  intro a ha
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
  have := hi d.tick (List.mem_map_of_mem hd)
  dsimp
  omega

end Pipeline.RTMQ.Point
