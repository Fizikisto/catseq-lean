import Pipeline.RTMQ.Host.Coherent
import Conversion.CatSeqToRTMQ.Host.Requests

open CatSeq
namespace Pipeline.RTMQ.Host.Coherent
open RTMQ.Spec RTMQ.IR RTMQ.Lowering Template Source BoardSelection
variable {extra : List BoardDescriptor}
variable {caps : RwgCaps} {s : Schema}


def sourceAt (b : Binding s) (e : BoardSelection.Input (rfRack caps extra) s) : RF.InputAt (rfRack caps extra) s :=
  (e.1.1,e.1.2.eval b)

private theorem payload {k : BoardKind} {c d : RwgCaps}
    (hk : k = .rwg c) (hk' : k = .rwg d) (op : RwgOp) :
    cast (congrArg BoardOp hk') (cast (congrArg BoardOp hk.symm) op) = op := by
  subst k
  cases BoardKind.rwg.inj hk'
  rfl

private theorem emitGate {c : RfChan (rfRack caps extra)} (t : Time s) (on : Bool) (k : GateEntry)
    (h : c.board = rfId caps extra) (b : Binding s) (word : Capture s → ToneSpec) :
    RF.demand (caps := caps) word b (gate _ t c h on k) =
      (RF.due (s := s) (rfId caps extra) (t.eval b) (.rf c (.gate on k)),
        ⟨.pdmWrite (pdmValue c.port on),portMask c.port,[]⟩) := by
  have eq : (rfRack caps extra).boards[rfId caps extra].kind = .rwg c.caps :=
    (congrArg (fun j : BoardId (rfRack caps extra) => (rfRack caps extra).boards[j].kind) h.symm).trans c.kindEq
  exact Prod.ext (RF.due_eq _ _ _ _ _) (congrArg (fun x => RF.Intent.mk x (portMask c.port) [])
    (payload eq (d := caps) rfl _))

private theorem emitTone {c : RfChan (rfRack caps extra)} (t : Time s) (a : ToneOp (Expr {schema := s}))
    (h : c.board = rfId caps extra) (b : Binding s) (x : Capture s) (word : Capture s → ToneSpec)
    (lane : x.lane = c.sbg) :
    RF.demand (caps := caps) word b (BoardSelection.commit _ t c h a x 0) =
      (RF.due (s := s) (rfId caps extra) (t.eval b) (.rf c a),
        ⟨.rwgCommit (1 <<< c.port.val) 0 0 0,0,[(c.sbg,word x)]⟩) := by
  have eq : (rfRack caps extra).boards[rfId caps extra].kind = .rwg c.caps :=
    (congrArg (fun j : BoardId (rfRack caps extra) => (rfRack caps extra).boards[j].kind) h.symm).trans c.kindEq
  refine Prod.ext (RF.due_eq _ _ _ _ _) ?_
  change RF.Intent.mk _ 0 [(x.lane,word x)] = _
  rw [lane]
  have move {k : BoardKind} (hk : k = .rwg c.caps) (op : RwgOp) :
      @Eq.ndrec BoardKind (.rwg c.caps) BoardOp op _ hk.symm = cast (congrArg BoardOp hk.symm) op := by
    subst k
    rfl
  have shift := move eq (.rwgCommit (1 <<< c.port.val) 0 0 0)
  exact congrArg (fun v => RF.Intent.mk v 0 [(c.sbg,word x)])
    (shift.trans (payload eq (d := caps) rfl _))

theorem edit {es next st writes} (b : Binding s)
    (step : Step (rfId caps extra) {} st rest es next writes) (only : RFInput (rfId caps extra) es) :
    RF.Edit (rfId caps extra) b (rest.map (sourceAt b)) st.carry.facts (RF.lanes b st.carry)
      (sourceAt b es) next.carry.facts (RF.lanes b next.carry)
      (writes.map (RF.demand (caps := caps) (fun c => c.concrete b) b)) := by
  cases step with
  | away other => exact .skip other
  | call he =>
    obtain ⟨_,_,eq⟩ := only (by simp [owner,he])
    contradiction
  | device op he pre _ em =>
    rw [RF.clean_start st op] at pre
    cases pre
    rcases em with em|⟨keep,⟨_,resolved,role⟩,_,rfl,rfl⟩
    case inr =>
      obtain ⟨base,⟨cmd,u⟩,mem,tie,lane,ramp,_⟩ := role.covered
      obtain ⟨left,right,eq,first⟩ := CaptureRole.first mem (fun x => x.eval b)
      have same : u.eval b = _ := congrArg Duration.mk (sameDeadline_sound tie b)
      refine .anchor op he (Prod.ext rfl keep) resolved base ⟨cmd,left,right,?_,first,lane,ramp⟩
      rw [same] at eq
      exact eq
    obtain ⟨c,a,e⟩ := only (by simp [owner,he])
    cases e
    cases em with
    | ordinary _ _ h => contradiction
    | omitted skip =>
      obtain ⟨ch,p,x,eq,known,unchanged,clean⟩ := Op.omitted skip
      cases eq
      unfold BoardSelection.advance
      simp only [unchanged]
      exact .silent he known clean (Tone.omit_sound clean b)
    | port h on kind =>
      erw [List.map_singleton,emitGate]
      exact .gate he on kind rfl
    | @tone _ x h a keep compiled =>
      obtain ⟨lane,aligned,ok⟩ := RF.target (before := st.carry) b (after := _) (Prod.ext rfl keep) compiled
      have same : (sparse st.carry c x).lane = c.sbg := by
        unfold sparse
        cases st.carry.lanes[c.sbg]? <;> exact lane
      erw [List.map_singleton,emitTone _ _ _ _ _ _ same]
      have upd (v : Capture s) (m : BoardCarry (rfRack caps extra) s)
          (eq : m.lanes = st.carry.lanes.insert c.sbg v) :
          RF.lanes b m = RF.change (RF.lanes b st.carry) c.sbg (RF.axes b v) := by
        funext j
        simp only [RF.lanes,RF.change,eq,Std.TreeMap.getElem?_insert]
        split <;> simp_all
      rw (occs := .pos [2]) [upd (sparse st.carry c x) _ rfl]
      rw [aligned]
      exact .tone h a (Prod.ext rfl keep) ok


theorem requests {es last st ws} (b : Binding s)
    (h : Run (rfId caps extra) {} st es last ws) (only : ∀ e ∈ es, RFInput (rfId caps extra) e) :
    RF.Requests (rfId caps extra) b st.carry.facts (RF.lanes b st.carry)
      (es.map (sourceAt b)) (ws.map (RF.demand (caps := caps) (fun c => c.concrete b) b)) := by
  induction h with
  | done => exact .done
  | next one _ ih =>
    erw [List.map_append]
    exact .next (edit b one (only _ (.head _))) (ih fun e he => only _ (.tail _ he))

theorem rf_source {t : UserTrace (rfRack caps extra) {schema := s} (Time s)}
    {ws : List (RF.Write (rfRack caps extra) s caps)} {exit} (b : Binding s)
    (proj : BoardProjection (rfId caps extra) t {} ws exit)
    (only : ∀ e ∈ t.events.zipIdx, RFInput (rfId caps extra) e) :
    ∃ edits ordered, RF.Requests (rfId caps extra) b {} (fun _ => none) (t.eval b).events edits ∧
      List.Perm ordered edits ∧ RF.Timeline 0x1111 ordered (ws.map (RF.issue (fun c => c.concrete b) b))
        exit.physical.pdm := by
  obtain ⟨raw,last,run,delivery⟩ := proj.pdm (caps := caps) rfl
  have req := requests b run only
  have clean := run.sound (caps := caps) rfl (by simp [CleanLanes]) only
  obtain ⟨es,perm,rel⟩ := RF.delivered (word := fun c => c.concrete b) delivery clean b
  have times (xs : List (UserEvent (rfRack caps extra) {schema := s} × Time s)) (n : Nat) :
      (xs.zipIdx n).map (sourceAt b) = xs.map fun (e,t) => (e,t.eval b) := by
    induction xs generalizing n with
    | nil => rfl
    | cons e es ih => simp [sourceAt,List.zipIdx_cons,ih]
  rw [times] at req
  exact ⟨_,es,req,perm,rel⟩

end Pipeline.RTMQ.Host.Coherent
