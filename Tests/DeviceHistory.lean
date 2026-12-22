import Conversion.CatSeqToRTMQ.Schedule.Projection

namespace Tests.DeviceHistory
open CatSeq CatSeq.Source CatSeq.Template RTMQ.Spec RTMQ.IR

private abbrev rig : Rig :=
  ⟨#[⟨.master,1,fun _ => 2⟩,⟨.rwg .full,4,fun _ => 3⟩]⟩
private abbrev E := UserEvent rig {schema := Schema.empty}
private abbrev T := Time Schema.empty

private def project (i : BoardId rig) (edits : List (E × T)) :=
  projectBoard i ⟨.fixed 20·us,edits⟩ {}

private def ttl : Except String Unit := do
  let a : TtlOut rig := .master 0 rfl 0
  let b : TtlOut rig := .master 0 rfl 1
  let t : T := .fixed 1·us
  match project 0 [(.edge a true,.fixed 2·us),(.edge a false,t)] with
  | .error "out-of-order endpoint access" => pure ()
  | _ => throw "reversed direct projection"
  match project 0 [(.edge {a with lead := -4·ns} true,t)] with
  | .error "negative lead" => pure ()
  | _ => throw "negative path delay"
  discard (project 0 [(.edge a true,.fixed 2·us),(.edge b false,t)])
  let ([w],_) ← project 0 [(.edge a false,t),(.edge b true,t)] | throw "missing merged edit"
  let .ttlWrite mask value := (w.timed.payload : MasterOp) | throw "not TTL"
  let binding ← Schema.empty.bind []
  let matchesPins (m v : Word) := m == 3 && masked 0x81 m v == 0x82
  unless (w.issue.eval binding).cycles == 247 && matchesPins mask value do
    throw "wrong issue or latch"
  unless pinHistory binding 0 rfl w == [(247,false)] &&
      pinHistory binding 1 rfl w == [(247,true)] && (pinHistory binding 7 rfl w).isEmpty do
    throw "projected pin history"
  -- Keep the issue and instruction count. One corruption drops pin 0,
  -- the second rewrites both old levels, preserving even the mask.
  if matchesPins (mask &&& 2) value || matchesPins mask 1 then throw "payload mutation escaped"
  match project 0 [(.edge a false,t),(.edge a false,t)] with
  | .error "same-cycle pin collision" => pure ()
  | _ => throw "duplicate accepted"
  match project 0 [(.edge a true,t),(.edge {a with lead := 4·ns} false,.fixed 2·us)] with
  | .error "inconsistent physical calibration" => pure ()
  | _ => throw "inconsistent alias"

private def symbolic : Except String Unit := do
  let field : Field := ⟨"width",.duration 400·ns,.duration 2·us⟩
  let s ← Schema.create [field]
  let width ← s.duration "width"
  let pin : TtlOut rig := .master 0 rfl 8
  let p : MasterPulse rig := ⟨`Lab.gate,0,rfl,8,13,100,124⟩
  let rise : Time s := .fixed 1·us
  let check (events : List (UserEvent rig {schema := s} × Time s)) :=
    projectBoard (0 : BoardId rig) ⟨.fixed 5·us,events⟩ {}
  let pulse : UserEvent rig {schema := s} × Time s := (.widthCall p field width 0,rise)
  match check [pulse,(.edge pin true,.fixed 2·us)] with
  | .error "out-of-order endpoint access" => pure ()
  | _ => throw "missed a crossing with the falling edge"
  match check [(.edge pin false,.fixed 2·us),pulse] with
  | .error "out-of-order endpoint access" => pure ()
  | _ => throw "missed a reversed pulse start"
  discard (check [pulse,(.edge pin true,rise + width + .fixed 1·us)])

private def a : RfChan rig := .onPort 1 .full 0
private def b : RfChan rig := .onPort 1 .full 1
private def gate (c : RfChan rig) (on : Bool) : E := .device (.rf c (.gate on .ordinary))

private def switches (x y : RfChan rig) : Except String (List Word × Word) := do
  let (ws,exit) ← project 1 [(gate x true,.fixed 1·us),(gate y true,.fixed 2·us),
    (gate x false,.fixed 3·us),(gate y false,.fixed 4·us)]
  let history ← ws.mapM fun w => do
    let .pdmWrite value := (w.timed.payload : RwgOp) | throw "not PDM"
    return value
  return (history,exit.physical.pdm)

/-- A static set can run with an open port. A parked rebind carries a
stronger obligation that must survive selection and calibrated sorting. -/
private def earlierOpen : Except String Unit := do
  let set (ch : RfChan rig) (v : Amp) : E :=
    .device (.rf ch (.set (.lit 10·MHz) (.lit v) (.lit .zero) false))
  let edits (ch : RfChan rig) : List (E × T) :=
    [(set ch 0.25·FS,.fixed 2·us),(gate ch true,.fixed 1·us)]
  let (ordinary,exit) ← project 1 ((gate a false,.fixed 0·us) :: edits a)
  let binding ← Schema.empty.bind []
  unless ordinary.map (fun row => (row.desired.eval binding).cycles) == [0,250,500] &&
      exit.physical.pdm &&& portMask a.port == 0 do throw "static set with earlier open"
  let (_,entry) ← project 1 [(set a 0·FS,.fixed 0·us),(gate a false,.fixed 1·us)]
  let alias := {a with passFactor := 2,passPositive := by decide}
  let rows ← BoardSelection.selectAll entry 1 (edits alias).zipIdx
  unless rows.val.1.any (fun w => w.parked.getLsbD a.port.val) do throw "lost rebind obligation"
  match projectBoard (1 : BoardId rig) ⟨.fixed 5·us,edits alias⟩ entry with
  | .error "rebind requires a physically parked port" => pure ()
  | _ => throw "earlier opening escaped the physical rebind check"

/-- The two ports have different path leads. Their first and last
captures coincide. The middle edit on the delayed lane is silent. -/
private def calibratedMerge : Except String Unit := do
  let x := {a with sbgDelay := 60·ns}
  let set (ch : RfChan rig) (amp : Amp) : E :=
    .device (.rf ch (.set (.lit 10·MHz) (.lit amp) (.lit .zero) false))
  let patch : E := .device (.rf x (.update {}))
  let (groups,_) ← project 1 [(set x 0.25·FS,.fixed 1060·ns),(patch,.fixed 2060·ns),
    (set x 0.25·FS,.fixed 3060·ns),(set b 0.5·FS,.fixed 1·us),
    (set b 0.25·FS,.fixed 2·us),(set b 0.25·FS,.fixed 3·us)]
  let binding ← Schema.empty.bind []
  let trace (ch : RfChan rig) :=
    (groups.flatMap (ProjectedWrite.laneTrace binding ch.sbg)).map fun (tick,row) =>
      (tick,row.reloadA.elim row.ape (·.eval binding),row.ap0.eval binding)
  unless groups.length == 3 &&
      trace x == [(243,0xf1000000,0x20000),(743,0,0x20000)] &&
      trace b == [(243,0xf1000000,0x40000),(493,0xf1000000,0x20000),(743,0,0x20000)] do
    throw s!"calibrated lane order {trace x} {trace b}"

private def rf : Except String Unit := do
  let set : E := .device (.rf a (.set (.lit 10·MHz) (.lit 0.25·FS) (.lit .zero) false))
  let update : E := .device (.rf a (.update {amp? := some (.lit 0.25·FS)}))
  match project 1 [(gate a true,.fixed 2·us),(set,.fixed 1·us)] with
  | .error "out-of-order endpoint access" => pure ()
  | _ => throw "reversed PDM read"
  match project 1 [(update,.fixed 1·us)] with
  | .error "RF patch needs a known steady entry" => pure ()
  | _ => throw "unknown patch entry"
  match project 1 [(gate a true,.fixed 1·us),(gate a false,.fixed 1·us)] with
  | .error "conflicting same-port PDM commands" => pure ()
  | _ => throw "conflicting PDM writes"
  let ramp : E := .device (.rf a (.ramp (.both (.lit 12·MHz) (.lit 0.5·FS)) (.lit 5·us)))
  let stop : E := .device (.rf a .finish)
  let (writes,_) ← project 1 [(gate a true,.fixed 0·us),(set,.fixed 1·us),
    (update,.fixed 2·us),(set,.fixed 3·us),(ramp,.fixed 4·us),(stop,.fixed 9·us)]
  let [initial,full,live,last] := writes.flatMap (·.captures) | throw "full/patch selection"
  let binding ← Schema.empty.bind []
  unless writes.map (fun w => (w.desired.eval binding).cycles) == [0,250,750,1000,2250] &&
      initial.fte.extractLsb' 28 4 == 15 && initial.ape.extractLsb' 28 4 == 15 &&
      full.reloadF.any (fun x => x.eval binding == 0) &&
      full.reloadA.any (fun x => x.eval binding == 0) &&
      live.frequency.isSome && live.amplitude.isSome &&
      last.reloadF.any (fun x => (x.eval binding).getLsbD 29) &&
      last.reloadA.any (fun x => (x.eval binding).getLsbD 29) &&
      last.frequency.isNone && last.amplitude.isNone do throw "sparse control history"

def check : IO Unit := IO.ofExcept do
  ttl
  symbolic
  earlierOpen
  calibratedMerge
  let (forward,exit) ← switches a b
  let (backward,other) ← switches b a
  unless forward == [0x1110,0x1100,0x1101,0x1111] &&
      backward == [0x1101,0x1100,0x1110,0x1111] && exit == 0x1111 && other == exit do
    throw "PDM history collapsed to exit"
  rf

end Tests.DeviceHistory
