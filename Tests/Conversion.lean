import Pipeline.RTMQ

namespace Tests.Conversion
open CatSeq CatSeq.Source CatSeq.Template RTMQ.Spec RTMQ.IR RTMQ.Lowering IslandChecker

private abbrev rack : Rig :=
  ⟨#[⟨.master, 4, fun pin => match pin with | 0 => 7 | 1 => 9 | _ => 80⟩,
     ⟨.rwg .full, 2, fun _ => 6⟩]⟩

private def pin (n : Fin 32) : TtlOut rack :=
  {(TtlOut.master 0 rfl n : TtlOut rack) with lead := 12·ns}
private def marker : TtlOut rack := .rwg 1 .full rfl 0
private def rf : RfChan rack := .onPort 1 .full 0

private def inputs (env : RTProgramCompiler.RigEnv rack) : RigInput rack
  | ⟨0,_⟩ => ⟨(env 0).functions,{rsm := 4, ext.board := {}},0⟩
  | ⟨1,_⟩ => ⟨(env 1).functions,{rsm := 4, ext.board.markOwned := 0},0⟩

private def pulses (w : Duration) : Sequence rack := do
  wait 400·ns
  par
  | (pin 0).pulse w
  | wait 8·ns
    (pin 1).pulse w
  | wait 80·ns
    (pin 2).pulse w
  | marker.pulse w

rtdef edgeCall (w : Duration) := do
  pulses w

private def sweep : Sequence rack := do
  rf.set 1·MHz 0.05·FS
  wait 1·us
  rf.ramp 2·MHz 0.1·FS 2·us
  wait 1·us

rtdef swept := do
  sweep

private def edges (trace : List ObsEvent) :=
  trace.reverse.map fun e => (e.cycle,e.value.toNat)

-- The 12 ns path contributes 3 ticks. 100-3-4-7 and 102-3-4-9
-- coincide at 86. Pin 2, commanded last, issues first at 120-3-4-80.
private def expect (start width : Nat) (master worker : List ObsEvent) : Except String Unit := do
  let rise := start + 33
  let both := start + 86
  let mark := start + 92
  unless edges master == [(rise,4),(both,7),(rise+width,3),(both+width,0)] &&
      edges worker == [(mark,1),(mark+width,0)] do
    throw s!"unexpected physical edges {edges master} {edges worker}"

private def ttl (w : Duration) (viaCall : Bool) (images : BoardId rack → Array Word) : Except String Unit := do
  let p : ProgramM rack Unit := if viaCall then call (edgeCall w) () else pulses w
  let (_, .island m, env) ← (ProgramM.lower p).runRTProgram | throw "missing TTL island"
  let some scan := checkPoint .loopFixed3Word m (inputs env) | throw "TTL replay"
  expect (if viaCall then ptrJumpCycles else 0) w.cycles.toNat
    (scan.runAt 0 rfl).2.exit.ext.board.trace (scan.runAt 1 rfl).2.exit.ext.board.trace

  unless viaCall do
    for i in List.finRange 2 do
      let ref := (scan.runAt i rfl).1
      let actual := images i
      ImageReplay.compare _ ref actual ((inputs env) i).entry (ref.size + actual.size)

private def host : Except String Unit := do
  let s ← Schema.create [⟨"width", .duration 1·us, .duration 2·us⟩]
  let Γ : Source.Scope := {schema := s}
  let w ← Expr.parameter Γ "width" .duration
  let p : Builder rack Γ Unit := do
    wait 400·ns
    par
    | (pin 0).pulseFor w
    | wait 8·ns
      (pin 1).pulseFor w
    | wait 80·ns
      (pin 2).pulseFor w
    | marker.pulseFor w
  let (_, schedule) ← Builder.prepare p 0 rfl
  let bind := fun width => s.bind [("width",.duration width)]
  let mut shot ← Pipeline.RTMQ.Host.compile schedule (← bind 1·us)
  for width in [1·us,1.5·us,2·us,1·us] do
    shot := (shot.bind (← bind width)).materialize
    let rows := (renderSchedule schedule shot.binding).splitOn "\n"
    let stop := width.cycles + 120
    unless rows.head? == some s!"epoch=0 origin=0 cursor={stop} finish={stop}" &&
        rows.contains "source ttl level=true tick=100 board=0 channel=0 offset=86" &&
        rows.contains "source ttl level=true tick=102 board=0 channel=1 offset=86" &&
        rows.contains "packet board=0 offset=86 start=86 issue=86 words=[416362499]" &&
        rows.any (·.startsWith s!"packet board=0 offset={width.cycles + 86} ") &&
        (rows.filter (·.startsWith "packet ")).length == 6 do
      throw "lost binding, calibrated tie or merged packet in pass trace"
    let .last t := shot.timing | throw "unexpected epoch"
    unless t.cursor.value == width + 480·ns do throw "pulse cursor"
  -- Compare the restored image to the fixed inline and CALL fixtures.
  for viaCall in [false,true] do
    ttl 1·us viaCall fun i => shot.boards[i].2.data

private def radio (viaCall : Bool) : Except String Unit := do
  let p : ProgramM rack Unit := do
    rf.on
    wait 1·us
    if viaCall then call swept () else sweep
  let (_, .island m, env) ← (ProgramM.lower p).runRTProgram | throw "RF island"
  let some scan := checkPoint .loopFixed3Word m (inputs env) | throw "RF replay"
  let ⟨im,cert⟩ := scan.runAt 1 rfl
  let mut state : State (.rwg .full) := (inputs env 1).entry
  let mut captures := []
  let mut previous : Option Instr := none
  let mut zeros := []
  for _ in [:cert.fetches] do
    let some op := im[state.pc]?.bind decode | throw "bad instruction"
    if let (some (.chi a 0), .clo b 0 .next) := (previous,op) then
      if a == b then zeros := a :: zeros
    previous := some op
    let some next := fetchStep im state | throw "bad fetch"
    if next.ext.board.trace.length > state.ext.board.trace.length then
      let some row := next.ext.board.captured[0] | throw "missing SBG 0"
      if captures.length == 2 then
        unless row[1].getLsbD 29 && row[6].getLsbD 29 &&
            zeros.contains ft1Addr && zeros.contains ap1Addr do throw "missing slope reload"
      captures := (state.wallClock,row[2].toNat,row[3].toNat,row[7].toNat,row[8].toNat) :: captures
      zeros := []
    state := next
  -- Word values frozen from the pre-migration machine replay. Each row
  -- records the issue tick, FT0, FT1, AP0 and AP1 on the same SBG.
  unless captures.reverse == [(251,17179869,0,26214,0),
      (501,17179869,1125899907,26214,429507),(1001,34359738,0,52429,0)] do
    throw s!"unexpected RF capture sequence {captures.reverse}"

rtdef sample := do
  wait 400·ns
  let value ← Builder.readGpioInput (0 : BoardId rack)
  wait 400·ns
  return value

-- The input is the low eight bits of the clock. Subtract skew (4)
-- exactly once, with no pin 0 output delay (7).
private def gpio : Except String Unit := do
  let (bodies,_) ← (sample.projectedBodies).run {}
  let [⟨⟨0,_⟩,f,_⟩] := bodies | throw "sample on wrong board"
  let some lib := compileRTFunc #[f] 2 0 0 | throw "sample compilation"
  let some code := lib.functions[0]? | throw "missing sample"
  let client : Array LinkBlock := #[⟨[],.call 2 1⟩,⟨[],.haltHold⟩]
  let some (symbols,im) := linkProgram (client ++ lib.blocks) | throw "sample link"
  let some pc := symbols.entryPc[2]? | throw "missing sampler PC"
  let s : State .master := {rsm := 4,ext.board := {
    dio := #v[255,0,0,0],extTtlIn := fun t => BitVec.ofNat 32 t}}
  let some cert := checkFunctionCall im pc code s 0 (fun _ _ => true) | throw "sample replay"
  unless returnValues code.signature.outputs cert.exit == [BitVec.ofNat 32 (ptrJumpCycles + 96)] do
    throw "GPIO sample used output calibration"

private def rejected : Except String Unit := do
  -- The issues coincide at an 8 ns separation only. A range reaching
  -- 12 ns cannot be compiled as one masked write.
  let s ← Schema.create [⟨"gap",.duration 8·ns,.duration 12·ns⟩]
  let gap ← s.duration "gap"
  let p : UserBlock rack {schema := s} :=
    .seq (.emit (.edge (pin 0) true)) (.seq (.wait gap) (.emit (.edge (pin 1) true)))
  let .error why := (Program.compile (r := rack) 0 rfl (.last (.stage "crossing" p))) | throw "merged a tie at just one endpoint"
  unless why.contains "[crossing]" && why.contains "crossing deadlines" do throw why
  let collision : UserBlock rack {schema := s} :=
    .seq (.emit (.edge (pin 0) true)) (.emit (.edge (pin 0) false))
  let .error why := collision.compile | throw "accepted simultaneous incompatible writes"
  unless why.contains "same-cycle pin collision" do throw why

private abbrev rspRack : Rig :=
  ⟨#[⟨.master,0,fun _ => 0⟩,⟨.rsp,0,fun _ => 0⟩]⟩

private def servo : ServoOut rspRack := ⟨1,rfl,0,0x80000⟩
private def dac : DacOut rspRack := ⟨1,rfl,3,0⟩

private def effects : Sequence rspRack := do
  wait 1·us
  dac.set 137
  wait 1·us
  servo.pidStart
  wait 1·us
  servo.pidHold
  wait 1·us
  let flags : RspControl rspRack := ⟨1,rfl⟩
  flags.setAdc 0x123 -- EXT_ADC retains only mask 0xfff00003.
  wait 1·us
  flags.setDds 8
  wait 1·us

private def rspEffects : Except String Unit := do
  let p : Builder rspRack {schema := Schema.empty} Unit := effects
  let (_, schedule) ← Builder.prepare p 0 rfl
  let image ← Pipeline.RTMQ.Host.compile schedule (← Schema.empty.bind [])
  let (_, .island m,env) ← (ProgramM.lower (effects : ProgramM rspRack Unit)).runRTProgram
    | throw "missing RSP island"
  let boards : RigInput rspRack := fun
    | ⟨0,_⟩ => ⟨(env 0).functions,{rsm := 4, ext.board := {}},0⟩
    | ⟨1,_⟩ => ⟨(env 1).functions,{rsm := 4, ext.board := {}},0⟩
  let some scan := checkPoint .loopFixed3Word m boards | throw "RSP replay"
  let ⟨ref,run⟩ := scan.runAt 1 rfl
  let actual := image.boards[1].2.data
  ImageReplay.compare .rsp ref actual (boards 1).entry (ref.size + actual.size)
  unless edges run.exit.ext.board.trace == [(250,137),(500,1),(750,0),(1000,3),(1250,8)] do throw s!"RSP timing {edges run.exit.ext.board.trace}"
  let bad : Builder rspRack {schema := Schema.empty} Unit := servo.pidHold
  let .error "board 1: hold requires a sampling channel" := Builder.prepare bad 0 rfl
    | throw "idle RSP HOLD not rejected"
  let control (after : Builder rspRack {schema := Schema.empty} Unit) :
      Builder rspRack {schema := Schema.empty} Unit := do
    servo.pidStart
    waitTrigger {board := 0, source := .gpio 0}
    after
  if (Builder.prepare (control (servo.pidConfig [⟨.offset,9⟩] 0)) 0 rfl).isOk then
    throw "cut reset an active RSP lane"
  discard (Builder.prepare (control servo.pidHold) 0 rfl)

def check : IO Unit := IO.ofExcept do
  rspEffects
  host
  gpio
  rejected
  radio false
  radio true
  let p : Builder rack {schema := Schema.empty} Unit := do
    rf.on
    wait 1·us
    sweep
  let (_,schedule) ← Builder.prepare p 0 rfl
  let host ← Pipeline.RTMQ.Host.compile schedule (← Schema.empty.bind [])
  let point : ProgramM rack Unit := do
    rf.on
    wait 1·us
    sweep
  let (_, .island m,env) ← (ProgramM.lower point).runRTProgram
    | throw "empty-schema point"
  let some scan := checkPoint .loopFixed3Word m (inputs env) | throw "concrete RF point"
  let ref := (scan.runAt 1 rfl).1
  let actual := host.boards[1].2.data
  ImageReplay.compare _ ref actual (inputs env 1).entry (ref.size + actual.size)

end Tests.Conversion
