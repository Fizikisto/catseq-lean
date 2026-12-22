import Pipeline.RTMQ
import RTMQ.Replay.ImageReplay

namespace Tests.SampledRamp
open CatSeq RTMQ.IR RTMQ.Spec RTMQ.Lowering

private abbrev rack (c : RwgCaps) : Rig := ⟨#[⟨.rwg c, 0, fun _ => 0⟩]⟩

private def f1 : RfChan (rack .f1) := .onPort 0 .f1 0 (ampRampCapable := false)
private def linear : RfChan (rack .f1S) := .onPort 0 .f1S 0
private def cubic : RfChan (rack .f16MSP) := .onPort 0 .f16MSP 0

private def setup (ch : RfChan r) (a : Amp) : ProgramM r Unit := do
  ch.on
  wait 1·us
  ch.set 1·MHz a 0.25·turn
  wait 1·us

private abbrev Capture := Nat × Vector Word 11

private def replay {c : RwgCaps} (ch : RfChan (rack c)) (a : Amp) (dt : Duration)
    (body : ProgramM (rack c) Unit) : Except String (Array Word × List Capture) := do
  let program : ProgramM (rack c) LogicalPosition := do
    setup ch a
    par
    | body
    | wait (dt - 4·ns)
    let pos ← currentPosition
    wait 1·us
    return pos
  let action : CompileM (rack c) _ := ProgramM.lower program
  let (pos, .island m, env) ← action.runRTProgram | throw "expected a single ramp island"
  unless pos.time == 2·us + dt && m.logicalDuration.eval 0 == (3·us + dt).cycles.toNat do
    throw "ramp cursor, join or island end drifted"
  let plan ← (IslandScheduler.prepareDetailed .loopFixed3Word m 0 (env 0).functions 0 0).mapError (·.render)
  let machine : ImageReplay.Machine (.rwg c) := {rsm := 4, ext.board.markOwned := 0}
  let some ⟨image, _⟩ := IslandChecker.check plan 0 machine | throw "ramp failed island check"
  let trace ← ImageReplay.replay (.rwg c) image machine (image.size + 1)
  let caps := trace.events.toList.filterMap fun e => match e.output with
    | .capture 0 lanes => some (e.cycle, lanes[0]!)
    | _ => none
  let (initial, _) :: rest := caps | throw "missing initial tone"
  return (image, rest.map fun (t, rows) => (t - (initial + 250), rows))

private def checkSteps : Except String Unit := do
  let start := 0.120776·FS
  let target := 0.030000·FS
  let (_, rows) ← replay f1 start 8533·us (f1.rampAmp target 8533·us (maxStep := 100·us))
  unless rows.length == 86 do throw s!"expected 86 steps, got {rows.length}"
  let mut last := 0
  let mut prev := start.toAp0.toNat
  for (t, lane) in rows do
    unless t - last == 24805 || t - last == 24806 do throw s!"step width at {t} after {last}"
    let code := lane[7].toNat
    unless target.toAp0.toNat ≤ code && code < prev && lane[6].extractLsb' 25 3 == 0 &&
        lane[0] == (0.25·turn).toPof.zeroExtend 32 && some lane[2] == (1·MHz).toFtw? do
      throw s!"invalid F1 sample at {t}"
    last := t
    prev := code
  unless last == 2133250 && prev == target.toAp0.toNat do throw "F1 endpoint drift"
  let (_, freq) ← replay f1 start 4·us (f1.rampFreq (-1·MHz) 4·us (maxStep := 1·us))
  unless freq.map Prod.fst == [250,500,750,1000] &&
      freq.map (fun x => some x.2[2]) == ([500·kHz,0,-500·kHz,-1·MHz] : List Freq).map (·.toFtw?) &&
      freq.all (fun x => x.2[1].extractLsb' 25 3 == 0 && x.2[7].toNat == start.toAp0.toNat) do
    throw "F1 signed frequency interpolation"

private def checkCurve {c : RwgCaps} (ch : RfChan (rack c)) (order : Nat) : Except String Unit := do
  let (_, flat) ← replay ch .zero 40·us
    (ch.rampAmp Amp.zero 40·us (maxStep := 10·us) (curve := .sqrtBlackman))
  unless flat.map Prod.fst == (if order == 0 then [] else [0,2500,5000,7500]) do
    throw s!"redundant flat endpoint for {repr c}: {flat.map Prod.fst}"
  let (_, rise) ← replay ch .zero 40·us
    (ch.rampAmp 0.5·FS 40·us (maxStep := 10·us) (curve := .sqrtBlackman))
  let (_, fall) ← replay ch 0.5·FS 40·us
    (ch.rampAmp Amp.zero 40·us (maxStep := 10·us) (curve := .sqrtBlackman))
  let codes (rows : List Capture) := rows.map fun x => x.2[7].toNat
  -- round(262144 * sqrt(0.42 - 0.5 cos(πt) + 0.08 cos(2πt))) at quarter points.
  let expected := [0, 67573, 152855, 230561, 262144]
  let captured := if order == 0 then 1 else 0
  unless codes rise == expected.drop captured && codes fall == expected.reverse.drop captured do
    throw s!"unexpected Blackman samples {codes rise} {codes fall}"
  for rows in [rise, fall] do
    unless rows.map Prod.fst == (if order == 0 then [] else [0]) ++ [2500,5000,7500,10000] do
      throw "Blackman capture times"
    unless rows.dropLast.all (fun x => (x.2[6].extractLsb' 25 3).toNat == order) do
      throw s!"wrong order for {repr c}: {rows.map fun x => (x.2[6].extractLsb' 25 3).toNat}"
    let some (_, hold) := rows.getLast? | throw "no final capture"
    unless hold[6].extractLsb' 25 3 == 0 && hold[8] == 0 && hold[9] == 0 && hold[10] == 0 &&
        (order == 0 || hold[6].getLsbD 29) && (order != 4 || hold[6].getLsbD 31) do
      throw "nonstatic Blackman endpoint"

private def checkNative : Except String Unit := do
  let (strict, _) ← replay linear .zero 1·us (linear.rampAmp 0.1·FS 1·us)
  let (bounded, _) ← replay linear .zero 1·us (linear.rampAmp 0.1·FS 1·us (maxStep := 100·ns))
  unless strict == bounded do throw "native linear image changed with maxStep"
  let (strict, _) ← replay cubic .zero 1·us (cubic.rampFreq (-2·MHz) 1·us)
  let (bounded, _) ← replay cubic .zero 1·us (cubic.rampFreq (-2·MHz) 1·us (maxStep := 100·ns))
  unless strict == bounded do throw "native frequency image changed with maxStep"

private def rejects (program : ProgramM r Unit) (message : String) : Except String Unit := do
  let action : CompileM r _ := ProgramM.lower program
  let .error err := action.runRTProgram | throw s!"expected rejection: {message}"
  unless err.contains message do throw s!"expected {message}, got {err}"

private def checkRejections : Except String Unit := do
  let init := setup f1 .zero
  let bank := RfBank.onPort (rig := rack .f16MSP) (n := 2) {board := 0} .f16MSP 0
  let sweep : Sequence (rack .f16MSP) := bank.rampAmp [(0,0.1·FS),(1,0.2·FS)] 2·us
  let (_,point) ← (sweep : ProgramM _ Unit).run
  let (_,template) ← (sweep : Source.Builder _ (Source.arguments []) Unit).run
  for t in [← point.schedule (.fixed 0) (.fixed 0) |>.map (fun t => (t.cursor,t.events.map Prod.snd)),
            ← template.schedule (.fixed 0) (.fixed 0) |>.map (fun t => (t.cursor,t.events.map Prod.snd))] do
    let d := Template.Time.fixed (s := Template.Schema.empty) (2·us)
    unless t == (d,[.fixed 0,.fixed 0,d,d]) do throw "bank ramp lost simultaneous groups"
  rejects (bank.rampAmp [(1,0.1·FS),(1,0.2·FS)] 1·us) "incompatible tone batch"
  rejects (f1.on *> wait 1·us *> f1.pulse 1·us) "closed port"
  let steps := f1.rampAmp 0.1·FS 1·us (maxStep := 100·ns) (m := ProgramM _)
  let (_, .emit (.external (.compound (.sampled ..)) width _)) ← steps.run
    | throw "sampled ramp must be one timed operation"
  unless width == 1·us do throw "sampled ramp duration"
  let .error "compound requires a device entry contract" := (← steps.run).2.leaf
    | throw "sampled operation escaped leaf admission"
  let bad : Source.Expr (Source.arguments []) .amplitude :=
    .result ⟨0,7⟩
  rejects (init *> UserOp.emit (.compound (.sampled f1 (.amplitude bad .linear) 1·us 100·ns)))
    "read result requires realtime execution"
  let .error conflict := (parAll [steps,f1.off] *> currentCursor).run
    | throw "sampled ramp lost PDM read"
  unless conflict == "parallel PDM switch and flow control" do throw conflict
  rejects (init *> f1.rampAmp 0.1·FS 1·us) "amplitude ramps unsupported"
  rejects (init *> f1.rampFreq 2·MHz 1·us) "tone exceeds RWG ramp capability"
  rejects (init *> f1.rampAmp 0.1·FS 1·us (maxStep := 0·us)) "maxStep must be positive"
  rejects (init *> f1.rampFreq 2·MHz 1·us (maxStep := some (-(1·us)))) "maxStep must be positive"
  rejects (init *> f1.rampAmp 0.1·FS 0·us (maxStep := 1·us)) "duration must be positive"
  rejects (init *> f1.rampAmp 0.1·FS 1·us (maxStep := 4·ns)) "PAR_UPD spacing"
  rejects (init *> f1.rampAmp 0.1·FS 1·us (curve := .sqrtBlackman)) "requires maxStep"
  rejects steps "shadow is unknown"
  rejects (init *> f1.stage 1·MHz 0.2·FS *> steps) "uncommitted ramp entry"
  rejects (init *> f1.off *> steps) "open the RWG port"
  rejects (init *> parAll [steps, steps]) "parallel writes share an endpoint"
  let symbolic : Source.Builder (rack .f1) (Source.arguments []) Unit :=
    f1.rampAmp (.lit 0.1·FS) 1·us (maxStep := 100·ns)
  let (_,sampled) ← symbolic.run
  let .error why := sampled.compile | throw "template dropped state-dependent sampling"
  unless why.contains "device entry contract" do throw why

def check : IO Unit := do
  IO.ofExcept checkSteps
  IO.ofExcept (checkCurve f1 0)
  IO.ofExcept (checkCurve linear 1)
  IO.ofExcept (checkCurve cubic 4)
  IO.ofExcept checkNative
  IO.ofExcept checkRejections
  IO.println "Sampled RF ramps passed (F1 steps, Blackman curves, native parity and rejection cases)"

end Tests.SampledRamp
