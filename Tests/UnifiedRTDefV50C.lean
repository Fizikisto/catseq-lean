import Conversion.CatSeqToRTMQ.Indexed.Lifecycle
import CatSeq.DSL.RTDef
import Conversion.CatSeqToRTMQ.Indexed.Point
import Conversion.CatSeqToRTMQ.Func.RTArithmetic

namespace Tests.UnifiedRTDefV50C
open RTMQ.Spec RTMQ.IR RTMQ.Lowering CatSeq

structure Tweezer2DBundle (r : Rig) where
  mark : TtlOut r
  x : RfChan r
  y : RfChan r
  dac : DacOut r
  deriving Bundle, PatchableBundle

structure Move2DCalib where
  baseX : Freq
  pitchX : Freq
  baseY : Freq
  pitchY : Freq

private def ftw (ch : RfChan r) (f : Freq) : Source.Expr Γ .ftw :=
  .encode (.ftw ch.passFactor) (.lit f)

private def site (ch : RfChan r) (base pitch : Freq) (i : Source.Expr Γ .index) :
    Source.Expr Γ .ftw :=
  .binary .addFtw (ftw ch base) (.binary .scaleFtw i (ftw ch pitch))

rtdef moveAtom2D (tw : Tweezer2DBundle r) (cfg : Move2DCalib) :=
  fun (srcX : .index, dstX : .index, srcY : .index, dstY : .index, activeMask : .bit) => do
    let fSrcX := site tw.x cfg.baseX cfg.pitchX srcX
    let fDstX := site tw.x cfg.baseX cfg.pitchX dstX
    let fSrcY := site tw.y cfg.baseY cfg.pitchY srcY
    let fDstY := site tw.y cfg.baseY cfg.pitchY dstY
    Source.Builder.choose (.flag activeMask) (do
      par
      | do
          tw.mark.high
          tw.x.setFtw fSrcX 0·FS
          tw.x.rampAmpTo 0.12·FS 1·us
          tw.x.rampFtw fDstX 2·us
          tw.x.rampAmpTo 0·FS 1·us
          tw.mark.low
      | do
          tw.y.setFtw fSrcY 0·FS
          tw.y.rampAmpTo 0.12·FS 1·us
          tw.y.rampFtw fDstY 2·us
          tw.y.rampAmpTo 0·FS 1·us
      | do tw.dac.set (Source.Expr.encode .dacLow srcX)) (pure ())

rtdef singleQubitGate (ch : RfChan r) (tau : Duration) := do
  ch.set 1·MHz 0·FS
  ch.rampAmpTo 0.12·FS tau
  ch.rampAmpTo 0·FS tau

rtdef calcSiteFtw (base pitch : UInt32) :
    Source.Callable ⟨#[]⟩ [("idx",.index),("trim",.index)] [.ftw] :=
  fun (idx : .index, trim : .index) => do
    let product := Source.Expr.binary .scaleFtw idx (.lit pitch.toBitVec)
    let word := Source.Expr.binary .addFtw product (.lit base.toBitVec)
    return word - trim

private abbrev caps : RwgCaps := ⟨1,1⟩
private abbrev rig : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.rwg caps,0,fun _ => 0⟩,
  ⟨.rwg caps,0,fun _ => 0⟩,⟨.rsp,0,fun _ => 0⟩]⟩
private abbrev dom : ParamDomain := ⟨0,0⟩
private def tw : Tweezer2DBundle rig :=
  ⟨TtlOut.master 0 rfl 0, RfChan.onPort {board := 1} caps 0,
   RfChan.onPort {board := 2} caps 0 (passFactor := 2),⟨3,rfl,0,0⟩⟩
private def cfg : Move2DCalib := ⟨-2·MHz,1.5·MHz,3·MHz,0.5·MHz⟩

example : (FunctionOperands.frame {} 0).axes = ({},{}) := by decide

private def moves : ProgramM rig Unit := do
  parAll [tw.x.on,tw.y.on]
  wait 1·us
  parAll [call (moveAtom2D tw cfg) (1,2,3,4,true), wait 5·us]
  call (moveAtom2D tw cfg) (1,2,3,4,false)

open IslandChecker

private def inputs (env : RTProgramCompiler.RigEnv rig) : RigInput rig
  | ⟨0,_⟩ => ⟨(env 0).functions,{ext := {board := {}},rsm := 4},0⟩
  | ⟨1,_⟩ => ⟨(env 1).functions,{ext := {board := {}},rsm := 4},0⟩
  | ⟨2,_⟩ => ⟨(env 2).functions,{ext := {board := {}},rsm := 4},0⟩
  | ⟨3,_⟩ => ⟨(env 3).functions,{ext := {board := {}},rsm := 4},0⟩

private def replayMoves : Option (List (Nat × Nat × List (Nat × Nat × List Nat))) := do
  let (_, .island m,env) ← (ProgramM.lower moves).runRTProgram.toOption | none
  let scan ← checkPoint .loopFixed3Word m (inputs env)
  (List.finRange 4).mapM fun i => do
    let [a,b] := (scan.runAt i rfl).2.calls | none
    let cfg := env i
    let some fn := cfg.functions[0]? | none
    guard (cfg.functions.size == 1 && a.target == b.target)
    return (i.val,(← fn.blocks[0]?).params.val,
      [a,b].map fun c => (c.pre.wallClock,c.post.wallClock,c.edges))

private def captureRows (im : Array Word) (n : Nat) (entry : State (.rwg caps)) :
    Option (List (Vector Word 11)) := do
  let mut s := entry
  let mut rows := []
  let mut previous : Option Instr := none
  let mut zeroPairs : List CsrAddr := []
  for _ in [:n] do
    let op ← im[s.pc]?.bind decode
    if let (some (.chi a 0), .clo b 0 .next) := (previous,op) then
      if a == b then zeroPairs := a :: zeroPairs
    previous := some op
    let next ← fetchStep im s
    if next.ext.board.trace.length > s.ext.board.trace.length then
      let row ← next.ext.board.captured[0]
      -- The folded move changes A→F→A, then holds. Each ending axis
      -- must load a literal zero at that very capture.
      let ended := match rows.length with
        | 1 | 3 => some (6,ap1Addr)
        | 2 => some (1,ft1Addr)
        | _ => none
      if let some (ctrl,addr) := ended then
        guard ((row[ctrl]!).getLsbD 29 && zeroPairs.contains addr)
      rows := row :: rows
      zeroPairs := []
    s := next
  return rows.reverse

/-- Check every latched base and slope register against integer rounding at the selected scale. -/
private def coefficients (rows : List (Vector Word 11)) (base pitch : Freq) (pass x y : Nat) := do
  let [a,b,c,z] := rows | none
  let base ← base.toFtw? pass
  let pitch ← pitch.toFtw? pass
  let src := base + BitVec.ofNat 32 x * pitch
  let dst := base + BitVec.ofNat 32 y * pitch
  let amp := (0.12·FS).toAp0.toNat
  let coefficient (width : Nat) (delta : Int) (ctrl : Word) (dt : Nat) := do
    let scale := (ctrl.extractLsb' 20 3).toFin
    let w ← signedRounded? width (delta * rampScale scale) dt
    return w.zeroExtend 32
  let df ← coefficient 32 (dst.toInt-src.toInt) b[1] 500
  let up ← coefficient 20 amp a[6] 250
  let down ← coefficient 20 (-(amp : Int)) c[6] 250
  return [a,b,c,z].map (fun (row : Vector Word 11) => (row[2],row[3],row[7].toNat,row[8])) ==
    [(src,0,0,up),(src,df,amp,0),(dst,0,amp,down),(dst,0,0,0)]

-- Freeze both the literal amplitude path (scale 3) and the register
-- frequency path (scale 1) independently of production conversion helpers.
private def goldenMove (rows : List (Vector Word 11)) (src dst df : Word) : Bool :=
  rows.map (fun r => (r[2],r[3],r[7],r[8])) ==
    [(src,0,0,515391),(src,df,62914,0),(dst,0,62914,533185),(dst,0,0,0)] &&
  rows.map (fun r => (r[1],r[6])) ==
    [((0x31000000 : Word),(0x33300000 : Word)),(0x33100000,0x31000000),
     (0x31000000,0x33300000),(0x11000000,0x31000000)]

def capturedWords : Bool := (do
  let (_, .island m,env) ← (ProgramM.lower moves).runRTProgram.toOption | none
  let scan ← checkPoint .loopFixed3Word m (inputs env)
  let ⟨imX,runX⟩ := scan.runAt 1 rfl
  let ⟨imY,runY⟩ := scan.runAt 2 rfl
  let a ← runX.calls.head?
  let b ← runY.calls.head?
  let rx ← captureRows imX a.fetches a.pre
  let ry ← captureRows imY b.fetches b.pre
  return goldenMove rx (-8589934) 17179870 6597070 &&
    goldenMove ry 154618822 171798691 4398046 &&
    (← coefficients rx cfg.baseX cfg.pitchX 1 1 2) &&
    (← coefficients ry cfg.baseY cfg.pitchY 2 3 4) : Option Bool).getD false

private def baseline (base pitch : UInt32) := SubM.build (k := .rsp) 2 do
  let product ← SubM.mulLo (← SubM.param 0) (← SubM.wordOperand pitch.toBitVec)
  let ftw ← SubM.add product (← SubM.wordOperand base.toBitVec)
  SubM.ret [← SubM.sub ftw (← SubM.param 1)]

private def pureRun : Option (List Word) := do
  let fn ← ((calcSiteFtw 1 3).compilePure .rsp).toOption
  let ref ← (baseline 1 3).toOption
  let image (f : RTFunc .rsp) := do
    let lib ← compileRTFunc #[f] 0 0 0
    return (← linkProgram lib.blocks).2
  guard ((← image fn) == (← image ref))
  let io : PeripheralSemantics .rsp Unit := {step := fun _ _ => none}
  return (← runReference #[fn] io 0 3 [0xffffffff,2] ()).2

theorem pureWrap : pureRun = some [0xfffffffc] := by decide +kernel

/- Exercise both uses of the same untrusted 32-bit index. The RSP sink
owns truncation of its input. The independent return must also be narrow. -/
rtdef dacAndReturn (port : DacOut r) := fun (x : .index) => do
  let code := Source.Expr.encode .dacLow x
  wait 1·us
  port.set code
  wait 1·us
  return code

private def dacWidths : Option (Word × Word) := do
  let seq_ : CompileM rig Unit := ProgramM.lower do call (dacAndReturn tw.dac) 0xfaf12345
  let (_, .island m,env) ← seq_.runRTProgram.toOption | none
  let scan ← checkPoint .loopFixed3Word m (inputs env)
  let call ← (scan.runAt 3 rfl).2.calls.head?
  return (call.post.ext.board.dac[0], ← (returnValues (1 : Fin 5) call.post).head?)

rtdef physicalProduct : Source.Callable ⟨#[]⟩ [("i",.index)] [.ftw] :=
  fun (i : .index) => do
    return Source.Expr.encode (.ftw 1) (.binary .scaleFreq i (.lit 1·MHz))

private def valueChecks : Except String Unit := do
  if physicalProduct.compilePure .rsp |>.isOk then throw "physical multiply became FTW arithmetic"
  if physicalProduct.compileShared .rsp |>.isOk then throw "CSE accepted physical multiply"
  let shared ← (calcSiteFtw 1 3).compileShared .rsp
  let io : PeripheralSemantics .rsp Unit := {step := fun _ _ => none}
  let some (_,values) := runReference #[shared] io 0 3 [0xffffffff,2] () | throw "shared FTW execution"
  unless values == [0xfffffffc] do throw "shared multiply lost modular overflow"

private def pureCall : Option Word := do
  let seq_ : CompileM rig Unit := ProgramM.lower do
    callOn (3 : BoardId rig) (calcSiteFtw 1 3) (0xffffffff,2)
  let (_, .island m,env) ← seq_.runRTProgram.toOption | none
  let scan ← checkPoint .loopFixed3Word m (inputs env)
  let c ← (scan.runAt 3 rfl).2.calls.head?
  (returnValues (1 : Fin 5) c.post).head?

theorem linkedPureWrap : pureCall = some 0xfffffffc := by decide +kernel

rtdef eight : Source.Callable ⟨#[]⟩
    [("a",.index),("b",.index),("c",.index),("d",.index),("e",.index),("f",.index),("g",.index),("h",.index)]
    [.index,.index] :=
  fun (a : .index, b : .index, c : .index, d : .index,
       e : .index, f : .index, g : .index, h : .index) => do
    return (a+b+c+d,e+f+g+h)

private def eightRun : Option (List Word) := do
  let fn ← (eight.compilePure .master).toOption
  let code ← (← compileRTFunc #[fn] 2 0 0).functions[0]?
  let values : List Word := [1,2,3,4,5,6,7,8]
  let client : Array LinkBlock := #[⟨literalArgWords values,.call 2 1⟩,⟨[],.haltHold⟩]
  let lib ← compileRTFunc #[fn] 2 0 0
  let (sym,im) ← linkProgram (client ++ lib.blocks)
  let s : State .master := {ext := {board := {}},rsm := 4}
  let pre ← runImage im (2*values.length) s
  let cert ← checkFunctionCall im (← sym.entryPc[2]?) code pre 0 (fun _ v => v == [10,26])
  return returnValues code.signature.outputs cert.exit

theorem eightArgumentABI : eightRun = some [10,26] := by decide +kernel

rtdef privateBranch (tw : Tweezer2DBundle r) (board : BoardId r) := do
  Source.Builder.choose (.gpio board) (do
    tw.mark.high
    tw.x.set 1·MHz 0·FS) (pure ())

rtdef overlap (c : TtlOut r) := do
  par
  | do c.high
  | do c.low

rtdef unknownStart (c : RfChan r) := do
  c.rampFreqTo 1·MHz 1·us

rtdef splitEndpoint (c : RfChan r) := fun (v : .bit) => do
  Source.Builder.choose (.flag v) (c.set 1·MHz 0.1·FS) (c.set 2·MHz 0.1·FS)
  c.rampFreqTo 3·MHz 1·us

rtdef mute (c : RfChan r) := do c.off
rtdef zeroRamp (c : RfChan r) := do
  c.set 1·MHz 0.2·FS
  c.rampAmpTo 0·FS 1·us

private def failed (act : CompileM rig Unit) (part : String) :=
  match act.runRTProgram with
  | .error msg => (List.range (msg.toList.length+1)).any (fun n => part.toList.isPrefixOf (msg.toList.drop n))
  | .ok _ => false

private def resident := {tw.x with safety := .keepNominal (0.1·FS) none}

theorem guards :
    failed (ProgramM.lower <| call (privateBranch tw 0) ()) "nonuniform" ∧
    failed (ProgramM.lower <| call (overlap tw.mark) ()) "parallel writes" ∧
    failed (ProgramM.lower <| do call (singleQubitGate tw.x (1·us)) ()) "RF gate state" ∧
    failed (ProgramM.lower <| tw.x.on *> call (unknownStart tw.x) ()) "unknown RF tone" ∧
    failed (ProgramM.lower <| tw.x.on *> call (splitEndpoint tw.x) true) "unknown RF tone" ∧
    failed (ProgramM.lower <| call (mute resident) ()) "protected RF port" ∧
    failed (ProgramM.lower <| call (zeroRamp resident) ()) "protected tone amplitude" ∧
    failed (ProgramM.lower <| tw.x.on *> call (singleQubitGate tw.x (8·ns)) ()) "PAR_UPD spacing" := by
  decide +kernel

#check_failure fun (v : RtExpr) => v + (1 : UInt32)
example : (3 : UInt32) * 5 = 15 := by decide

rtdef typedGate (ch : RfChan r) := do
  stage "local gate" do
    ch.on
    at 1·us do ch.set (+1.16·MHz) 0.12·FS
    at 2·us do ch.off

rtdef patched (b : Tweezer2DBundle r) := do
  b.set {mark := true, dac := 137}

rtdef shortPreload (c : RfChan r) := fun (src : .ftw, dst : .ftw) => do
  c.setFtw src 0·FS
  c.rampAmpTo 0.12·FS (56·ns)
  c.rampFtw dst (2·us)

private def gatesAndBundle : Option (Word × Word × Word × Nat) := do
  let seq_ : CompileM rig Unit := ProgramM.lower do
    call (typedGate tw.x) ()
    call (patched tw) ()
  let (_, .island m,env) ← seq_.runRTProgram.toOption | none
  let scan ← checkPoint .loopFixed3Word m (inputs env)
  return ((scan.runAt 0 rfl).2.exit.ext.board.ttl,(scan.runAt 3 rfl).2.exit.ext.board.dac[0],
    (scan.runAt 1 rfl).2.exit.ext.board.pdm,(scan.runAt 1 rfl).2.calls.length)

theorem shortWindow : failed (ProgramM.lower <| tw.x.on *> call (shortPreload tw.x) (1,2))
    "insufficient preload window" := by decide +kernel

private def afterUnknown : CompileM rig Unit := do
  CompileM.constBranch (ProgramM.lower tw.x.on) (ProgramM.lower tw.x.off)
  ProgramM.lower <| call (singleQubitGate tw.x (1·us)) ()

theorem unknownCallerGate : failed afterUnknown "RF gate state" := by decide +kernel

rtdef persistentTone (c : RfChan r) := do c.set 0.5·MHz 0.2·FS

private def lateProtection : CompileM rig Unit := do
  ProgramM.lower tw.x.on
  ProgramM.lower <| call (zeroRamp tw.x) ()
  Bundle.protect resident
  ProgramM.lower <| call (zeroRamp tw.x) ()

theorem inheritedAmplitudeFloor :
    failed (Bundle.protect resident *> ProgramM.lower (call (zeroRamp tw.x) ())) "protected tone amplitude" ∧
    failed lateProtection "protected tone amplitude" ∧
    (do Bundle.protect resident
        ProgramM.lower <| call (persistentTone tw.x) () : CompileM rig Unit).runRTProgram.isOk := by
  decide +kernel

private def persistentReplay (pdm : Word) := do
  let seq_ : CompileM rig Unit := ProgramM.lower do call (persistentTone resident) ()
  let (_, .island m,env) ← seq_.runRTProgram.toOption | none
  let input : RigInput rig
    | ⟨1,_⟩ => ⟨(env 1).functions,{ext := {board := {pdm}},rsm := 4},0⟩
    | i => inputs env i
  return (checkPoint .loopFixed3Word m input).isSome

private abbrev calibratedRig : Rig := ⟨#[⟨.master,2,fun _ => 3⟩,⟨.rsp,5,fun _ => 7⟩]⟩
rtdef marker (t : TtlOut r) (d : DacOut r) := fun (v : .dac) => do
  par
  | do t.high
  | do d.set v

private def calibrated (shift : Nat) : Option Bool := do
  let t := TtlOut.master (r := calibratedRig) 0 rfl 0
  let d : DacOut calibratedRig := ⟨1,rfl,0,0⟩
  let seq_ : CompileM calibratedRig Unit := ProgramM.lower do call (marker t d) 13
  let (_, .island m,env) ← seq_.runRTProgram.toOption | none
  let input : RigInput calibratedRig
    | ⟨0,_⟩ => ⟨(env 0).functions,{ext := {board := {}},rsm := 4},0⟩
    | ⟨1,_⟩ => ⟨(env 1).functions,{ext := {board := {}},rsm := 4},0⟩
  let perturb (g : CallGrid calibratedRig) : CallGrid calibratedRig := {g with events := g.events.map fun (e : GridEdge calibratedRig) =>
    if e.board == 1 then {e with cycle := e.cycle+shift} else e}
  let changed : RigidIsland calibratedRig dom := {m with grids := m.grids.map perturb}
  let scan ← checkPoint .loopFixed3Word changed input
  let a ← (scan.runAt 0 rfl).2.calls.head?
  let b ← (scan.runAt 1 rfl).2.calls.head?
  return a.pre.wallClock == b.pre.wallClock && a.post.wallClock == b.post.wallClock &&
    (← a.edges.head?) + 5 == (← b.edges.head?) + 12

theorem delaysAndTampering : calibrated 0 = some true ∧ calibrated 1 = none := by decide +kernel

rtdef pairedBank (b : RfBank r 2) := fun (src : .ftw) => do
  let lower := Source.Expr.binary .subFtw src (ftw (b.lane 1) 1.5·MHz)
  b.setFtw [(0,src,0·FS),(1,lower,0·FS)]
  b.rampAmp [(0,0.1·FS),(1,0.12·FS)] (1·us)

private def bankReplay : Option (List Nat × Word) := do
  let cap : RwgCaps := ⟨2,1⟩
  let r : Rig := ⟨#[⟨.rwg cap,0,fun _ => 0⟩]⟩
  let bank := RfBank.onPort (rig := r) (n := 2) {board := 0} cap 0
  let act : CompileM r Unit := ProgramM.lower do
    bank.on
    wait 1·us
    call (pairedBank bank) 0
  let (_, .island m,env) ← act.runRTProgram.toOption | none
  let plan ← IslandScheduler.prepare .loopFixed3Word m 0 (env 0).functions 0 0
  let ⟨_,run⟩ ← check plan 0 {ext := {board := {}},rsm := 4}
  let c ← run.calls.head?
  let tone ← run.exit.ext.board.captured[1]
  return (c.edges.map (· - (c.edges.head?.getD 0)),tone[2])

private def repeatedGate : ProgramM rig Unit := do
  tw.x.on
  wait 1·us
  for _ in [:100] do
    parAll [call (singleQubitGate tw.x (1·us)) (), wait (3·us)]

def hundredCalls : Bool := (do
  let (_, .island m,env) ← (ProgramM.lower repeatedGate).runRTProgram.toOption | none
  let cfg := env 1
  let plan ← IslandScheduler.prepare .loopFixed3Word m 1 cfg.functions 0 0
  let ⟨_,run⟩ ← check plan 0 {ext := {board := {}},rsm := 4}
  let some first := run.calls.head? | none
  guard (cfg.functions.size == 1 && run.calls.length == 100)
  for c in run.calls do
    let [a,b,z] := c.edges | none
    guard (c.target == first.target && b == a+250 && z == b+250)
  return true : Option Bool).getD false

rtdef selected : Source.Callable ⟨#[]⟩ [("flag",.index), ("a",.index), ("b",.index)]
    [.index,.index,.index] := fun (flag : .index, a : .index, b : .index) => do
  let sum := a + b
  return (Source.Expr.select flag sum b, Source.Expr.select flag (.lit 0) sum, sum)

private def sharedRun (flag : Word) : Option (List Word) := do
  let fn ← (selected.compileShared .master).toOption
  let ordinary ← (selected.compilePure .master).toOption
  -- CSE removes repeated operations. Slot reuse independently lowers peak liveness.
  guard (fn.blocks.toList.map (·.body.length) == [6] && ordinary.blocks.toList.map (·.body.length) == [9])
  guard (fn.leaf && ordinary.leaf && ordinary.locals == 3)
  let io : PeripheralSemantics .master Unit := {step := fun _ _ => none}
  return (← runReference #[fn] io 0 3 [flag,0xffffffff,2] ()).2

theorem sharedSelect : sharedRun 0 = some [2,1,1] ∧ sharedRun 8 = some [1,0,1] := by
  decide +kernel

example : ((singleQubitGate tw.x (1·us)).compileShared .master).toOption.isNone := by
  decide +kernel

def check : IO Unit := do
  IO.ofExcept valueChecks
  unless dacWidths == some (0x12345,0x12345) do
    throw (IO.userError "RSP DAC sink or return exposed high argument bits")
  unless replayMoves == some [
      (0,1,[(183,1287,[251,1251]),(1433,2537,[])]),
      (1,3,[(183,1287,[251,501,1001,1251]),(1433,2537,[])]),
      (2,3,[(183,1287,[251,501,1001,1251]),(1433,2537,[])]),
      (3,2,[(183,1287,[251]),(1433,2537,[])])] do
    throw (IO.userError "linkedMove: unexpected projected call targets, arities, intervals or edges")
  unless gatesAndBundle = some (1,137,0x1111,1) do
    throw (IO.userError "typedWrites: unexpected TTL, DAC, PDM or call count")
  unless persistentReplay 0x1110 = some true ∧ persistentReplay 0x1111 = some false do
    throw (IO.userError "physicalEntryGate: expected acceptance only for the open RF0 entry")
  unless bankReplay = some ([0,250],0xfe76c8b4) do
    throw (IO.userError "twoLanesOneStrobe: unexpected shared strobes or second-lane frequency")

end Tests.UnifiedRTDefV50C
