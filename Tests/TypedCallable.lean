import CatSeq.DSL.RTDef
import CatSeq.DSL.MonadProgram

namespace Tests.TypedCallable
open RTMQ.Spec RTMQ.IR CatSeq CatSeq.Source

private abbrev rack : Rig := ⟨#[⟨.rwg .full, 0, fun _ => 0⟩]⟩
private def ch : RfChan rack := .onPort 0 .full 0

private def moveTo (c : RfChan r) (f : Expr Γ .frequency) (a : Expr Γ .amplitude) :
    Builder r Γ Unit := do
  c.set f 0·FS
  c.rampAmpTo a 1·us

rtdef move (c : RfChan r) (dt : Duration) :=
  fun (freq : .frequency, level : .amplitude) => do
    let f := freq
    let level ← pure level
    stage "move" do
      moveTo c f level
      wait dt
      c.rampFreqTo 3·MHz 2·us

rtdef calcSite (base pitch : Word) : Callable rack [("i",.index),("trim",.index)] [.ftw] :=
  fun (i : .index, trim : .index) => do
    let product := Expr.binary .scaleFtw i (.lit pitch)
    return Expr.binary .addFtw (.lit base) product - trim

rtdef echo : Callable rack [("bit",.bit)] [.bit] :=
  fun (bit : .bit) => do return bit

def run : Request rack [("freq",.frequency), ("level",.amplitude)] [] :=
  Source.request (move ch 2·us) (2·MHz,0.1·FS)

def used (pin : TtlOut rack) := echo.thenDo fun bit => do
  pin.set bit

rtdef marker (t : TtlOut r) := do
  par
  | t.pulse 1·us
  | wait 2·us

rtdef tooManyResults : Callable rack [("b",.bit)] [.bit,.bit,.bit,.bit,.bit] :=
  fun (b : .bit) => do return (b,b,b,b,b)

rtdef maxArgs : Callable rack
    [("a",.index),("b",.index),("c",.index),("d",.index),("e",.index),("f",.index),("g",.index),("h",.index)]
    [.index,.index,.index,.index] :=
  fun (a : .index, b : .index, c : .index, d : .index, e : .index, f : .index, g : .index, h : .index) => do
    let _ := (b,d,f,g)
    return (a,c,e,h)

#check_failure fun (Γ : Scope) (x : Expr Γ .frequency) => (ch.set x x : Builder rack Γ Unit)
#check_failure Source.request (move ch 1·us) (0.1·FS,1·MHz)
#check_failure (ch.linearSegment none none 4·us (wait 4·us) : Sequence rack)
#check_failure (ToneOp.ramp none 1·us : ToneOp Ty.Value)
#check_failure (ToneOp.ramp (.frequency 0.3·FS) 1·us : ToneOp Ty.Value)
#check_failure fun (Γ : Scope) (x : Expr Γ .amplitude) (y : Expr Γ .frequency) =>
  (move ch 1·us).requestExpr (Γ := Γ) (x,y)
#check_failure fun (s : Template.Schema) (x : Request rack [] [] ⟨s,[]⟩) => x.values
#check_failure Source.request (move ch 1·us) (1·MHz)
#check_failure Source.request (move ch 1·us) ((0 : Word),0.1·FS)
#check_failure fun (x : Request rack [] [] (arguments [("trim",.index)])) => x.values
#check_failure (Source.request echo true).thenDo
#check_failure echo.thenDo fun bit => do if bit then wait 1·us
#check_failure echo.thenDo fun bit => do ch.set bit 0·FS
#check_failure echo.thenDo fun bit => pure bit
#check_failure fun (x : Expr (arguments [("n",.frequency)]) .frequency) =>
  (ch.set x 0·FS : Builder rack (arguments []) Unit)

/-- error: at most eight realtime arguments -/
#guard_msgs in
rtdef excessive := fun (a : .index, b : .index, c : .index, d : .index, e : .index,
    f : .index, g : .index, h : .index, i : .index) => do pure ()

rtdef premature (pin : TtlOut r) := do
  stage "late" do
    wait 3·us
    at 2·us do pin.high

rtdef onMessage (pin : TtlOut r) := do
  (Source.Inbox.mk pin.pin.board 7).arrived.await
  pin.pulse 1·us

private def scopedArguments : Except String Unit := do
  let s ← Template.Schema.create [⟨"site", .index 0, .index 4⟩]
  let b ← s.bind [("site", .index 3)]
  let Γ : Scope := ⟨s,[⟨"trim",.argument,.index⟩]⟩
  let i ← Expr.parameter Γ "site" .index
  let trim := Expr.ref (← Γ.resolve "trim" .index)
  let q := (calcSite 1 2).requestExpr (Γ := Γ) (.binary .addIndex i (.lit 1),trim)
  let folded := (q.specialize b).site
  let (.lit 4,.ref _) := folded.inputs | throw "lost shot folding or live trim"
  let (4,9) ← folded.values Template.Schema.empty.lowerBinding (locals _ [⟨.index,9⟩])
    | throw "specialization changed slot order"
  let strict := (calcSite 1 2).requestExpr (Γ := Γ) (.select (.lit 1) i trim,.lit 0)
  let .error "unbound slot" := (strict.specialize b).site.values
      Template.Schema.empty.lowerBinding (locals _ [])
    | throw "dropped strict evaluation of unselected arm"
  let wrap : Expr Γ .ftw := .binary .addFtw (.lit 0xffffffff) (.lit 2)
  let .lit 1 := wrap.fold | throw "failed modular constant folding"
  let bad : Expr Γ .ftw := .encode (.ftw 0) (.lit 1·MHz)
  let .error "invalid pass factor or frequency outside Nyquist range" := bad.fold.host b
    | throw "lost encoding error"

def check : IO Unit := IO.ofExcept do
  scopedArguments
  let pin : TtlOut rack := .rwg 0 .full rfl 1
  let b ← Template.Schema.empty.bind []
  let c := onMessage pin
  let .sync _ (.message ⟨_,7⟩) (.last _) := (← c.body).region.epochs
    | throw "lost structured event cut"
  let .error "[onMessage] synchronization inside a fixed CALL" := c.fixedTrace
    | throw "accepted a synchronization in a fixed CALL"
  if (call c () : ProgramM rack Unit).run.isOk then throw "accepted an elastic point call"
  let .error "[premature] [late] stage timeline overrun: cursor is past target anchor" :=
      (premature pin).fixedTrace | throw "lost caller context"
  let x ← run.callee.fixedTrace
  let second := Source.request (move ch 2·us) (3·MHz,0.2·FS)
  let y ← second.callee.fixedTrace
  unless x.cursor.eval b == 5·us && x.events.length == 5 &&
      y.cursor.eval b == 5·us do throw "incorrect fixed CALL duration or helper expansion"
  for c in [run,second] do
    let inputs ← c.values
    let env := locals (arguments [("freq",.frequency),("level",.amplitude)]) (Tuple.fields _ inputs)
    let (.device start,_) :: (.device ramp,_) :: _ := x.events | throw "missing RF events"
    let .rf _ (.set f _ _ _) ← start.eval b env | throw "missing set"
    let .rf _ (.ramp (.amplitude a) _) ← ramp.eval b env | throw "missing amplitude ramp"
    unless f == inputs.1 && a == inputs.2 do throw "wrong argument substitution"
  unless (← (marker pin).fixedTrace).cursor.eval b == 2·us do throw "fixed parallel join"
  let .error "[tooManyResults] at most four realtime results" := tooManyResults.body
    | throw "accepted five ABI results"
  let eight := Source.request maxArgs (1,2,3,4,5,6,7,8)
  let [⟨.index,1⟩,⟨.index,3⟩,⟨.index,5⟩,⟨.index,8⟩] ← eight.evaluate | throw "slot order"
  let [⟨.ftw,0xfffffffc⟩] ← (Source.request (calcSite 1 2) (1,7)).evaluate | throw "FTW wrap"
  let cont := used pin
  let (_,block) ← cont.body.run
  let [(.device device,_)] := (← block.schedule (.fixed 0) (.fixed 0)).events | throw "result use"
  let env := locals (resultsScope [.bit]) (← (Source.request cont.callee true).evaluate)
  let .ttl dest true ← device.eval b env | throw "return value"
  unless dest == pin do throw "return used on another pin"

end Tests.TypedCallable
