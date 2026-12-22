import Tests.MachineFixture
import Pipeline.RTMQ

namespace Tests.SourceOperation
open CatSeq CatSeq.Source CatSeq.Template RTMQ.Spec RTMQ.IR

private abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,
  ⟨.rwg .full,0,fun _ => 0⟩,⟨.rsp,0,fun _ => 0⟩]⟩
private def fab : BroadcastPlan rack := ⟨0,rfl,fun _ _ => ⟨.rtlink,{},0,0,20,0⟩,65535,7,16⟩
private def bank : RfBank rack 2 := .onPort {board := 1} .full 1
private def ch := bank.lane 0
private def ttl : TtlOut rack := .master 0 rfl 8
private def dac : DacOut rack := ⟨2,rfl,0,0⟩
private def servo : ServoOut rack := ⟨2,rfl,1,0x80000⟩
private abbrev Cmd (Γ : Scope) := Op rack (Expr Γ)

private def rampToZero : Op rack Ty.Value := .rf ch (.ramp (.amplitude 0·FS) 1·us)

example : rampToZero = rampToZero ∧
    rampToZero ≠ .rf ch (.ramp (.amplitude 0.5·FS) 1·us) := by decide +kernel

private def sparse (Γ : Scope) (f : Expr Γ .frequency) : Except String Unit := do
  let start : Cmd Γ := .rf ch (.set f (.lit 0.15·FS) (.lit 0·deg) false)
  let same : Cmd Γ := .rf ch (.update {freq? := some f})
  let fixed : Cmd Γ := .rf ch (.update {freq? := some (.lit 1·MHz)})
  let reset : Cmd Γ := .rf ch (.update {phaseReset? := some true})
  let ramp : Cmd Γ := .rf ch (.ramp (.both (.lit 2·MHz) (.lit 0·FS)) (.lit 2·us))
  let stop : Cmd Γ := .rf ch .finish
  let (s, write) := start.transfer {}
  unless write && (same.transfer {}).2 && !(same.transfer s).2 && (fixed.transfer s).2 &&
      (reset.transfer s).2 && (same.transfer (s.invalidate start.access.wires)).2 do
    throw "patch omitted without a stable entry or across a clobber"
  let changed : Cmd Γ := .rf {ch with passFactor := 2, passPositive := by decide}
    (.update {freq? := some f})
  unless (changed.transfer s).2 do throw "alias lost its pass factor"
  let resident : Cmd Γ := .rf {ch with safety := .keepNominal (0.1·FS)}
    (.set f (.lit 0.3·FS) (.lit 0·deg) false)
  let residentEntry := (resident.transfer {}).1
  let alias : Cmd Γ := .rf {ch with safety := .keepNominal (0.25·FS)} (.update {})
  let newPolicy : Cmd Γ := .rf {ch with safety := .keepNominal (0.25·FS) (some 1·us)} (.update {})
  unless !(alias.transfer residentEntry).2 && (alias.transfer s).2 && (newPolicy.transfer residentEntry).2 do
    throw "carrier identity mixed up floor and return policy"
  let (moving, _) := ramp.transfer s
  let smooth : Cmd Γ := .rf ch (.smooth f (.lit 0.25·FS) (.lit 2·us))
  unless (smooth.resolveEntry s rfl).isOk && !(smooth.resolveEntry {} rfl).isOk &&
      !(smooth.resolveEntry moving rfl).isOk &&
      !(smooth.resolveEntry (s.invalidate start.access.wires) rfl).isOk &&
      !(smooth.resolveEntry residentEntry rfl).isOk do
    throw "smooth ramp lost its steady entry requirement"
  let target : Cmd Γ := .rf ch (.update {freq? := some (.lit 2·MHz), amp? := some (.lit 0·FS)})
  let (held, capture) := stop.transfer moving
  let x : Carrier Γ := ⟨.physical f,.lit 0.15·FS,.lit 0·deg,false⟩
  unless capture && (target.transfer moving).2 && !(target.transfer held).2 &&
      needsCapture 1 0 x x && needsCapture 0 1 x x do
    throw "evolving endpoint treated as steady"

private def compare (f : Freq) (bound : Op rack Ty.Value) : Except String Unit := do
  let reference : CompileM rack Unit := do
    CompileM.setTone ch f 0.15·FS .zero
    CompileM.setTtl ttl true
    CompileM.Internal.emit 2 0 (RTMQ.IR.RspOp.dacInp 0 137)
    CompileM.Core.wait 1·us
    CompileM.setTtl ttl false
  let actual : CompileM rack Unit := do
    bound.run 0 []
    ProgramM.lower do
      ttl.high
      dac.set (.lit 137)
      wait 1·us
      ttl.low
  let (_, a) ← Tests.MachineFixture.link fab reference
  let (_, b) ← Tests.MachineFixture.link fab actual
  for i in List.finRange rack.boards.size do
    unless !(a.imagesAt 0 i).isEmpty && a.imagesAt 0 i == b.imagesAt 0 i do
      throw s!"operation image mismatch on board {i.val}"

private def inputs : Except String Unit := do
  let table : Resource rack := .buffer 0 8
  let update : Effect rack := ⟨table,.write,.range 3 2⟩
  let monitor : Effect rack := ⟨.monitor 0,.exclusive,.all⟩
  Block.checkEffects [update] [⟨table,.read,.range 6⟩,⟨.buffer 1 8,.write,.all⟩]
  Block.checkEffects [⟨table,.read,.all⟩] [⟨table,.read,.all⟩]
  Block.checkEffects [monitor] [⟨.monitor 1,.exclusive,.all⟩]
  for conflict in [⟨table,.read,.range 5⟩,⟨table,.write,.range 2 1⟩,⟨table,.read,.all⟩] do
    if (Block.checkEffects [update] [conflict]).isOk then throw "missed memory alias"
  let pin : TrigIn rack := {board := 0, source := .gpio 0}
  let cut : Block rack (arguments []) := .emit (.sync (.trigger pin))
  let .error "parallel waits share a monitor" := (Block.par cut cut).schedule (.fixed 0) (.fixed 0)
    | throw "monitor conflict lost during scheduling"
  let s ← Schema.create [⟨"frequency",.frequency 1·MHz,.frequency 2·MHz⟩]
  let Γ : Scope := ⟨s,[⟨"f",.argument,.frequency⟩]⟩
  let f ← Expr.parameter Γ "frequency" .frequency
  sparse Γ f
  for (c, owner, pad) in [(ttl, 0, 8), (TtlOut.rwg 1 .full rfl 3, 1, 3),
      (TtlOut.rsp 2 rfl 1, 2, 1)] do
    let out := {c with lead := 12·ns}
    let cmd : Cmd Γ := .ttl out (.lit true)
    let projected : RtCommand rack := .ttl out (.expr (.arg 0))
    let (facts, _) := cmd.transfer {}
    let (next, keep) := cmd.transfer facts
    let some (.ttl (.lit true)) := next.lookup (.output owner pad) | throw "missing TTL state"
    unless keep &&
        cmd.board == owner && cmd.access.channel == pad && cmd.access.wires == [.output owner pad] &&
        cmd.access == projected.access && cmd.access.pathDelay == 12·ns &&
        rack.boards[owner].issueOffset 1 pad false cmd.access.pathDelay.cycles.toNat == -2 do
      throw "TTL routing, pre-roll or repeated write differs"
  let set (value : Expr Γ .frequency) : Cmd Γ :=
    .rf ch (.set value (.lit 0.15·FS) (.lit 0·deg) false)
  let dynamic := set (.ref (← Γ.resolve "f" .frequency))
  let gate : Cmd Γ := .rf ch (.gate true)
  let control : Cmd Γ := .flags 2 rfl true (.lit 0x123)
  let hold : Cmd Γ := .servo servo .hold []
  let lanes := bankLanes bank [(0,f),(1,f)]
  unless lanes.map (fun p => p.1.sbg.val) == [32,33] &&
      gate.access.pdmMask == 0x70 && gate.access.wires == dynamic.access.reads &&
      control.access.wires == [.output 2 38] && hold.access.wires == [servo.endpoint] do
    throw "incorrect resource ownership"
  let old : RtCommand rack := .rf ch (.set (.expr (.arg 0)) (.literal 0.15·FS) (.literal .zero) false)
  unless old.access == dynamic.access && old.dependencies == [.arg 0] do
    throw "realtime access differs from the source"
  for hz in [1·MHz,2·MHz,1·MHz] do
    let b ← s.bind [("frequency",.frequency hz)]
    let env : Expr.Locals Γ := fun i => match i with | ⟨0,_⟩ => .ok hz
    let literal ← (set (.lit hz)).eval b env
    let bound ← (set f).eval b env
    unless literal == bound && bound == (← dynamic.eval b env) do throw "operand evaluation"
    compare hz bound

def check : IO Unit := IO.ofExcept inputs

end Tests.SourceOperation
