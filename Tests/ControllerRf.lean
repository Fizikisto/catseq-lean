import Pipeline.RTMQ.Experiment.Transition
import CatSeq.DSL.RTDef

namespace Tests.ControllerRf
open RTMQ.Spec RTMQ.IR RTMQ.Lowering CatSeq

private abbrev rig : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.rwg .f16MSP,0,fun _ => 0⟩]⟩
private def fab : SyncFabric rig := .coordinated
  ⟨0,rfl,[(1,⟨.rtlink,{},0,0,20,0⟩)],65535,7,16,by decide,by decide,by decide⟩
private def bank : RfBank rig 2 := .onPort 1 .f16MSP 0
private def lock : RfChan rig := .onPort 1 .f16MSP 1
private def nominal := Amp.permille 300
private def floorCode := (Amp.permille 100).toAp0.toNat

private def board : RwgState .f16MSP :=
  let level := nominal.toAp0.zeroExtend 32
  let b : RwgState .f16MSP := {pdm := 0x1100}
  let tones := b.tones.set 7 ((b.tones[7].set 0 level).set 32 level)
  {b with tones, captured := Vector.ofFn fun i => some (Vector.ofFn fun j => tones[j][i])}

private def entries : (i : BoardId rig) → IslandChecker.State rig.boards[i].kind
  | ⟨0,_⟩ => {ext := {board := {}}, stk := 256, rsm := 4}
  | ⟨1,_⟩ => {ext := {board}, stk := 256, rsm := 4}

private def policy : RwgProtection := {floors := [(32,floorCode)]}
private def idle : IdleBoard := {
  pdm := 0x1100
  nominal := fun i => if i == 0 || i == 32 then some (0,nominal.toAp0) else none
  protection := policy }
private def inv : IdleInvariant rig := {board := fun i => if i == 1 then idle else {}}

private def move (restore : Bool) : ProgramM rig Unit := do
  bank.setGrid [⟨0,.zero,.zero,false⟩,⟨0,nominal,.zero,false⟩]
  wait 1·us
  if restore then bank.setGrid [⟨0,nominal,.zero,false⟩,⟨0,.zero,.zero,false⟩]
  wait 1·us

private def dip (level : Amp) (reset := false) : ProgramM rig Unit := do
  lock.set 0·Hz level (phaseReset := reset)
  wait 1·us
  lock.set 0·Hz nominal
  wait 1·us

rtdef low (alias : RfChan r) := do
  alias.set 0·MHz 0.05·FS
  wait 1·us
  alias.set 0·MHz 0.3·FS

private def interrupted : CompileM rig Unit := ProgramM.lower do
  lock.forceOff
  wait 1·us
  lock.on
  wait 1·us

private def lateAlias (level : Amp) : ProgramM rig Unit := do
  let stricter := {lock with safety := .keepNominal (.permille 250)}
  dip level
  stricter.set 0·Hz nominal
  wait 1·us

private def checkFloor : Except String Unit := do
  discard (CheckedTransition.register inv "rf" fab entries (lateAlias (.permille 260)))
  unless (CheckedTransition.register inv "rf" fab entries (lateAlias (.permille 200)) matches
      .error "rf: board 1: channel protection violated during task") do
    throw "missed stricter floor introduced after an alias write"

def check : Except String Unit := do
  let register := CheckedTransition.register inv "rf" fab entries
  let _ ← register (move true)
  let _ ← register (dip (.permille 200))
  let _ ← register (dip (.permille 100))
  checkFloor
  for (name, action) in [("drift", move false), ("floor", dip (.permille 99)),
      ("phase reset", dip nominal true), ("alias", lock.off *> wait 1·us *> lock.on),
      ("call", call (low lock) ())] do
    if (register action).isOk then throw s!"accepted {name}"
  -- Bypass the source mute guard. Even a restored PDM must fail linked replay.
  match CheckedTransition.checkMachine inv inv "forced" fab entries interrupted with
  | .error "forced: RWG protection violated during task" => pure ()
  | .error e => throw e
  | .ok _ => throw "accepted transient mute"
  for protection in [{floors := [(32,0)]}, {floors := [(32,nominal.toAp0.toNat+1)]},
      {floors := [(32,1),(32,2)]}, {floors := [(16,1)]}, {openPorts := [2]}] do
    if ({idle with protection}.audit (.rwg .f16MSP) (entries 1)).isOk then
      throw "accepted inconsistent protection"

end Tests.ControllerRf
