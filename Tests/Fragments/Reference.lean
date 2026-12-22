import Pipeline.RTMQ
import RTMQ.Replay.ImageReplay

namespace Tests.Fragments
open CatSeq RTMQ.IR RTMQ.Spec RTMQ.Lowering

abbrev rack : Rig := ⟨#[⟨.master,0,fun _ => 0⟩,⟨.rwg .f1,0,fun _ => 0⟩,
  ⟨.master,0,fun _ => 0⟩]⟩

def entry : (i : BoardId rack) → ImageReplay.Machine rack.boards[i].kind
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => {ext := {board := {}},rsm := 4}

def marker : TtlOut rack := .master 0 rfl 8
def rf : RfChan rack := .onPort {board := 1} .f1 0

def prepare : ProgramM rack Unit := do
  wait 1·us
  marker.pulse 1·us
  wait 1·us

def body (width : Duration) : ProgramM rack Unit := do
  wait 1·us
  par
  | do
    rf.set 1·MHz 0.1·FS
    wait width
    rf.set 1·MHz 0·FS
  | lead 200·ns do marker.pulse 100·ns
  wait 1·us

def readout : ProgramM rack Unit := do
  lag 1·us do marker.pulse 1·us
  wait 3·us

def whole (width : Duration) := prepare *> body width *> readout

def reference (program : ProgramM rack Unit) :
    Except String (Nat × ((i : BoardId rack) → Array Word)) := do
  let (_, .island m, env) ← (ProgramM.lower program).runRTProgram
    | throw "expected a single reference island"
  let inputs : IslandChecker.RigInput rack := fun i =>
    ⟨(env i).functions, entry i, (env i).callerWidth⟩
  let some scan := IslandChecker.checkPoint .loopFixed3Word m inputs | throw "whole-shot replay"
  return (m.duration.eval 0, fun i => (scan.runAt i rfl).1)

/-- Legal inside a whole island, but the first edge crosses a serial cut. -/
def crossing : ProgramM rack Unit := do
  lead 200·ns do marker.pulse 100·ns
  wait 1·us

def check : IO Unit := do
  let _ ← IO.ofExcept (reference (prepare *> crossing))
  for w in [2·us,5·us] do
    let (ticks,words) ← IO.ofExcept (reference (whole w))
    let d := w.cycles.toNat
    unless ticks == 2000+d do throw (IO.userError "whole duration")
    for i in List.finRange rack.boards.size do
      let trace ← IO.ofExcept (ImageReplay.replay _ (words i) (entry i) (words i).size)
      unless trace.parkedAt == ticks+2 do throw (IO.userError "fleet park")
      match i.val with
      | 0 =>
        let pulse (t len : Nat) : Array ImageReplay.Event := #[⟨t,.ttl 256⟩,⟨t+len,.ttl 0⟩]
        unless trace.events == pulse 250 250 ++ pulse 950 25 ++ pulse (1500+d) 250 do
          throw (IO.userError "whole TTL edges")
      | 1 =>
        let captures := trace.events.filterMap fun e => match e.output with
          | .capture 0 lanes => (lanes[0]?).map fun v => (e.cycle,v[2],v[7])
          | _ => none
        unless trace.events.size == 4 &&
            captures == #[(1000,0x010624dd,0xcccd),(1000+d,0x010624dd,0)] do
          throw (IO.userError "whole RF captures")
      | _ => unless trace.events.isEmpty do throw (IO.userError "idle participant emitted")
  IO.println "Fragment reference: two widths, internal lead/lag, RF captures, TTL edges and idle board"

end Tests.Fragments
