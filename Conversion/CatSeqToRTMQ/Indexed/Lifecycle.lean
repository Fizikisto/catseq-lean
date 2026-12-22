import Conversion.CatSeqToRTMQ.Indexed.Point
import CatSeq.DSL.Bundle

namespace CatSeq
open RTMQ.Spec RTMQ.IR CompileM

private def protectAtoms (atoms : List (BundleAtom r)) : CompileM r Unit := do
  for atom in atoms do
    match atom with
    | .rfChan c => protectRf (.carrier c (declarePort := true))
    | _ => pure ()

def Bundle.protect [Bundle r B] (b : B) : CompileM r Unit := protectAtoms (Bundle.leaves b)

private def restoreAtoms (atoms excluded : List (BundleAtom r))
    (stop : Bool) : CompileM r Unit := do
  let all ← liftM (dedupAtoms (atoms ++ excluded))
  let excludedKeys := excluded.map BundleAtom.endpointKey
  protectAtoms all
  let mut muted := []
  let mut writes : List (CompileM r Unit) := []
  for atom in all do
    if excludedKeys.contains atom.endpointKey then continue
    match atom with
    | .ttlOut c => writes := ordinary (.ttl c (if stop then false else c.idleLevel)) true :: writes
    | .servoOut c =>
      writes := c.releaseSequence (fun a => ordinary (.servo c a []) true) Core.wait :: writes
    | .dacOut c => writes := ordinary (.dac c (if stop then 0 else c.idleCode)) true :: writes
    | .rfChan c =>
      let port := WireEndpoint.rwgPdm c.board c.port
      if stop && c.safety == .muteOnStop then
        if !(← get).rf.resident.contains port && !muted.contains port then
          writes := Pulses.Rwg.rfOff c true :: writes
          muted := port :: muted
        else if (← get).rf.resident.contains port then
          let t := c.idleTone
          if ← changed c {t with amp := .zero} then setTone c t.freq .zero t.phase
      else Compound.run (.reset c)
    | .readOnly _ => pure ()
  writes.reverse.forM id

def Bundle.reset [Bundle r B] (b : B) : CompileM r Unit :=
  restoreAtoms (Bundle.leaves b) [] false

def Bundle.shutdown [Bundle r B] (b : B) : CompileM r Unit :=
  restoreAtoms (Bundle.leaves b) [] true

def Bundle.resetExcept [Bundle r B] [Bundle r C] (b : B) (exclude : C) : CompileM r Unit :=
  restoreAtoms (Bundle.leaves b) (Bundle.leaves exclude) false

def resetAll [Bundle r B] (bs : List B) : CompileM r Unit := Bundle.reset bs

def shutdownAll [Bundle r B] (bs : List B) : CompileM r Unit := Bundle.shutdown bs

def RfBank.reset (b : RfBank r n) : CompileM r Unit := Bundle.reset b

def RfBank.shutdown (b : RfBank r n) : CompileM r Unit := Bundle.shutdown b

end CatSeq
