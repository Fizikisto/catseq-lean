import Tests.Fragments.Metadata

namespace Tests.Fragments.Parity
open CatSeq CatSeq.Template RTMQ.Fragment RTMQ.IR RTMQ.Spec RTMQ.Lowering

private def stamp (name : String) : ProgramM rack Unit := Source.Build.add (.emit (.stamp name))

/-- Independent source oracle. Each stamp sits beside its device operation.
    No fragment origins, declared section durations or link symbols are used. -/
private def marked (w : Duration) : ProgramM rack Unit := do
  wait 1·us
  stamp "prepare"
  marker.pulse 1·us
  wait 2·us
  par
  | lead 200·ns do
      stamp "lead"
      marker.pulse 100·ns
  | do
      rf.set 1·MHz 0.1·FS
      wait w
      stamp "stop"
      rf.set 1·MHz 0·FS
  wait 1·us
  lag 1·us do
    stamp "camera"
    marker.pulse 1·us
  wait 3·us

private def positions (w : Duration) : Except String (List (String × Duration)) := do
  let (_,p) ← (marked w).run
  let trace ← p.schedule (.fixed 0) (.fixed 0)
  let b ← Schema.empty.bind []
  return trace.events.filterMap fun (e,t) => match e with
    | .stamp name => some (name,t.eval b)
    | _ => none

private def terminal (i : BoardId rack) (words : Array Word) : Except String Outputs := do
  let some u := runImage words (words.size-1) (entry i) | throw "terminal replay"
  unless settled _ u && u.pc == words.size-1 && u.stk == (entry i).stk &&
      u.rsm == (entry i).rsm do throw s!"unsettled exit on {i.val}"
  return outputs _ u.ext.board

private def compare (t : SerialTemplate rack) (obj : Compiled rack) (w : Duration)
    (s : Schema) (annotations : FragmentMetadata s × FragmentMetadata s × FragmentMetadata s) :
    Except String Unit := do
  let f ← t.fill obj
  let b ← Metadata.bind s w
  let (a,m,z) := annotations
  let combined ← FragmentMetadata.forFill f b a m z
  let stamps ← positions w
  unless combined.positions b == stamps do throw "whole-shot stamp mismatch"
  let (ticks,ref) ← reference (marked w)
  unless f.image.boundary.elapsed == ticks do throw "elapsed time mismatch"
  f.image.verify entry
  for i in List.finRange rack.boards.size do
    let board := f.image.board i
    let code (p : Compiled rack) := ((p.payload.board i).block.body.map encode).toArray
    unless board.words == code t.before ++ code obj ++ code t.after ++ #[encode (.nop .hold)] do
      throw s!"changed compiled payload on {i.val}"
    let expected ← ImageReplay.replay _ (ref i) (entry i) (ref i).size
    let actual ← ImageReplay.replay _ board.words (entry i) board.words.size
    unless actual == expected && actual.parkedAt == ticks+2 &&
        (← terminal i board.words) == (← terminal i (ref i)) do
      throw s!"trace, park or output drift on {i.val}"
    if i.val == 2 && !actual.events.isEmpty then throw "idle participant emitted"
    if i.val == 0 then
      let some ("camera",time) := stamps.getLast? | throw "missing camera stamp"
      unless actual.events[4]? == some ⟨time.cycles.toNat,.ttl 256⟩ do
        throw "camera and rising edge diverged"

def check : IO Unit := do
  let (_,a) ← IO.ofExcept (compileFragment "prepare" entry prepare)
  let (_,z) ← IO.ofExcept (compileFragment "readout" entry readout)
  let t ← IO.ofExcept (SerialTemplate.create entry a Link.contract z)
  let (_,short) ← IO.ofExcept (compileFragment "short" entry (body 2·us))
  let (_,long) ← IO.ofExcept (compileFragment "long" entry (body 5·us))
  let s ← IO.ofExcept Metadata.schema
  let annotations ← IO.ofExcept (Metadata.annotations s)
  for (obj,w) in [(short,2·us),(long,5·us),(short,2·us)] do
    IO.ofExcept (compare t obj w s annotations)
  if (compare t long 2·us s annotations).isOk then throw (IO.userError "mismatched point accepted")
  let (_,raised) ← IO.ofExcept (compileFragment "raise" entry (do marker.high; wait 4·us))
  if (t.fill raised).isOk then throw (IO.userError "incompatible body exit accepted")
  IO.println "Fragment parity: short/long/short, three boards, payloads, events, exits and stamps"

end Tests.Fragments.Parity
