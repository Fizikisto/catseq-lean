import Tests.Fragments.Reference

namespace Tests.Fragments.Link
open RTMQ.Fragment RTMQ.IR RTMQ.Spec RTMQ.Lowering CatSeq

def compare (image : Linked rack) (width : Duration) : IO Unit := do
  let (ticks,ref) ← IO.ofExcept (reference (whole width))
  unless image.boundary.elapsed == ticks do throw (IO.userError "fragment duration drift")
  IO.ofExcept (image.verify entry)
  IO.ofExcept (ImageReplay.compareRig rack ref (fun i => (image.board i).words) entry (ticks+4))

def contract : BodyContract rack where
  minimum := 1000
  maximum := 1750
  ordered := by decide
  allowed := fun i => i.val < 2
  ensures := fun i => if i.val == 0 then some (outputs .master (entry 0).ext.board) else none

def check : IO Unit := do
  let (_,first) ← IO.ofExcept (compileFragment "prepare" entry prepare)
  let (_,last) ← IO.ofExcept (compileFragment "readout" entry readout)
  let template ← IO.ofExcept (SerialTemplate.create entry first contract last)
  let impossible := {contract with requires := fun _ => some ⟨256,0,#v[0,0],none⟩}
  if (SerialTemplate.create entry first impossible last).isOk then
    throw (IO.userError "accepted unsatisfied body precondition")
  for w in [2·us,5·us] do
    let (_,middle) ← IO.ofExcept (compileFragment "body" entry (body w))
    let image ← IO.ofExcept (link entry [first,middle,last])
    for i in List.finRange rack.boards.size do
      let a := (first.payload.board i).block.wordCount
      let b := (middle.payload.board i).block.wordCount
      let c := (last.payload.board i).block.wordCount
      let board := image.board i
      unless board.symbols.entryPc == #[0,a,a+b,a+b+c] &&
          board.words.size == a+b+c+1 do throw (IO.userError "fragment placement")
    let filled ← IO.ofExcept (template.fill middle)
    unless filled.bodyOrigin == 750 && filled.suffixOrigin == 1250+w.cycles.toNat &&
        (List.finRange rack.boards.size).all (fun i => (image.board i).words == (filled.image.board i).words) do
      throw (IO.userError "template origin or placement")
    compare filled.image w
  let (_,tooLong) ← IO.ofExcept (compileFragment "long" entry (body 6·us))
  let (_,dirty) ← IO.ofExcept (compileFragment "dirty" entry (do marker.high; wait 4·us))
  let (_,reserved) ← IO.ofExcept (compileFragment "reserved" entry (do
    let pin : TtlOut rack := .master 2 rfl 8
    wait 1·us
    pin.pulse 1·us
    wait 2·us))
  for obj in [tooLong,dirty,reserved] do
    if (template.fill obj).isOk then throw (IO.userError s!"accepted {obj.name} body")
  let (_,raised) ← IO.ofExcept (compileFragment "raised" entry (do marker.high; wait 1·us))
  if (link entry [raised,last]).isOk then throw (IO.userError "conflicting entry linked")
  let moved : Entry rack := fun i => {entry i with stk := 32}
  if (link moved [first]).isOk then throw (IO.userError "ABI mismatch linked")
  let skew : Entry rack := fun i => {entry i with wallClock := i.val, fetchAt := i.val}
  if (link skew [first]).isOk then throw (IO.userError "unaligned participant linked")
  IO.println "Fragment link: checked placement, final states and whole-shot traces on three boards"

end Tests.Fragments.Link
