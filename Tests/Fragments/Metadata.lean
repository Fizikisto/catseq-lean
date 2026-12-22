import Tests.Fragments.Link

namespace Tests.Fragments.Metadata
open CatSeq CatSeq.Template RTMQ.Fragment RTMQ.IR RTMQ.Spec

#check_failure fun (s t : Schema) (x : FragmentMetadata s) (y : FragmentMetadata t) => x.append y
#check_failure fun (s t : Schema) (x : FragmentMetadata s) (b : Binding t) => x.positions b

def schema := Schema.create [
  ⟨"width",.duration 2·us,.duration 5·us⟩,
  ⟨"delay",.duration 1·us,.duration 3·us⟩,
  ⟨"unused",.index 0,.index 1⟩]

def bind (s : Schema) (w : Duration) :=
  s.bind [("width",.duration w),("delay",.duration 2·us),("unused",.index 0)]

def annotations (s : Schema) :
    Except String (FragmentMetadata s × FragmentMetadata s × FragmentMetadata s) := do
  let w ← s.duration "width"
  let d ← s.duration "delay"
  let encoded : Operand s Word := (Operand.affine (s := s) d.ticks).map fun n =>
    BitVec.ofInt 32 (n * n)
  return (⟨.fixed 3·us, [("prepare",.fixed 1·us)], [encoded]⟩,
          ⟨w + 2·us, [("lead",Time.fixed 1·us - 200·ns), ("stop",w + 1·us)], []⟩,
          ⟨.fixed 3·us, [("camera",.fixed 1·us)], []⟩)

def check : IO Unit := do
  let s ← IO.ofExcept schema
  let (a,m,z) ← IO.ofExcept (annotations s)
  let (_,first) ← IO.ofExcept (compileFragment "prepare" entry prepare)
  let (_,last) ← IO.ofExcept (compileFragment "readout" entry readout)
  let t ← IO.ofExcept (SerialTemplate.create entry first Link.contract last)
  for w in [2·us,5·us] do
    let b ← IO.ofExcept (bind s w)
    let (_,obj) ← IO.ofExcept (compileFragment "body" entry (body w))
    let f ← IO.ofExcept (t.fill obj)
    let combined ← IO.ofExcept (FragmentMetadata.forFill f b a m z)
    unless combined.positions b == [("prepare",1·us),("lead",3800·ns),
        ("stop",4·us + w),("camera",6·us + w)] &&
        combined.keys.map (fun i => s.fields[i].name) == ["width","delay"] &&
        combined.hostWords.map (·.eval b) == [250000] do
      throw (IO.userError "metadata translation or dependency loss")
    let stale ← IO.ofExcept (bind s (if w == 2·us then 5·us else 2·us))
    if (FragmentMetadata.forFill f stale a m z).isOk then throw (IO.userError "stale binding")
    let x ← IO.ofExcept (s.duration "width")
    for stamp in [x - 3·us,x] do
      if (FragmentMetadata.forFill f b a m {z with stamps := [("bad",stamp)]}).isOk then
        throw (IO.userError "stamp crosses cut in part of schema")
  IO.println "Fragment metadata: symbolic stamps, Host operands, stale bindings and cut bounds"

end Tests.Fragments.Metadata
