import CatSeq.Dialect.Time.FromExpr

namespace Tests.SourceExpr
open CatSeq CatSeq.Source CatSeq.Template RTMQ.Spec

#check_failure fun (Γ : Scope) (x : Expr Γ .frequency) => Expr.encode .ap0 x
#check_failure fun (Γ : Scope) (x : Expr Γ .word) => Expr.binary .addFtw x x
#check_failure fun (Γ : Scope) (x : Expr Γ .index) => Expr.binary .addTime x x
example (s : Schema) (_x : Expr ⟨s,[⟨"x",.result,.index⟩]⟩ .index) : True := by
  fail_if_success have _escaped : Expr ⟨s,[]⟩ .index := _x
  trivial

private def reject (r : Except String α) (reason : String) : Except String Unit := do
  let .error e := r | throw s!"accepted despite {reason}"
  unless e == reason do throw s!"expected {reason}, got {e}"

private def shotInputs : Except String Unit := do
  let s ← Schema.create [
    ⟨"site", .index 0, .index 4⟩,
    ⟨"x", .frequency (Freq.mHz 20), .frequency (Freq.mHz 20)⟩,
    ⟨"width", .duration 3·us, .duration 8·us⟩,
    ⟨"phase", .phase 0·deg, .phase 90·deg⟩]
  let Γ : Scope := {schema := s}
  let bind (n : UInt32) := s.bind [("width",.duration 4·us), ("site",.index n),
    ("phase",.phase 90·deg), ("x",.frequency (Freq.mHz 20))]
  reject (bind 5) "parameter outside declared range"
  let b ← bind 1
  reject (Expr.parameter Γ "x" .amplitude) "wrong type for shot parameter 'x'"
  reject (Expr.parameter Γ "missing" .frequency) "unknown parameter 'missing'"
  let w ← Expr.parameter Γ "width" .duration
  let plus := Expr.binary .addTime w (.lit 1·us)
  let gap := Expr.binary .subTime plus w
  let t := (← gap.toTime).val
  unless t.lower == 1·us && t.upper == 1·us && (← gap.host b) == 1·us do
    throw "lost shared operand"
  let p := Expr.encode .pof (← Expr.parameter Γ "phase" .phase)
  unless (← p.host b) == 0x40000 do throw "phase encoding"
  let n ← Expr.parameter Γ "site" .index
  let f ← Expr.parameter Γ "x" .frequency
  -- 20 mHz is below half an FTW step. Twice that frequency rounds to one.
  let physical := Expr.encode (.ftw 1) (.binary .addFreq f (.binary .scaleFreq n f))
  let word := Expr.encode (.ftw 1) f
  let encoded := Expr.binary .addFtw word (.binary .scaleFtw n word)
  unless (← physical.host b) == 1 && (← encoded.host b) == 0 &&
      (← (Expr.encode (.ftw 2) f).host b) == 1 do throw "frequency quantization"
  unless (← encoded.analyze) == .shot && (← (encoded.specialize b s).analyze) == .fixed do
    throw "incorrect binding stage"
  for pass in [0,2] do
    let bad : Expr Γ .ftw := .encode (.ftw pass) (.lit 80·MHz)
    reject (bad.host b) "invalid pass factor or frequency outside Nyquist range"

private def realtime : Except String Unit := do
  let s ← Schema.create []
  let b ← s.bind []
  let Γ : Scope := ⟨s,[⟨"idx",.argument,.index⟩,⟨"trim",.result,.index⟩,
    ⟨"flag",.measurement,.bit⟩,⟨"idx",.argument,.frequency⟩]⟩
  reject (Γ.resolve "idx" .frequency) "wrong type for realtime value 'idx'"
  reject (Γ.resolve "past" .index) "unbound realtime value 'past'"
  let idx := Expr.ref (← Γ.resolve "idx" .index)
  let trim := Expr.ref (← Γ.resolve "trim" .index)
  let flag := Expr.ref (← Γ.resolve "flag" .bit)
  reject (flag.host b) "realtime value 'flag' unavailable on Host"
  let wrapped := Expr.binary .trimFtw (.binary .addFtw (.lit 1)
    (.binary .scaleFtw idx (.lit 3))) trim
  reject (wrapped.host b) "realtime value 'idx' unavailable on Host"
  reject (Expr.binary .scaleFreq idx (.lit 1·MHz)).analyze "unsupported realtime physical arithmetic"
  let values : Expr.Locals Γ := fun i => match i with
    | ⟨0,_⟩ => .ok (0xffffffff : UInt32)
    | ⟨1,_⟩ => .ok (2 : UInt32)
    | ⟨2,_⟩ => .ok true
    | ⟨3,_⟩ => .ok 1·MHz
  unless (← wrapped.analyze) == .realtime && (← wrapped.eval b values) == 0xfffffffc &&
      (← flag.eval b values) do throw "encoded calcSiteFtw or measurement"

def check : IO Unit := IO.ofExcept (shotInputs *> realtime)

end Tests.SourceExpr
