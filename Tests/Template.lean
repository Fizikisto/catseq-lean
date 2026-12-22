import CatSeq.Dialect.Time.FromExpr

namespace Tests.Template
open CatSeq CatSeq.Template

private def reject (r : Except String α) (why : String) : Except String Unit := do
  match r with
  | .error e => unless e == why do throw s!"expected '{why}', got '{e}'"
  | .ok _ => throw s!"expected rejection: {why}"

example : Duration.ofPs? (-8000) = some (-8·ns) ∧
    (Duration.checkedNs (-5)).isOk = false ∧
    (1.5·us).cycles = 375 ∧ (1·ms).cycles = 250_000 ∧ (1·s).cycles = 250_000_000 ∧
    (1·MHz).toFtw? = some 0x010624dd ∧ (0.5·FS).toAp0 = 0x40000 := by decide

example (n : Int) : ((4 * n)·ns : Duration).cycles = n := by
  change (4 * n) / 4 = n
  omega

private def width : Field := ⟨"width", .duration 3·us, .duration 8·us⟩
private def delay : Field := ⟨"delay", .duration 1·us, .duration 2·us⟩

private def timing : Except String Unit := do
  let s ← Schema.create [width, delay, ⟨"drive", .frequency (-1·MHz), .frequency 1·MHz⟩]
  let w ← s.duration "width"
  let d ← s.duration "delay"
  let marker := w + d
  let gap := marker - w
  unless gap.lower == 1·us && gap.upper == 2·us do throw "lost shared width"
  let signed := w - (2 : Int) * d
  unless signed.lower == -1·us && signed.upper == 6·us do throw "incorrect mixed-sign bounds"
  let finish ← w.join (marker + 1·us)
  let tie ← w.join (.fixed 3·us)
  reject (w.join (.fixed 5·us)) "crossing template frontiers"
  reject (s.duration "drive") "'drive' is not a duration"
  reject (s.duration "absent") "unknown parameter 'absent'"
  for (a, b) in [(8·us, 1·us), (3·us, 2·us), (5·us, 1.5·us), (8·us, 1·us)] do
    let shot ← s.bind [("delay", .duration b), ("drive", .frequency 0·Hz), ("width", .duration a)]
    unless gap.eval shot == b && tie.eval shot == a && signed.eval shot == a - 2 * b &&
        finish.eval shot == a + b + 1·us do throw "symbolic and concrete times differ"

private def invalid : Except String Unit := do
  reject (Schema.create [width, width]) "duplicate parameter declaration"
  reject (Schema.create [{width with name := ""}]) "empty parameter name"
  reject (Schema.create [{width with upper := .duration 2·us}]) "reversed parameter range"
  reject (Schema.create [{width with upper := .phase 90·deg}]) "parameter bounds have different units"
  let s ← Schema.create [width]
  reject (s.bind []) "missing parameter 'width'"
  reject (s.bind [("x", .duration 5·us)]) "unknown parameter 'x'"
  let arg := ("width", Value.duration 4·us)
  reject (s.bind [arg, arg]) "duplicate parameter assignment"
  reject (s.bind [("width", .frequency 1·MHz)]) "parameter assignment has wrong units"
  reject (s.bind [("width", .duration 9·us)]) "parameter outside declared range"
  reject (Duration.checkedNs 3001) "nanoseconds off the 4 ns grid"
  let empty ← Schema.create []
  let shot ← empty.bind []
  unless (Time.fixed 4·ns).eval shot == 4·ns do throw "empty schema changed constant"
  let angles ← Schema.create [⟨"angle", .phase 0·deg, .phase 90·deg⟩]
  let _ ← angles.bind [("angle", .phase 90·deg)]
  reject (angles.bind [("angle", .phase 180·deg)]) "parameter outside declared range"

-- The Host computes a reciprocal and a calibrated step function. Only the
-- resulting bounded duration participates in the symbolic time expression.
private def nonlinear : Except String Unit := do
  let s ← Schema.create [⟨"rate", .frequency 100·kHz, .frequency 500·kHz⟩]
  let i ← s.index "rate"
  let rate (b : Binding s) : Except String Freq := do
    let .frequency f := b.values[i] | throw "expected frequency"
    return f
  let period : Derived s := ⟨width, fun b => do
    let f ← rate b
    let numerator := (1·s).cycles * (1·Hz).uHz
    unless numerator % f.uHz == 0 do throw "period off grid"
    return .duration ⟨numerator / f.uHz⟩⟩
  let gain : Derived s := ⟨⟨"gain", .amplitude 0·FS, .amplitude 0.5·FS⟩, fun b => do
    let table := [((100·kHz).uHz.toNat, 0.1·FS), ((200·kHz).uHz.toNat, 0.4·FS)]
    let some a := Amp.fromTable table (← rate b).uHz.toNat | throw "missing calibration"
    return .amplitude a⟩
  let projection ← s.project [period, gain]
  let endTime := (← projection.outputs.duration "width") + 2·us
  let ctx : Source.Scope := {schema := projection.outputs}
  let amp ← Source.Expr.parameter ctx "gain" .amplitude
  let duration ← Source.Expr.parameter ctx "width" .duration
  let stamp := Source.Expr.binary .addTime duration (.lit 2·us)
  let bindRate (f : Freq) := (s.bind [("rate", .frequency f)]).bind projection.eval
  for (f, t, a) in [(125·kHz, 10·us, 0.1·FS), (200·kHz, 7·us, 0.4·FS)] do
    let b ← bindRate f
    unless endTime.eval b == t && (← stamp.host b) == t && (← amp.host b) == a &&
        (← (Source.Expr.encode .ap0 amp).host b) == a.toAp0 do throw "nonlinear projection"
  reject (bindRate 300·kHz) "width: period off grid"
  reject (bindRate 500·kHz) "parameter outside declared range"
  reject (s.project [period, period]) "duplicate parameter declaration"
  let bad ← s.project [{period with compute := fun _ => .ok (.frequency 200·kHz)}]
  reject (bad.eval (← s.bind [("rate", .frequency 200·kHz)])) "parameter assignment has wrong units"

-- Nonlinear derived inputs can violate a timer bound strictly inside the
-- box even though both endpoints satisfy it. Binding must check the result.
private def interiorViolation : Except String Unit := do
  let s := Schema.ticks 0 100
  let projected ← s.project [⟨⟨"gap",.duration ⟨11⟩,.duration ⟨2510⟩⟩, fun b => do
    let x := b.values[0].scalar - 50
    return .duration ⟨10 + x*x⟩⟩]
  let atTick (n : Int) := (s.bind [("ticks",.duration ⟨n⟩)]).bind projected.eval
  discard (atTick 0)
  discard (atTick 100)
  reject (atTick 50) "parameter outside declared range"

def check : IO Unit := IO.ofExcept do
  interiorViolation
  timing
  invalid
  nonlinear

end Tests.Template
