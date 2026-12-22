import RTMQ.Audit
import CatSeq.Audit
import Conversion.Audit
import Pipeline.Audit

/-! Offline inventory of the audited production modules, grouped by defining
module even when extensions use a different namespace. -/
open Lean

private def production (n : Name) :=
  [`CatSeq, `Scheduling, `RTMQ, `Conversion, `Pipeline].any (·.isPrefixOf n)

private def kind : ConstantInfo → String
  | .inductInfo _ => "type"
  | .ctorInfo _ => "constructor"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

run_cmd do
  let header := (← getEnv).header
  IO.println "module\tkind\tname\tline"
  for mod in header.moduleNames, data in header.moduleData do
    unless production mod do continue
    IO.println s!"{mod}\tmodule\t{mod}\t"
    for dep in data.imports do
      if production dep.module then IO.println s!"{mod}\timport\t{dep.module}\t"
    for info in data.constants do
      let line := (← findDeclarationRanges? info.name).map (fun p => toString p.range.pos.line)
      IO.println s!"{mod}\t{kind info}\t{privateToUserName info.name}\t{line.getD ""}"
