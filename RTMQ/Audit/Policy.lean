import Lean

namespace RTMQ.Audit

open Lean in
def checkProduction : Lean.Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    let n := privateToUserName name
    if (`Scheduling).isPrefixOf n || (`RTMQ).isPrefixOf n || (`CatSeq).isPrefixOf n ||
        (`Conversion).isPrefixOf n || (`Pipeline).isPrefixOf n then
      if info.isUnsafe then
        throwError "{name} rejected (non-safe declaration)"
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} rejected: depends on {dep}"

end RTMQ.Audit
