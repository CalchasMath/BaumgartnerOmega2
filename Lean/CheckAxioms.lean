import Baumgartner
import Lean.Util.CollectAxioms

/-! Check all declarations in the project and the bundled library,
including auxiliary declarations. Fail on any other axiom dependency. -/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for root in [`Baumgartner, `BAOmega2, `NoAronszajn] do
    let mut total : Nat := 0
    let mut modules : Nat := 0
    for mod in env.header.moduleNames, data in env.header.moduleData do
      if !root.isPrefixOf mod then continue
      modules := modules + 1
      for name in data.constNames do
        if (env.find? name).isNone then
          throwError "Missing declaration {name} in {mod}"
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} in {mod} depends on {ax}"
        total := total + 1
    if total == 0 then throwError "No declarations found for {root}"
    logInfo m!"{root} passed the axiom check for {total} declarations in {modules} modules"
