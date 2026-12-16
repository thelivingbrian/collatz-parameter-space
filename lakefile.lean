import Lake
open Lake DSL

package collatz_parameter_space where
  version := v!"0.1.0"
  moreLeanArgs := #["-DwarningAsError=true"]

lean_lib CollatzParameterSpace where
  -- Check new proof modules even before they are imported by the Atlas.
  globs := #[`CollatzParameterSpace.*, `Atlas]

@[default_target]
target proofAudit pkg : Unit := do
  let some lib ← findLeanLib? `CollatzParameterSpace
    | error "Missing proof library"
  let mods ← (← lib.modules.fetch).await
  let build ← lib.leanArts.fetch
  build.mapM fun _ => do
    proc {
      cmd := (← getLean).toString
      args := #["-DwarningAsError=true", "--run", "scripts/CheckAxioms.lean"] ++
        mods.map (·.name.toString)
      cwd := pkg.dir
      env := ← getAugmentedEnv
    }
