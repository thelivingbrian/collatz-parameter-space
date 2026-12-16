import Lean

open Lean

/-- Check every safe declaration in the compiled modules, including private helpers.
    Share the dependency traversal across declarations, as in Lean.collectAxioms. -/
def main (args : List String) : IO Unit := do
  let mods := args.toArray.map String.toName
  unless mods.contains `CollatzParameterSpace && mods.contains `Atlas do
    throw <| IO.userError "Missing proof library or Atlas in axiom audit"
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map fun m => { module := m }) {}
  let mut state : CollectAxioms.State := {}
  for mod in mods do
    let some idx := env.getModuleIdx? mod
      | throw <| IO.userError s!"Missing module {mod}"
    for info in env.header.moduleData[idx.toNat]!.constants do
      -- Compiler specializations include unsafe axioms. Safe proofs cannot use them.
      if info.isUnsafe then continue
      let decl := info.name
      let (_, next) := ((CollectAxioms.collect decl).run env).run state
      for ax in next.axioms do
        unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
          throw <| IO.userError s!"{mod}: {decl} depends on forbidden axiom {ax}"
      state := next
  IO.println s!"Checked axiom dependencies in {mods.size} modules."
