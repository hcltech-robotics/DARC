import DARCOptics

/-! Traverse the kernel declarations of both local libraries, including
private and compiler-generated auxiliaries. Share the visited set so that
large common dependencies in mathlib are traversed only once. -/

open Lean

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let mut declarations : Array Name := #[]
  let mut statements : Array String := #[]
  for (name, _) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    let some origin := env.header.moduleNames[i.toNat]? | continue
    unless (`DARC).isPrefixOf origin || (`DARCOptics).isPrefixOf origin do continue
    declarations := declarations.push name
    if (getOriginalConstKind? env name == some .thm) && (`DARC).isPrefixOf name &&
        !name.isInternal && !name.hasMacroScopes then
      statements := statements.push s!"{origin} {name}"
  if declarations.isEmpty then throwError "Local declarations missing"
  let (_, result) := ((declarations.forM CollectAxioms.collect).run env).run {}
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in result.axioms do
    unless allowed.contains ax do throwError "Unexpected axiom {ax}"
  for statement in statements.qsort (· < ·) do
    IO.println s!"THEOREM {statement}"
  IO.println s!"Checked {declarations.size} declarations including generated auxiliaries."
  IO.println s!"Axiom union {result.axioms.toList}"
