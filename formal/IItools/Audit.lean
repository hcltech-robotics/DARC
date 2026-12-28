import DARCII

/-! Check every local declaration, including private and generated ones.
Report the transitive axiom union for Part II separately and for both parts.
The named declarations below give independent, readable spot checks. -/

open Lean

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let mut allLocal : Array Name := #[]
  let mut added : Array Name := #[]
  let mut named : Array String := #[]
  for (name, info) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    let some origin := env.header.moduleNames[i.toNat]? | continue
    let second := (`DARCII).isPrefixOf origin
    unless second || (`DARC).isPrefixOf origin || (`DARCOptics).isPrefixOf origin do continue
    if let .axiomInfo _ := info then throwError "Local axiom {name} in {origin}"
    allLocal := allLocal.push name
    unless second do continue
    added := added.push name
    if getOriginalConstKind? env name == some .thm &&
        (`DARC.Optics.Signed).isPrefixOf name && !name.isInternal && !name.hasMacroScopes then
      named := named.push s!"{origin} {name}"
  if added.isEmpty || allLocal.size == added.size then throwError "Incomplete imports"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for t in named.qsort (· < ·) do
    IO.println s!"THEOREM {t}"
  for (label, names) in [("II", added), ("I+II", allLocal)] do
    let (_, result) := ((names.forM CollectAxioms.collect).run env).run {}
    for ax in result.axioms do
      unless allowed.contains ax do throwError "Unexpected axiom {ax}"
    IO.println s!"CHECKED {label} {names.size} declarations (including private and generated)"
    IO.println s!"AXIOMS {label} {result.axioms.toList}"

open DARC.Optics.Signed
#print axioms stabiliser_intersection
#print axioms joint_unique_iff
#print axioms directed_stabiliser_iff
#print axioms augmented_equivariance
#print axioms from_rays
#print axioms optical_reconstruction
#print axioms shell_reconstruction
#print axioms optical_existence_iff
#print axioms Validated.optical_fibre
#print axioms coupled_unique_iff
#print axioms signed_observability
#print axioms indistinguishable
#print axioms OneTilt.one_tilt_insufficient
#print axioms free_shear_obstruction
