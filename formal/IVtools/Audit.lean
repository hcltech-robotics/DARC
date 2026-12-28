import DARCIV

/-! Check every local declaration, including private and generated ones.
Report the transitive axiom union for Part IV separately and for all four parts.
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
    let fourth := (`DARCIV).isPrefixOf origin || (`DARCIVContinuum).isPrefixOf origin
    unless fourth || (`DARCIII).isPrefixOf origin || (`DARCII).isPrefixOf origin || (`DARC).isPrefixOf origin || (`DARCOptics).isPrefixOf origin do continue
    if info.isUnsafe || info.isPartial then throwError "Unsafe or partial declaration {name}"
    if let .axiomInfo _ := info then throwError "Local axiom {name} in {origin}"
    allLocal := allLocal.push name
    unless fourth do continue
    added := added.push name
    if getOriginalConstKind? env name == some .thm &&
        (`DARCIV).isPrefixOf name && !name.isInternal && !name.hasMacroScopes then
      named := named.push s!"{origin} {name}"
  if added.isEmpty || allLocal.size == added.size then throwError "Incomplete imports"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for t in named.qsort (· < ·) do
    IO.println s!"THEOREM {t}"
  for (label, names) in [("IV", added), ("I+II+III+IV", allLocal)] do
    let (_, result) := ((names.forM CollectAxioms.collect).run env).run {}
    for ax in result.axioms do
      unless allowed.contains ax do throwError "Unexpected axiom {ax}"
    IO.println s!"CHECKED {label} {names.size} declarations (including private and generated)"
    IO.println s!"AXIOMS {label} {result.axioms.toList}"

#print axioms DARCIV.Continuum.Optima.costs
#print axioms DARCIV.Continuum.scan_spec
#print axioms DARCIV.Continuum.two_iff
#print axioms DARCIV.Continuum.Protocol.exact_strategy_iff
#print axioms DARCIV.Continuum.Geometry.three_scans
#print axioms DARCIV.Continuum.Sensor.from_snapshots
#print axioms DARCIV.Continuum.run_two_iff
#print axioms DARCIV.Continuum.policy_iff
#print axioms DARCIV.Continuum.Protocol.enumerate_iff
#print axioms DARCIV.Continuum.compact_noisy_iff
#print axioms DARCIV.Continuum.connected_obstruction
#print axioms DARCIV.Continuum.collapse_iff
#print axioms DARCIV.Continuum.Boundary.table_only
#print axioms DARCIV.Continuum.Guard.promised
#print axioms DARCIV.Continuum.Refinement.refine_iff
#print axioms DARCIV.Continuum.Precision.pointwise_only
#print axioms DARCIV.Acquisition.sign_iff
#print axioms DARCIV.Acquisition.energy_correct
#print axioms DARCIV.Acquisition.motion_correct
#print axioms DARCIV.Intrinsic.membrane_change
#print axioms DARCIV.Sharp.sharp
#print axioms DARCIV.Sharp.task_gap
#print axioms DARCIV.Sharp.every_detector
#print axioms DARCIV.Oblique.strict_tilts
#print axioms DARCIV.Unknown.no_picker
#print axioms DARCIV.Menu.Rig.greedy_iff
#print axioms DARCIV.Menu.Rig.one_pose_iff
#print axioms DARCIV.Menu.Rig.sound
