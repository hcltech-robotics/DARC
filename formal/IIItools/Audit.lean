import DARCIII

/-! Check every local declaration, including private and generated ones.
Report the transitive axiom union for Part III separately and for all three parts.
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
    let third := (`DARCIII).isPrefixOf origin
    unless third || (`DARCII).isPrefixOf origin || (`DARC).isPrefixOf origin || (`DARCOptics).isPrefixOf origin do continue
    if info.isUnsafe || info.isPartial then throwError "Unsafe or partial declaration {name}"
    if let .axiomInfo _ := info then throwError "Local axiom {name} in {origin}"
    allLocal := allLocal.push name
    unless third do continue
    added := added.push name
    if getOriginalConstKind? env name == some .thm &&
        (`DARC.Optimisation).isPrefixOf name && !name.isInternal && !name.hasMacroScopes then
      named := named.push s!"{origin} {name}"
  if added.isEmpty || allLocal.size == added.size then throwError "Incomplete imports"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for t in named.qsort (· < ·) do
    IO.println s!"THEOREM {t}"
  for (label, names) in [("III", added), ("I+II+III", allLocal)] do
    let (_, result) := ((names.forM CollectAxioms.collect).run env).run {}
    for ax in result.axioms do
      unless allowed.contains ax do throwError "Unexpected axiom {ax}"
    IO.println s!"CHECKED {label} {names.size} declarations (including private and generated)"
    IO.println s!"AXIOMS {label} {result.axioms.toList}"

open DARC.Optimisation
#print axioms Proposal.check_iff
#print axioms Proposal.transfer
#print axioms Proposal.output_iff
#print axioms Proposal.candidate_backtracking_iff
#print axioms Proposal.run_bound
#print axioms Evidence.checks_iff
#print axioms Evidence.unique_response_iff
#print axioms Evidence.raw_costs_iff
#print axioms Evidence.unique_cost_iff
#print axioms Evidence.no_reference_iff
#print axioms Poisson.strain_formula
#print axioms Poisson.completed_square
#print axioms Poisson.cost_nonneg
#print axioms Poisson.oriented_range
#print axioms Poisson.minimising_trace_iff
#print axioms Evidence.poisson_costs_iff
#print axioms Evidence.poisson_unique_iff
#print axioms Poisson.half_compression_ratio
#print axioms Poisson.half_compression_increase_iff
#print axioms Batch.totals_iff
#print axioms Batch.robust_iff
#print axioms Batch.divided_iff
#print axioms Proposal.certifies_iff
#print axioms Proposal.sound
#print axioms Proposal.backtracking_iff
#print axioms Proposal.eventual_refusal
#print axioms Proposal.observed_backtracking_iff
#print axioms Blind.identical_records
#print axioms Blind.opposite_slopes
#print axioms Blind.persistent_ambiguity
