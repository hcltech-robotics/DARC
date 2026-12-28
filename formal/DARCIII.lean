import DARCII
import DARCIII.Contract
import DARCIII.Blind
import DARCIII.PoissonEvidence
import DARCIII.PoissonExamples

/-!
# DARC III. Physical optimisation under optical ambiguity

Main entry points:

* `DARC.Optimisation.Proposal.check_iff` for testing a specific joint output.
* `DARC.Optimisation.Evidence.raw_costs_iff` for what the observations alone
  determine about a calibrated membrane cost.
* `DARC.Optimisation.Evidence.poisson_costs_iff` and
  `DARC.Optimisation.Evidence.poisson_unique_iff` for isotropic plate stretching
  at any prescribed admissible Poisson ratio.
* `DARC.Optimisation.Proposal.backtracking_iff` for a sufficient-decrease
  guarantee uniform over independent optical explanations.

See also `DARC.Optimisation.Blind.opposite_slopes` and `identical_records`
for the temporal obstruction. The programme guide is at the project root.
-/
