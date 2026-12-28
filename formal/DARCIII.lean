import DARCII
import DARCIII.Contract
import DARCIII.Blind

/-!
# DARC III. Physical optimisation under optical ambiguity

The three entry points are:

* `DARC.Optimisation.Proposal.check_iff` for testing a specific joint output.
* `DARC.Optimisation.Evidence.raw_costs_iff` for what the observations alone
  determine about a calibrated membrane cost.
* `DARC.Optimisation.Proposal.backtracking_iff` for a sufficient-decrease
  guarantee uniform over independent optical explanations.

See also `DARC.Optimisation.Blind.opposite_slopes` and `identical_records`
for the temporal obstruction. The programme guide is at the project root.
-/
