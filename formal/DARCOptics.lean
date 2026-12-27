import DARCOptics.JointLaws
import DARCOptics.Material
import DARCOptics.Observer
import DARCOptics.Correspondence

/-!
# DARC I. On the correspondence between mechanical deformation and specular light transport

Start with `DARC.Optics.Symmetry.correspondence`. The two physical channels
give an equivariant map in `Symmetry.calibration_equivariant`. The area-tagged
orbit, its stabiliser and the pointwise condition for strain recovery are
connected to normal-tracking observations by `Symmetry.observed_orbit`.
The tangent transport comes from `mesh_free_optics` and `Symmetry.shell_action`.
-/
