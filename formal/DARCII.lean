import DARCOptics
import DARCII.Fibre
import DARCII.OneTilt
import DARCII.Shear

/-!
# DARC II. Signed motion from calibrated optical measurements

General principle: DARC.Optics.Signed.stabiliser_intersection and joint_unique_iff.
Instrument and physical model: signed_observability and optical_reconstruction.
All data, including incompatible ones: optical_existence_iff and coupled_unique_iff.
Remaining symmetries: Validated.optical_fibre, two_maps and rotation_family.
Limits: indistinguishable, OneTilt.one_tilt_insufficient and free_shear_obstruction.
-/
