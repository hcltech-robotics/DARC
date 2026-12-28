import DARCII.Reconstruction
import DARCOptics.Observer

/-!
# Reconstructing the Part I shell step in observer coordinates

The normal is tracked, while the in-plane axes can be chosen independently
at each endpoint. Neither the material tangent nor the map being recovered
is used to orient a detector within its tangent plane.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics.Signed

def relativeTangent (p q : Pose) (F H : ShellGradient) : Cov2 :=
  q.inPlane H * (p.inPlane F)⁻¹

theorem in_plane_positive {p : Pose} {F : ShellGradient} (hf : Regular F)
    (hp : p.tracks F) : 0 < (p.inPlane F).det :=
  (p.local_metric hf hp).2.symm ▸ area_pos hf

theorem relative_positive {p q : Pose} {F H : ShellGradient}
    (hf : Regular F) (hh : Regular H) (hp : p.tracks F) (hq : q.tracks H) :
    0 < (relativeTangent p q F H).det := by
  rw [relativeTangent, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
  exact mul_pos (in_plane_positive hh hq) (inv_pos.mpr (in_plane_positive hf hp))

theorem relative_on_tangents {p : Pose} (q : Pose) {F : ShellGradient} (H : ShellGradient)
    (hf : Regular F) (hp : p.tracks F) :
    relativeTangent p q F H * p.inPlane F = q.inPlane H := by
  rw [relativeTangent, Matrix.mul_assoc, nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (in_plane_positive hf hp).ne'), Matrix.mul_one]

/-- A change of observer axes changes the matrix of the tangent map but
cancels from the reconstructed world step. -/
theorem shell_coordinates {p q : Pose} {F H : ShellGradient}
    (hf : Regular F) (hh : Regular H) (hp : p.tracks F) (hq : q.tracks H) (ν : ℝ) :
    shellMap F H ν =
      worldStep p q (relativeTangent p q F H) (heightStep F H ν) := by
  have he : shellMap F H ν * frame F 1 =
      worldStep p q (relativeTangent p q F H) (heightStep F H ν) * frame F 1 := by
    rw [shell_on_frame hf hh, worldStep, Matrix.mul_assoc, p.split_frame hf hp,
      Matrix.mul_assoc, block_mul, relative_on_tangents q H hf hp, ← q.split_frame hh hq,
      ← Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp q.ortho, Matrix.one_mul]
  have hu : IsUnit (frame F 1).det := by
    rw [frame_det hf, one_mul]
    exact isUnit_iff_ne_zero.mpr (area_pos hf).ne'
  have e := congrArg (fun A : Cov3 => A * (frame F 1)⁻¹) he
  simpa only [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one] using e

theorem shell_tangent_image {F H : ShellGradient} (hf : Regular F) (hh : Regular H) (ν : ℝ) :
    shellMap F H ν * F = H := by
  have e := shell_on_frame hf hh ν 1
  ext i j
  fin_cases j
  · exact congrArg (fun A : Cov3 => A i 0) e
  · exact congrArg (fun A : Cov3 => A i 1) e

/-- The hypothesis on the mixed column refers to the full covariance in
the observed reference frame. No independence of the two Part I forms
or knowledge of the reference deformation enters the inverse. -/
theorem shell_reconstruction {p q : Pose} (i j : Rig) (x y : V3)
    {F H : ShellGradient} (hf : Regular F) (hh : Regular H)
    (hp : p.tracks F) (hq : q.tracks H)
    {S : Cov3} (hs : S.PosDef) (hb : mixedColumn (localCov p S) ≠ 0)
    {ν w : ℝ} (hv : 0 < ν) (hw : 0 < w) :
    let r := i.measure p w S x
    let t := j.measure q w (carry (shellMap F H ν) S) y
    readMotion i j r t = relativeTangent p q F H ∧
      readBulk i j r t = heightStep F H ν ∧
      readWorld p q i j r t = shellMap F H ν ∧ readWorld p q i j r t * F = H := by
  have ht : 0 < heightStep F H ν := div_pos hv (tangent_step_pos hf hh)
  have e := optical_reconstruction p q i j x y hs hb (relative_positive hf hh hp hq) ht hw hw
  rw [← shell_coordinates hf hh hp hq] at e
  dsimp only at e ⊢
  exact ⟨e.1,e.2.1,e.2.2,by rw [e.2.2,shell_tangent_image hf hh]⟩

/-- The block reference constructor from Part I cannot supply this signed
cue, even if the observer chooses arbitrary in-plane axes. -/
theorem aligned_splat_zero (r : Splat) {p : Pose} {F : ShellGradient}
    (hf : Regular F) (hp : p.tracks F) (s : ℝ) :
    mixedColumn (localCov p (r.target F s)) = 0 := by
  have rt : (frame F s)ᵀ * p.axes = (block (p.inPlane F) s)ᵀ := by
    simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose
      (p.split_frame hf hp s)
  rw [localCov, Splat.target, transported_frame, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (frame F s)ᵀ, rt, p.split_frame hf hp, block_transpose,
    block_mul, block_mul]
  ext k
  fin_cases k <;> rfl

end DARC.Optics.Signed
