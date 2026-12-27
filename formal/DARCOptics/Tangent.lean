import DARCOptics.Density
import DARCOptics.Probes

/-!
# A moving tangent basis from the actual mesh-free gradient

The upper triangular tangent map is expressed in an orthonormal frame at the
current patch. The first axis points along the first fitted tangent and the
third is the shell director. No external surface normal enters the calculation.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics

def area (F : ShellGradient) := √(gram F).det
def planar (F : ShellGradient) : Cov2 := (chol (gram F))ᵀ
def basis (F : ShellGradient) : VolumeGradient := frame F 1 * block (planar F)⁻¹ 1

theorem area_pos {F : ShellGradient} (hf : Regular F) : 0 < area F :=
  Real.sqrt_pos.mpr (gram_pos hf)

theorem gram_pd {F : ShellGradient} (hf : Regular F) : (gram F).PosDef := by
  have h : Function.Injective F.mulVec := by
    intro x y e
    apply Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det (gram F)).mpr (isUnit_iff_ne_zero.mpr (gram_pos hf).ne'))
    rw [gram, ← mulVec_mulVec, ← mulVec_mulVec, e]
  simpa only [gram, conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self F h

theorem planar_metric {F : ShellGradient} (hf : Regular F) :
    (planar F)ᵀ * planar F = gram F := by
  rw [planar, transpose_transpose]
  exact (tangent_factor (gram_pd hf)).2

theorem planar_det {F : ShellGradient} (hf : Regular F) : (planar F).det = area F := by
  have hd : 0 < (planar F).det := by
    rw [planar, det_transpose]
    exact (tangent_factor (gram_pd hf)).1
  rw [area, ← planar_metric hf, det_mul, det_transpose, Real.sqrt_mul_self hd.le]

theorem frame_det {F : ShellGradient} (hf : Regular F) (s : ℝ) :
    (frame F s).det = s * area F := by
  rw [frame, triad_det, smul_dotProduct, director, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, ← gram_det]
  have h := area_pos hf
  change s * ((area F)⁻¹ * (gram F).det) = _
  have hs : (gram F).det = (area F)^2 := (Real.sq_sqrt (gram_pos hf).le).symm
  nth_rw 1 [hs]
  field_simp

theorem block_transpose (M : Cov2) (s : ℝ) : (block M s)ᵀ = block Mᵀ s := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem block_one : block 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem block_det (M : Cov2) (s : ℝ) : (block M s).det = M.det * s := by
  simp [det_fin_three, det_fin_two, block]
  ring

theorem basis_ortho {F : ShellGradient} (hf : Regular F) :
    (basis F)ᵀ * basis F = 1 := by
  have hu := isUnit_iff_ne_zero.mpr ((planar_det hf).symm ▸ area_pos hf : 0 < (planar F).det).ne'
  rw [basis, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (frame F 1)ᵀ, frame_gram hf,
    block_transpose, block_mul, block_mul, ← planar_metric hf,
    Matrix.mul_assoc (planar F)ᵀ, mul_nonsing_inv _ hu, Matrix.mul_one,
    ← transpose_mul, mul_nonsing_inv _ hu, transpose_one, one_pow, one_mul, one_mul,
    block_one]

theorem basis_det {F : ShellGradient} (hf : Regular F) : (basis F).det = 1 := by
  rw [basis, det_mul, block_det, det_nonsing_inv, Ring.inverse_eq_inv, frame_det hf,
    planar_det hf, one_mul, mul_one, mul_inv_cancel₀ (area_pos hf).ne']

theorem basis_frame {F : ShellGradient} (hf : Regular F) (s : ℝ) :
    basis F * block (planar F) s = frame F s := by
  have hu : IsUnit (planar F).det := by
    rw [planar_det hf]
    exact isUnit_iff_ne_zero.mpr (area_pos hf).ne'
  rw [basis, Matrix.mul_assoc, block_mul, nonsing_inv_mul _ hu, one_mul]
  ext i j
  fin_cases j <;> simp [block, frame, triad, mul_apply, Fin.sum_univ_succ, mul_comm]

theorem basis_normal {F : ShellGradient} (hf : Regular F) :
    (basis F).col 2 = director (F.col 0) (F.col 1) := by
  ext i
  have he := congrArg (fun M : VolumeGradient => M i 2) (basis_frame hf 1)
  simpa [mul_apply, Fin.sum_univ_succ, block, frame, triad] using he

/-- The covariance in the moving tangent camera. -/
theorem facing_covariance (q : Splat) {F : ShellGradient} (hf : Regular F) (s : ℝ) :
    (basis F)ᵀ * q.target F s * basis F =
      block (planar F * q.tangent * (planar F)ᵀ) (s * q.normalVar * s) := by
  rw [Splat.target, transported_frame, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← basis_frame hf, ← Matrix.mul_assoc, basis_ortho hf, Matrix.one_mul,
    Matrix.mul_assoc _ (basis F * _)ᵀ, transpose_mul, Matrix.mul_assoc _ (basis F)ᵀ,
    basis_ortho hf, Matrix.mul_one, block_transpose, block_mul, block_mul]

theorem fit_delta {N : Type} [Fintype N] (μ : DARC.Measure N)
    (X : Cloud 2 N) (Y dY : Cloud 3 N) (inv : InverseAt μ X) :
    fit μ X (Y + dY) inv.B = fit μ X Y inv.B + fit μ X dY inv.B := by
  rw [fit, Matrix.add_mul, Matrix.add_mul]
  rfl

end DARC.Optics
