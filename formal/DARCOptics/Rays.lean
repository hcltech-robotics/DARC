import DARCOptics.Law

/-!
# Conserved Gaussian extinction and full parallel rays

Offsets are measured from the splat centre. Extinction is a scalar density
advected with the material. The determinant in the volume density expresses
conservation. A ray integrates the entire line through the Gaussian.
-/

noncomputable section
open Matrix Real MeasureTheory
namespace DARC.Optics

def volumeDensity (w : ℝ) (S : VolumeGradient) (x : V3) :=
  w / (2 * π * √(2 * π) * √S.det) * exp (-(x ⬝ᵥ S⁻¹ *ᵥ x) / 2)

def peakDepth (w : ℝ) (C : Cov2) := w / (2 * π * √C.det)

def depth (w : ℝ) (C : Cov2) (u : Vec 2) :=
  peakDepth w C * exp (-(u ⬝ᵥ C⁻¹ *ᵥ u) / 2)

/-- Density changes by the reciprocal volume Jacobian at corresponding offsets. -/
theorem advected (w : ℝ) {S A : VolumeGradient} (hs : S.PosDef) (ha : 0 < A.det) (x : V3) :
    volumeDensity w (A * S * Aᵀ) (A *ᵥ x) * A.det = volumeDensity w S x := by
  have hq : (A *ᵥ x) ⬝ᵥ (A * S * Aᵀ)⁻¹ *ᵥ (A *ᵥ x) = x ⬝ᵥ S⁻¹ *ᵥ x := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, Matrix.mulVec_mulVec,
      nonsing_inv_mul A (isUnit_iff_ne_zero.mpr ha.ne'), one_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec x A⁻¹ A,
      nonsing_inv_mul A (isUnit_iff_ne_zero.mpr ha.ne'), one_mulVec]
  have hd : (A * S * Aᵀ).det = A.det^2 * S.det := by
    rw [det_mul, det_mul, det_transpose]
    ring
  rw [volumeDensity, hq, hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le, volumeDensity]
  have hv := hs.det_pos
  field_simp

/-- Omitted coordinate of the xy, yz and zx cameras. -/
def omitted : Fin 3 → Fin 3 := ![2,0,1]
def axis (i : Fin 3) : V3 := Pi.single (omitted i) 1
def ray (i : Fin 3) (u : Vec 2) (t : ℝ) := (camera i)ᵀ *ᵥ u + t • axis i

theorem axis_zero (i : Fin 3) : camera i *ᵥ axis i = 0 := by
  rw [axis, mulVec_single_one]
  ext j
  fin_cases i <;> fin_cases j <;> simp [omitted, col, camera, axes, Matrix.one_apply]

theorem ray_rebuild (i : Fin 3) (x : V3) : ray i (camera i *ᵥ x) (x (omitted i)) = x := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [ray, camera, axes, omitted, axis, Matrix.one_apply, mulVec, dotProduct,
      mul_apply, Fin.sum_univ_succ]

theorem axis_precision (S : VolumeGradient) (i : Fin 3) :
    axis i ⬝ᵥ S⁻¹ *ᵥ axis i = (views S i).det / S.det := by
  rw [axis, single_dotProduct, mulVec_single_one, one_mul, col_apply, Matrix.inv_def,
    Ring.inverse_eq_inv, adjugate_fin_three]
  fin_cases i <;> simp [omitted, det_fin_two, axes, views, div_eq_mul_inv] <;> ring

private theorem axis_cross {S : VolumeGradient} (hs : S.PosDef) (i : Fin 3) (y : V3) :
    y ⬝ᵥ S⁻¹ *ᵥ axis i = axis i ⬝ᵥ S⁻¹ *ᵥ y := by
  have hsym : S⁻¹ᵀ = S⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hs.inv.isHermitian.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]

/-- Complete the square along a camera ray. Its centre along the ray may
depend on the detector offset when the 3D covariance has off-diagonal terms. -/
theorem ray_square {S : VolumeGradient} (hs : S.PosDef) (i : Fin 3) (u : Vec 2) :
    ∃ t₀ : ℝ, ∀ t : ℝ, ray i u t ⬝ᵥ S⁻¹ *ᵥ ray i u t =
      u ⬝ᵥ (views S i)⁻¹ *ᵥ u + (views S i).det / S.det * (t - t₀)^2 := by
  let v := (views S i)⁻¹ *ᵥ u
  let y := S *ᵥ ((camera i)ᵀ *ᵥ v)
  have hproj : camera i *ᵥ y = u := by
    dsimp only [y,v]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, project, Matrix.mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (view_pd hs i).det_pos.ne'), one_mulVec]
  have hy : S⁻¹ *ᵥ y = (camera i)ᵀ *ᵥ v := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec,
      nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hs.det_pos.ne'), one_mulVec]
  have ho : axis i ⬝ᵥ S⁻¹ *ᵥ y = 0 := by
    rw [hy, dotProduct_mulVec, vecMul_transpose, axis_zero, zero_dotProduct]
  have ht : y ⬝ᵥ S⁻¹ *ᵥ y = u ⬝ᵥ v := by
    rw [hy, dotProduct_mulVec, vecMul_transpose, hproj]
  refine ⟨y (omitted i), fun t => ?_⟩
  have hr : ray i u t = y + (t - y (omitted i)) • axis i := by
    have e := ray_rebuild i y
    rw [hproj, ray] at e
    have h₀ : (camera i)ᵀ *ᵥ u = y - y (omitted i) • axis i := eq_sub_iff_add_eq.mpr e
    rw [ray, h₀, sub_smul]
    abel
  rw [hr, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    axis_cross hs i y, ho, ht, axis_precision]
  simp only [smul_eq_mul, v]
  ring


private theorem integrate_square (f : ℝ → ℝ) (c d e z : ℝ) (hd : 0 < d) (he : 0 < e)
    (h : ∀ t, f t = c * exp (-(d / (2 * e)) * (t - z)^2)) :
    ∫ t : ℝ, f t = c * (√(2 * π) * √e / √d) := by
  have hq : π / (d / (2 * e)) = 2 * π * e / d := by
    field_simp
  rw [funext h, integral_const_mul,
    integral_sub_right_eq_self (fun t : ℝ => exp (-(d / (2 * e)) * t^2)) z,
    integral_gaussian, hq, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]

/-- Analytic optical depth along every complete parallel ray. -/
theorem integrate_ray (w : ℝ) {S : VolumeGradient} (hs : S.PosDef) (i : Fin 3) (u : Vec 2) :
    ∫ t : ℝ, volumeDensity w S (ray i u t) = depth w (views S i) u := by
  obtain ⟨z,h⟩ := ray_square hs i u
  have hd := (view_pd hs i).det_pos
  have he := hs.det_pos
  let c := w / (2 * π * √(2 * π) * √S.det) * exp (-(u ⬝ᵥ (views S i)⁻¹ *ᵥ u) / 2)
  refine (integrate_square _ c _ _ z hd he ?_).trans ?_
  · intro t
    dsimp only [volumeDensity, c]
    rw [h, mul_assoc _ (exp _) (exp _), ← Real.exp_add]
    congr 2
    ring
  · dsimp only [c, depth, peakDepth]
    have hπ := Real.pi_pos
    field_simp

private theorem planar_square {C : Cov2} (hc : C.PosDef) (x y : ℝ) :
    ![x,y] ⬝ᵥ C⁻¹ *ᵥ ![x,y] =
      x^2 / C 0 0 + C 0 0 / C.det * (y - C 0 1 * x / C 0 0)^2 := by
  have hd := hc.det_pos
  have hp : 0 < C 0 0 := by
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using hc.2 ![1,0] (by simp)
  rw [Matrix.inv_def, Ring.inverse_eq_inv, adjugate_fin_two]
  simp [mulVec, dotProduct, Fin.sum_univ_two, symmetric₂ hc]
  field_simp
  rw [det_fin_two, symmetric₂ hc]
  ring

/-- Integration across the detector conserves the entire optical depth budget. -/
theorem depth_mass (w : ℝ) {C : Cov2} (hc : C.PosDef) :
    ∫ x : ℝ, ∫ y : ℝ, depth w C ![x,y] = w := by
  have hd := hc.det_pos
  have hp : 0 < C 0 0 := by
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using hc.2 ![1,0] (by simp)
  let k := peakDepth w C * (√(2 * π) * √C.det / √(C 0 0))
  refine (integrate_square _ k 1 _ 0 zero_lt_one hp ?_).trans ?_
  · intro x
    let c := peakDepth w C * exp (-(x^2 / C 0 0) / 2)
    refine (integrate_square _ c _ _ (C 0 1 * x / C 0 0) hp hd ?_).trans ?_
    · intro y
      dsimp only [depth, c]
      rw [planar_square hc, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · have e : -(1 / (2 * C 0 0)) * (x - 0)^2 = -(x^2 / C 0 0) / 2 := by ring
      rw [e]
      dsimp only [k, c]
      ring
  · dsimp only [k, peakDepth]
    have hπ := Real.pi_pos
    rw [Real.sqrt_one]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring

end DARC.Optics
