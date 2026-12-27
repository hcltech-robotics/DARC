import DARCOptics.Tangent

/-!
# Affine microrelief and its Gaussian slope law

Attach a height graph to a material splat. A tangent step v on a facet with
slope p gains height p · v. Let the tangent plane deform by M and the height
by h. The slope map below is forced by this kinematic assumption. The slope
covariance is a separate material quantity from the spatial covariance.
-/

noncomputable section
open Matrix Real MeasureTheory
namespace DARC.Optics

def slopeMap (M : Cov2) (h : ℝ) : Cov2 := h • M⁻¹ᵀ
def pullSlope (M : Cov2) (h : ℝ) (p : Vec 2) := h⁻¹ • Mᵀ *ᵥ p

theorem slope_forced {M : Cov2} (hm : 0 < M.det) (h : ℝ) (p q : Vec 2) :
    (∀ v : Vec 2, q ⬝ᵥ M *ᵥ v = h * (p ⬝ᵥ v)) ↔ q = slopeMap M h *ᵥ p := by
  have hu := isUnit_iff_ne_zero.mpr hm.ne'
  constructor
  · intro hq
    apply dotProduct_eq
    intro v
    have e := hq (M⁻¹ *ᵥ v)
    rw [mulVec_mulVec, mul_nonsing_inv M hu, one_mulVec] at e
    rw [e, slopeMap, smul_mulVec, smul_dotProduct, smul_eq_mul, dotProduct_mulVec, mulVec_transpose]
  · rintro rfl v
    rw [slopeMap, smul_mulVec, smul_dotProduct, smul_eq_mul, mulVec_transpose,
      dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul M hu, vecMul_one]

theorem slope_det (M : Cov2) (h : ℝ) : (slopeMap M h).det = h^2 / M.det := by
  rw [slopeMap, det_smul, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv,
    Fintype.card_fin, div_eq_mul_inv]

theorem slope_inverse {M : Cov2} (hm : 0 < M.det) {h : ℝ} (hh : 0 < h) (p : Vec 2) :
    slopeMap M h *ᵥ pullSlope M h p = p := by
  rw [slopeMap, pullSlope, smul_mulVec, mulVec_smul, mulVec_mulVec, ← transpose_mul,
    mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm.ne'), transpose_one, one_mulVec,
    smul_smul, mul_inv_cancel₀ hh.ne', one_smul]

def spread (M C : Cov2) := M * C * Mᵀ
def roughness (M : Cov2) (h : ℝ) (P : Cov2) := spread (slopeMap M h) P

theorem spread_pd {M C : Cov2} (hm : 0 < M.det) (hc : C.PosDef) : (spread M C).PosDef := by
  have hu : IsUnit M := (isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hm.ne')
  simpa only [spread, conjTranspose_eq_transpose_of_trivial] using
    hc.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hu)

theorem roughness_pd {M P : Cov2} (hm : 0 < M.det) {h : ℝ} (hh : 0 < h) (hp : P.PosDef) :
    (roughness M h P).PosDef :=
  spread_pd (by rw [slope_det]; positivity) hp

theorem spread_compose (A B C : Cov2) :
    spread A (spread B C) = spread (A * B) C := by
  simp only [spread, transpose_mul, Matrix.mul_assoc]

theorem roughness_compose (A B : Cov2) (h k : ℝ) (P : Cov2) :
    roughness A h (roughness B k P) = roughness (A * B) (h * k) P := by
  rw [roughness, roughness, spread_compose, roughness, slopeMap, slopeMap, slopeMap,
    Matrix.mul_inv_rev, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Pointwise transport with the area Jacobian, including off-axis samples. -/
theorem spread_density {M C : Cov2} (hm : 0 < M.det) (hc : C.PosDef) (w : ℝ) (x : Vec 2) :
    depth w (spread M C) (M *ᵥ x) * M.det = depth w C x := by
  have hu := isUnit_iff_ne_zero.mpr hm.ne'
  have hq : (M *ᵥ x) ⬝ᵥ (spread M C)⁻¹ *ᵥ (M *ᵥ x) = x ⬝ᵥ C⁻¹ *ᵥ x := by
    rw [spread, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
      nonsing_inv_mul M hu, one_mulVec, ← mulVec_mulVec, mulVec_mulVec x M⁻¹ M,
      nonsing_inv_mul M hu, one_mulVec]
  have hd : (spread M C).det = M.det^2 * C.det := by
    rw [spread, det_mul, det_mul, det_transpose]
    ring
  rw [depth, hq, depth, peakDepth, peakDepth, hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le]
  have he := hc.det_pos
  have hπ := Real.pi_pos
  field_simp

/-- A probability density on projected area in slope space. -/
def slopePDF (P : Cov2) (p : Vec 2) := depth 1 P p

theorem slope_mass {P : Cov2} (hp : P.PosDef) :
    ∫ x : ℝ, ∫ y : ℝ, slopePDF P ![x,y] = 1 := depth_mass 1 hp

theorem slope_pos {P : Cov2} (hp : P.PosDef) (p : Vec 2) : 0 < slopePDF P p := by
  have hd := hp.det_pos
  unfold slopePDF depth peakDepth
  positivity

theorem slope_transfer {M P : Cov2} (hm : 0 < M.det) {h : ℝ} (hh : 0 < h)
    (hp : P.PosDef) (p : Vec 2) :
    slopePDF (roughness M h P) p = M.det / h^2 * slopePDF P (pullSlope M h p) := by
  have e := spread_density (M := slopeMap M h) (by rw [slope_det]; positivity)
    hp 1 (pullSlope M h p)
  rw [slope_inverse hm hh, slope_det] at e
  rw [slopePDF, roughness, slopePDF, ← e]
  field_simp

def slopeLaw (P : Cov2) : Law 2 :=
  volume.withDensity fun p => ENNReal.ofReal (slopePDF P p)

/-- Actual pushforward of the slope measure, for every measurable set. -/
theorem slope_push {M P : Cov2} (hm : 0 < M.det) {h : ℝ} (hh : 0 < h)
    (hp : P.PosDef) : Law.push (slopeLaw P) (slopeMap M h) 0 = slopeLaw (roughness M h P) := by
  let A := slopeMap M h
  have ha : 0 < A.det := by dsimp [A]; rw [slope_det]; positivity
  let f := A.mulVec
  let g := fun x => ENNReal.ofReal (slopePDF (spread A P) x)
  have hf : Measurable f := (continuous_const.matrix_mulVec continuous_id).measurable
  have hg : Measurable g := by
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    unfold slopePDF depth
    fun_prop
  have he : (fun x => ENNReal.ofReal (slopePDF P x)) = ENNReal.ofReal A.det • (g ∘ f) := by
    funext x
    rw [slopePDF, ← spread_density ha hp 1 x, ENNReal.ofReal_mul' ha.le, mul_comm]
    rfl
  have hv : (volume : Law 2).map f = ENNReal.ofReal |A.det⁻¹| • volume :=
    Real.map_matrix_volume_pi_eq_smul_volume_pi ha.ne'
  simp only [Law.push, add_zero]
  change (slopeLaw P).map f = volume.withDensity g
  rw [slopeLaw, he, withDensity_smul _ (hg.comp hf), MeasureTheory.Measure.map_smul,
    map_density _ hf hg, hv, withDensity_smul_measure, smul_smul, abs_of_pos (inv_pos.mpr ha),
    ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_smul]

end DARC.Optics
