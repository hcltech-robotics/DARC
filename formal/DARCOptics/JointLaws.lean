import DARCOptics.Forward

/-!
# The two transported densities are actual Gaussian laws

A tilted spatial covariance admits an explicit triangular factorisation.
The slope density starts from the two-coordinate marginal of the standard
spatial law. This ties both integral formulae to probability measures with
the claimed covariance even for a non-axis-aligned input splat.
-/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory
namespace DARC.Optics

private def liftFactor (R : Cov2) (u : Vec 2) : VolumeGradient :=
  !![R 0 0,R 0 1,0;R 1 0,R 1 1,0;u 0,u 1,1]

private def fill (C : Cov2) (p : Vec 2) (t : ℝ) : VolumeGradient :=
  !![C 0 0,C 0 1,p 0; C 1 0,C 1 1,p 1; p 0,p 1,t]

private theorem lift_product (R : Cov2) (u : Vec 2) (a : ℝ) :
    liftFactor R u * block 1 a * (liftFactor R u)ᵀ =
      fill (R * Rᵀ) (R *ᵥ u) (u ⬝ᵥ u + a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [liftFactor, block, fill, mul_apply, Fin.sum_univ_succ, mulVec, dotProduct]
    <;> ring_nf

private theorem tilted_factor {S : VolumeGradient} (hs : S.PosDef) :
    ∃ A : VolumeGradient, 0 < A.det ∧ A * Aᵀ = S := by
  let R := chol (views S 0)
  have hr : 0 < R.det := (tangent_factor (view_pd hs 0)).1
  have hc : R * Rᵀ = views S 0 := (tangent_factor (view_pd hs 0)).2
  let p : Vec 2 := ![S 0 2,S 1 2]
  let u := R⁻¹ *ᵥ p
  let a := S 2 2 - u ⬝ᵥ u
  let B := liftFactor R u
  have hu : R *ᵥ u = p := by
    dsimp only [u]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hr.ne'), one_mulVec]
  have hS : B * block 1 a * Bᵀ = S := by
    dsimp only [B]
    rw [lift_product, hu, hc, show u ⬝ᵥ u + a = S 2 2 from add_sub_cancel _ _]
    have h (i : Fin 3) : S 2 i = S i 2 := by
      simpa only [star_trivial] using hs.isHermitian.apply i 2
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h _).symm
  have hb : 0 < B.det := by
    have hb : B.det = R.det := by
      simp [B, liftFactor, det_fin_two, det_fin_three]
    rwa [hb]
  have ha : 0 < a := by
    have hd := congrArg Matrix.det hS
    rw [det_mul, det_mul, det_transpose, block_det, det_one, one_mul] at hd
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hb.le hn) hb.le)) (hd.symm ▸ hs.det_pos)
  refine ⟨B * block 1 (Real.sqrt a),?_,?_⟩
  · rw [det_mul, block_det, det_one]
    positivity
  · rw [transpose_mul, block_transpose, transpose_one, ← Matrix.mul_assoc, Matrix.mul_assoc B,
      block_mul, Matrix.one_mul, Real.mul_self_sqrt ha.le, hS]

theorem spatial_law {S : VolumeGradient} (hs : S.PosDef) :
    IsGaussian (centred S) ∧ Law.centre (centred S) = 0 ∧ Law.cov (centred S) = S := by
  obtain ⟨A,hd,he⟩ := tilted_factor hs
  have hmap := centred_map hd (show (1:VolumeGradient).PosDef from PosDef.one)
  rw [Matrix.mul_one, he] at hmap
  obtain ⟨hg,hm,hc⟩ := centred_one
  haveI : IsGaussian (centred 1) := hg
  rw [← hmap, Law.centre_push, Law.cov_push, hm, hc, Matrix.mul_one, mulVec_zero, add_zero, he]
  exact ⟨Law.gaussian_push _ _ _,rfl,rfl⟩

private theorem slope_one_formula (p : Vec 2) :
    ENNReal.ofReal (slopePDF 1 p) = gaussianPDF 0 1 (p 0) * gaussianPDF 0 1 (p 1) := by
  simp only [gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ (p 0))]
  apply congrArg ENNReal.ofReal
  simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one, slopePDF, depth,
    peakDepth, det_one, Real.sqrt_one, inv_one, one_mulVec, dotProduct, Fin.sum_univ_two]
  rw [mul_mul_mul_comm _ (Real.exp _) _ (Real.exp _), ← Real.exp_add]
  congr 1
  · rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  · ring_nf

private theorem slope_product :
    slopeLaw 1 = MeasureTheory.Measure.pi (fun _ : Fin 2 => gaussianReal 0 1) := by
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  let k : ℝ × ℝ → ENNReal := fun p => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2
  have hp := measurable_gaussianPDF 0 1
  have hk : Measurable k := (hp.comp measurable_fst).mul (hp.comp measurable_snd)
  have he : slopeLaw 1 = volume.withDensity (k ∘ e) := by
    unfold slopeLaw
    apply congrArg (fun x => (volume : Law 2).withDensity x)
    exact funext slope_one_formula
  have hv : (volume : Law 2).map e = volume.prod volume := (measurePreserving_finTwoArrow volume).map_eq
  have h : (slopeLaw 1).map e = (MeasureTheory.Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)).map e := by
    rw [he, map_density _ e.measurable hk, hv, (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq,
      gaussianReal_of_var_ne_zero _ one_ne_zero, prod_withDensity hp hp]
  have h' := congrArg (fun μ => MeasureTheory.Measure.map e.symm μ) h
  simpa only [MeasurableEquiv.map_symm_map] using h'

theorem slope_marginal : projectLaw (centred 1) 1 = slopeLaw 1 := by
  have h := measurePreserving_snd.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => gaussianReal 0 1) 0)
  rw [slope_product, standard_product, projectLaw, Law.push, ← h.map_eq]
  apply congrArg (fun f : V3 → Vec 2 =>
    (MeasureTheory.Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)).map f)
  funext x i
  fin_cases i <;> simp [camera, axes, Matrix.one_apply, mulVec, dotProduct, Fin.tail]

theorem angular_law {P : Cov2} (hp : P.PosDef) :
    IsGaussian (slopeLaw P) ∧ Law.centre (slopeLaw P) = 0 ∧ Law.cov (slopeLaw P) = P := by
  obtain ⟨hg,hm,hc⟩ := centred_one
  haveI : IsGaussian (centred 1) := hg
  haveI : IsGaussian (slopeLaw 1) := by
    rw [← slope_marginal, projectLaw]
    exact Law.gaussian_push _ _ _
  have h0 : Law.centre (slopeLaw 1) = 0 := by
    rw [← slope_marginal, projectLaw, Law.centre_push, hm, mulVec_zero, add_zero]
  have h1 : Law.cov (slopeLaw 1) = 1 := by
    rw [← slope_marginal, projectLaw, Law.cov_push, hc, Matrix.mul_one, camera_rows]
  obtain ⟨hr,he⟩ := tangent_factor hp
  let M := (chol P)⁻¹ᵀ
  have hd : 0 < M.det := by
    dsimp only [M]
    rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_pos.mpr hr
  have hu : slopeMap M 1 = chol P := by
    dsimp only [M, slopeMap]
    rw [← transpose_nonsing_inv, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hr.ne'),
      transpose_transpose, one_smul]
  have hmap := slope_push hd zero_lt_one (show (1:Cov2).PosDef from PosDef.one)
  rw [roughness, spread, hu, Matrix.mul_one, he] at hmap
  rw [← hmap, Law.centre_push, Law.cov_push, h0, h1, Matrix.mul_one, mulVec_zero, add_zero, he]
  exact ⟨Law.gaussian_push _ _ _,rfl,rfl⟩

end DARC.Optics
