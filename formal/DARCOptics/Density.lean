import DARCOptics.Rays
import Mathlib.Data.Real.StarOrdered

/-!
# The ray density and the probability law agree

Construct the measure directly from the unit extinction density. Identify the
identity case with the product of three independent standard normals, then
use a positive-determinant change of variables for the material and shell maps.
-/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory
namespace DARC.Optics

def centred (S : VolumeGradient) : Law 3 :=
  volume.withDensity (fun x => ENNReal.ofReal (volumeDensity 1 S x))

theorem map_density {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : MeasureTheory.Measure X) {f : X → Y} (hf : Measurable f)
    {g : Y → ENNReal} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext1 s hs
  rw [MeasureTheory.Measure.map_apply hf hs, withDensity_apply _ (hf hs),
    withDensity_apply _ hs, setLIntegral_map hs hg hf]
  rfl

theorem centred_map {A S : VolumeGradient} (ha : 0 < A.det) (hs : S.PosDef) :
    Law.push (centred S) A 0 = centred (A * S * Aᵀ) := by
  let g := fun x => ENNReal.ofReal (volumeDensity 1 (A * S * Aᵀ) x)
  have hg : Measurable g := by
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    unfold volumeDensity
    fun_prop
  let f := A.mulVec
  have hf : Measurable f := (continuous_const.matrix_mulVec continuous_id).measurable
  have e : (fun x => ENNReal.ofReal (volumeDensity 1 S x)) =
      ENNReal.ofReal A.det • (g ∘ f) := by
    funext x
    rw [← advected 1 hs ha x, ENNReal.ofReal_mul' ha.le, mul_comm]
    rfl
  have he : (volume : Law 3).map f = ENNReal.ofReal |A.det⁻¹| • volume :=
    Real.map_matrix_volume_pi_eq_smul_volume_pi ha.ne'
  simp only [Law.push, add_zero]
  change (centred S).map f = volume.withDensity g
  rw [centred, e, withDensity_smul _ (hg.comp hf), MeasureTheory.Measure.map_smul,
    map_density _ hf hg, he, withDensity_smul_measure, smul_smul, abs_of_pos (inv_pos.mpr ha),
    ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_smul]

private def coords : V3 ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private theorem coords_preserves (μ : MeasureTheory.Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving coords (MeasureTheory.Measure.pi fun _ => μ) (μ.prod (μ.prod μ)) :=
  ((MeasurePreserving.id μ).prod (measurePreserving_finTwoArrow μ)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0)

private def iid : Law 3 := MeasureTheory.Measure.pi fun _ => gaussianReal 0 1

private theorem iid_gaussian : IsGaussian iid := by
  let L : (ℝ × ℝ × ℝ) →ₗ[ℝ] V3 := {
    toFun := fun p => ![p.1,p.2.1,p.2.2]
    map_add' := by intro x y; ext i; fin_cases i <;> rfl
    map_smul' := by intro r x; ext i; fin_cases i <;> rfl }
  have he : (⇑coords.symm) = ⇑L.toContinuousLinearMap := by
    funext x
    apply coords.injective
    rw [MeasurableEquiv.apply_symm_apply]
    rfl
  have h := (coords_preserves (gaussianReal 0 1)).symm coords |>.map_eq
  rw [he] at h
  rw [iid, ← h]
  infer_instance

private theorem iid_centre : Law.centre iid = 0 := by
  funext i
  have he : iid.map (fun x => x i) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 1) i).map_eq
  have h := integral_map (μ := iid) (φ := fun x => x i)
    (continuous_apply i).aemeasurable (f := fun x => x) continuous_id.aestronglyMeasurable
  rw [he, integral_id_gaussianReal] at h
  exact h.symm

private theorem iid_cov : Law.cov iid = 1 := by
  haveI : IsGaussian iid := iid_gaussian
  ext i j
  change covariance (fun x => x i) (fun x => x j) iid = _
  by_cases h : i = j
  · subst j
    have he : iid.map (fun x => x i) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 1) i).map_eq
    rw [covariance_self (continuous_apply i).aemeasurable, Matrix.one_apply_eq]
    have hv := variance_map (μ := iid) (X := id) (Y := fun x => x i)
      measurable_id.aemeasurable (continuous_apply i).aemeasurable
    rw [he, variance_id_gaussianReal] at hv
    exact hv.symm
  · rw [Matrix.one_apply_ne h]
    have hi : iIndepFun (fun i : Fin 3 => fun x : V3 => x i) iid :=
      iIndepFun_pi (μ := fun _ : Fin 3 => gaussianReal 0 1) (X := fun _ => id)
        (fun _ => measurable_id.aemeasurable)
    exact (hi.indepFun h).covariance_eq_zero
      (IsGaussian.memLp_dual iid (ContinuousLinearMap.proj i) 2 (by simp))
      (IsGaussian.memLp_dual iid (ContinuousLinearMap.proj j) 2 (by simp))


private theorem iid_formula (x : V3) :
    ENNReal.ofReal (volumeDensity 1 1 x) =
    gaussianPDF 0 1 (x 0) * (gaussianPDF 0 1 (x 1) * gaussianPDF 0 1 (x 2)) := by
  simp only [gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ (x 1)),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ (x 0))]
  apply congrArg ENNReal.ofReal
  simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one,
    volumeDensity, det_one, Real.sqrt_one, inv_one, one_mulVec, dotProduct, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have h : 2 * Real.pi = (Real.sqrt (2 * Real.pi))^2 :=
    (Real.sq_sqrt (by positivity)).symm
  have hd : 2 * Real.pi * Real.sqrt (2 * Real.pi) = Real.sqrt (2 * Real.pi)^3 := by
    nth_rw 1 [h]
    ring
  rw [hd, mul_mul_mul_comm _ (Real.exp _) _ (Real.exp _), ← Real.exp_add,
    mul_mul_mul_comm _ (Real.exp _) _ (Real.exp _), ← Real.exp_add]
  congr 1
  · ring
  · congr 1
    ring!

private theorem iid_eq : iid = centred 1 := by
  let g : ℝ × ℝ × ℝ → ENNReal := fun p =>
    gaussianPDF 0 1 p.1 * (gaussianPDF 0 1 p.2.1 * gaussianPDF 0 1 p.2.2)
  have hp := measurable_gaussianPDF 0 1
  have hg : Measurable g := (hp.comp measurable_fst).mul
    ((hp.comp (measurable_fst.comp measurable_snd)).mul (hp.comp (measurable_snd.comp measurable_snd)))
  have he : centred 1 = volume.withDensity (g ∘ coords) := by
    unfold centred
    apply congrArg (fun f => (volume : Law 3).withDensity f)
    funext x
    exact iid_formula x
  have hv : (volume : Law 3).map coords = volume.prod (volume.prod volume) :=
    (coords_preserves volume).map_eq
  have h : iid.map coords = (centred 1).map coords := by
    rw [iid, (coords_preserves (gaussianReal 0 1)).map_eq, he,
      map_density _ coords.measurable hg, hv, gaussianReal_of_var_ne_zero _ one_ne_zero,
      prod_withDensity hp hp]
    exact prod_withDensity hp ((hp.comp measurable_fst).mul (hp.comp measurable_snd))
  have h' := congrArg (fun μ => MeasureTheory.Measure.map coords.symm μ) h
  simpa only [MeasurableEquiv.map_symm_map] using h'

theorem standard_product :
    centred 1 = MeasureTheory.Measure.pi (fun _ : Fin 3 => gaussianReal 0 1) :=
  iid_eq.symm

theorem centred_one :
    IsGaussian (centred 1) ∧ Law.centre (centred 1) = 0 ∧ Law.cov (centred 1) = 1 := by
  rw [← iid_eq]
  exact ⟨iid_gaussian,iid_centre,iid_cov⟩


/-- Positive-diagonal lower Cholesky factor. -/
def chol (B : Cov2) : Cov2 :=
  let a := Real.sqrt (B 0 0)
  !![a,0;B 0 1/a,Real.sqrt B.det/a]

theorem tangent_factor {B : Cov2} (hb : B.PosDef) :
    0 < (chol B).det ∧ chol B * (chol B)ᵀ = B := by
  have hp : 0 < B 0 0 := by
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using hb.2 ![1,0] (by simp)
  let a := Real.sqrt (B 0 0)
  let d := Real.sqrt B.det
  have ha : 0 < a := Real.sqrt_pos.mpr hp
  have hd : 0 < d := Real.sqrt_pos.mpr hb.det_pos
  have ha' : a^2 = B 0 0 := Real.sq_sqrt hp.le
  have hd' : d^2 = B.det := Real.sq_sqrt hb.det_pos.le
  let R : Cov2 := !![a,0;B 0 1/a,d/a]
  change 0 < R.det ∧ R * Rᵀ = B
  unfold R
  constructor
  · simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, zero_mul, sub_zero]
    positivity
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, symmetric₂ hb]
    · rw [← sq, ha']
    · field_simp
    · field_simp
    · rw [← sq, ← sq, div_pow, div_pow, ha', hd']
      field_simp
      rw [det_fin_two, symmetric₂ hb]
      ring

private theorem source_factor (q : Splat) : ∃ A : VolumeGradient, 0 < A.det ∧ A * Aᵀ = q.source := by
  let R := chol q.tangent
  obtain ⟨hr,he⟩ := tangent_factor q.tangent_pd
  change 0 < R.det at hr
  change R * Rᵀ = _ at he
  let a := Real.sqrt q.normalVar
  have ha : 0 < a := Real.sqrt_pos.mpr q.normal_pos
  refine ⟨q.chart.basis * block R a,?_,?_⟩
  · have hd : (block R a).det = R.det * a := by
      simp [block, det_fin_three, det_fin_two]
      ring
    rw [det_mul, show q.chart.basis.det = 1 from q.chart.oriented, hd, one_mul]
    exact mul_pos hr ha
  · have ht : (block R a)ᵀ = block Rᵀ a := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hs : a*a = q.normalVar := Real.mul_self_sqrt q.normal_pos.le
    rw [transpose_mul, ht, ← Matrix.mul_assoc, Matrix.mul_assoc q.chart.basis,
      block_mul, he, hs]
    rfl

/-- No existence assumption about a prior distribution is needed. -/
theorem source_law (q : Splat) :
    IsGaussian (centred q.source) ∧ Law.centre (centred q.source) = 0 ∧
    Law.cov (centred q.source) = q.source := by
  obtain ⟨A,hd,he⟩ := source_factor q
  have ho : (1 : VolumeGradient).PosDef := PosDef.one
  have hmap := centred_map hd ho
  rw [Matrix.mul_one, he] at hmap
  obtain ⟨hg,hm,hc⟩ := centred_one
  haveI : IsGaussian (centred 1) := hg
  rw [← hmap, Law.centre_push, Law.cov_push, hm, hc, Matrix.mul_one,
    mulVec_zero, add_zero, he]
  exact ⟨Law.gaussian_push _ _ _,rfl,rfl⟩

/-- The very density integrated in `pixel` is the centred law of the
deformed splat. Physical translations act separately on its centre. -/
theorem ray_law (q : Splat) {F : ShellGradient} (hf : Regular F) {s : ℝ} (hs : 0 < s) :
    let ν := centred (q.target F s)
    move (centred q.source) q F s 0 = ν ∧ IsGaussian ν ∧ Law.centre ν = 0 ∧
    Law.cov ν = q.target F s ∧ observe ν = views (q.target F s) ∧
    ∀ i u, depth 1 (observe ν i) u =
      ∫ t : ℝ, volumeDensity 1 (q.target F s) (ray i u t) := by
  obtain ⟨hg,hm,hc⟩ := source_law q
  haveI : IsGaussian (centred q.source) := hg
  have he : move (centred q.source) q F s 0 = centred (q.target F s) := by
    simp only [move, hm, mulVec_zero, sub_zero]
    exact centred_map (completion_positive q.chart hf hs) q.source_pd
  have hp := pushforward (centred q.source) q hc hf hs 0
  dsimp only at hp
  rw [he] at hp
  haveI : IsGaussian (centred (q.target F s)) := hp.1
  have ho := observe_eq (centred (q.target F s))
  rw [hp.2.2.1] at ho
  refine ⟨he,hp.1,hp.2.1,hp.2.2.1,ho,?_⟩
  intro i u
  rw [ho, integrate_ray _ (q.target_pd hf hs)]

end DARC.Optics
