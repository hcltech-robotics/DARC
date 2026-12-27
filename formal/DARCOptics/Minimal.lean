import DARCOptics.Probes

/-!
# Why three scalar probe responses are insufficient

We allow arbitrary fixed positive definite tangent blocks, arbitrary positive
reference normal variances and a common unknown normal stretch. Each probe
reports only the sum of the three updated projected determinants. This is a
statement about that compression, not about access to individual images.
-/

noncomputable section
open Matrix Filter Topology
namespace DARC.Optics

def flat : ShellGradient := !![1,0; 0,1; 0,0]

theorem flat_gram : gram flat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flat, gram, mul_apply, Fin.sum_univ_succ]

theorem regular_of_gram_pos {F : ShellGradient} (h : 0 < (gram F).det) : Regular F := by
  apply crossProduct_ne_zero_iff_linearIndependent.mp
  intro hz
  rw [gram_det, hz, zero_dotProduct] at h
  exact lt_irrefl _ h

theorem flat_regular : Regular flat :=
  regular_of_gram_pos (by rw [flat_gram, det_one]; norm_num)

theorem elastic_zero_iff (F : ShellGradient) : elastic 1 F = 0 ↔ gram F = 1 := by
  change 1 * (∑ i, ∑ j, ((gram F - 1) i j)^2) = 0 ↔ _
  rw [one_mul]
  constructor
  · intro h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _).mp h
    ext i j
    have e := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp
      (hi i (Finset.mem_univ _)) j (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  · intro h
    simp [h]

/-- Construct the two tangent columns directly, including nonzero shear. -/
theorem realise_metric (M : Cov2) (hm : M 1 0 = M 0 1) (ha : 0 < M 0 0)
    (hd : 0 < M.det) : ∃ F : ShellGradient, Regular F ∧ gram F = M := by
  let a := Real.sqrt (M 0 0)
  let d := Real.sqrt M.det
  let F : ShellGradient := !![a, M 0 1 / a; 0, d / a; 0,0]
  have hp : 0 < a := Real.sqrt_pos.mpr ha
  have hs : a^2 = M 0 0 := Real.sq_sqrt ha.le
  have ht : d^2 = M.det := Real.sq_sqrt hd.le
  have e : gram F = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gram, F, mul_apply, Fin.sum_univ_succ, hm]
    · rw [← sq, hs]
    · field_simp
    · field_simp
    · rw [← sq, ← sq, div_pow, div_pow, hs, ht]
      field_simp
      rw [det_fin_two, hm]
      ring
  exact ⟨F, regular_of_gram_pos (e.symm ▸ hd), e⟩

/-- Near the undeformed state the four scalar coordinates really are
independent physical variables. W is the metric scaled by the squared stretch. -/
theorem realise_latent {J : ℝ} {W : Cov2} (hj : 0 < J) (hw : W 1 0 = W 0 1)
    (ha : 0 < W 0 0) (hd : 0 < W.det) :
    ∃ (F : ShellGradient) (s : ℝ), Regular F ∧ 0 < s ∧ (gram F).det = J ∧
      s^2 • gram F = W := by
  let r := Real.sqrt (W.det / J)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hd hj)
  have hs : r^2 = W.det / J := Real.sq_sqrt (div_pos hd hj).le
  have hdet : (r⁻¹ • W).det = J := by
    rw [det_smul, Fintype.card_fin, inv_pow, hs]
    field_simp
  obtain ⟨F,hf,he⟩ := realise_metric (r⁻¹ • W) (by simp [hw])
    (by simpa using mul_pos (inv_pos.mpr hr) ha) (by rwa [hdet])
  refine ⟨F,Real.sqrt r,hf,Real.sqrt_pos.mpr hr,by rwa [he],?_⟩
  rw [he, Real.sq_sqrt hr.le, smul_inv_smul₀ hr.ne']

private def rows (q : Fin 3 → Splat) : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i => let B := (q i).tangent; let v := (q i).normalVar
    ![B.det, v * B 0 0, 2 * v * B 0 1, v * B 1 1]

private theorem null_direction (A : Matrix (Fin 3) (Fin 4) ℝ) :
    ∃ z : Signals, z ≠ 0 ∧ A *ᵥ z = 0 := by
  by_contra hn
  have hi : Function.Injective A.mulVecLin := by
    intro x y h
    by_contra hxy
    exact hn ⟨x-y, sub_ne_zero.mpr hxy,
      show A.mulVecLin (x-y) = 0 by rw [map_sub, h, sub_self]⟩
  have he := LinearMap.finrank_le_finrank_of_injective hi
  norm_num [Module.finrank_pi] at he

private def perturbed (z : Signals) (t : ℝ) : Cov2 :=
  !![1 + t*z 1, t*z 2; t*z 2, 1 + t*z 3]

private theorem perturb (z : Signals) :
    ∃ t : ℝ, 0 < t ∧ 0 < 1 + t*z 0 ∧ 0 < perturbed z t 0 0 ∧ 0 < (perturbed z t).det := by
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t*z 0 :=
    continuousAt_const.eventually_lt (by fun_prop) (by simp)
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, 0 < perturbed z t 0 0 :=
    continuousAt_const.eventually_lt (by simp [perturbed]; fun_prop) (by simp [perturbed])
  have h₃ : ∀ᶠ t : ℝ in 𝓝 0, 0 < (perturbed z t).det :=
    continuousAt_const.eventually_lt (by simp [det_fin_two, perturbed]; fun_prop)
      (by simp [perturbed, det_fin_two])
  exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    ((h₁.and (h₂.and h₃)).filter_mono nhdsWithin_le_nhds)).exists


private theorem response_shift (q : Fin 3 → Splat) (z : Signals) (t : ℝ) (i : Fin 3) :
    response (q i).tangent (1+t*z 0) ((q i).normalVar • perturbed z t) =
      response (q i).tangent 1 ((q i).normalVar • (1 : Cov2)) + t * (rows q *ᵥ z) i := by
  simp [response, perturbed, rows, trace_fin_two, mul_apply, Fin.sum_univ_succ,
    mulVec, dotProduct, symmetric₂ (q i).tangent_pd]
  ring

private theorem identity_unique (q : Splat) {F : ShellGradient} {s : ℝ} (hg : gram F = 1)
    (he : response q.tangent (gram F).det ((q.normalVar * s^2) • gram F) =
      response q.tangent 1 (q.normalVar • (1 : Cov2))) : s^2 = 1 := by
  simp only [hg, det_one, response, Matrix.mul_smul, Matrix.mul_one,
    trace_smul, smul_eq_mul, add_right_inj] at he
  exact mul_left_cancel₀ q.normal_pos.ne' ((mul_right_cancel₀ q.tangent_pd.trace_pos.ne' he).trans
    (mul_one _).symm)

/-- Any three fixed probe designs yield a positive-cost deformation and
a zero-cost deformation with identical scalar responses. All probe weights
may be positive and independent. The same stretch acts on all three probes. -/
theorem three_insufficient (q : Fin 3 → Splat) :
    ∃ (F : ShellGradient) (s : ℝ), Regular F ∧ 0 < s ∧ elastic 1 flat = 0 ∧
      0 < elastic 1 F ∧ ∀ (i : Fin 3) (w : ℝ), 0 < w →
        signal (q i) w F s = signal (q i) w flat 1 := by
  obtain ⟨z,hz,hnull⟩ := null_direction (rows q)
  obtain ⟨t,ht,hj,ha,hd⟩ := perturb z
  obtain ⟨F,s,hf,hs,hJ,hW⟩ := realise_latent hj (W := perturbed z t) rfl ha hd
  have hsame : ∀ i, response (q i).tangent (gram F).det (((q i).normalVar * s^2) • gram F) =
      response (q i).tangent 1 ((q i).normalVar • (1 : Cov2)) := by
    intro i
    rw [hJ, MulAction.mul_smul, hW, response_shift, hnull, Pi.zero_apply, mul_zero, add_zero]
  have hne : gram F ≠ 1 := by
    intro hg
    have hsq := identity_unique (q 0) hg (hsame 0)
    rw [hg, det_one] at hJ
    rw [hsq, one_smul, hg] at hW
    have hentry : ∀ i j, (1 : Cov2) i j = perturbed z t i j := fun i j => by rw [← hW]
    apply hz
    funext i
    fin_cases i
    · exact (mul_eq_zero.mp (by linarith : t*z 0 = 0)).resolve_left ht.ne'
    · have e := hentry 0 0
      simp [perturbed, ht.ne'] at e
      exact e
    · have e := hentry 0 1
      simp [perturbed, ht.ne'] at e
      exact e
    · have e := hentry 1 1
      simp [perturbed, ht.ne'] at e
      exact e
  refine ⟨F,s,hf,hs,(elastic_zero_iff flat).mpr flat_gram,
    lt_of_le_of_ne (elastic_nonneg _ zero_le_one F)
      (Ne.symm (mt (elastic_zero_iff F).mp hne)), ?_⟩
  intro i w hw
  rw [signal_eq _ hw hf hs, signal_eq _ hw flat_regular zero_lt_one,
    flat_gram, det_one, one_pow, mul_one]
  exact hsame i

end DARC.Optics
