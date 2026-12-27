import DARC
import Mathlib.Analysis.Calculus.Deriv.Slope
noncomputable section
open Filter Topology
namespace DARC
variable {I : Type} [Fintype I]

-- Free Cartesian coordinates expressed as displacements from the predictor.
abbrev StateVec (I : Type) := EuclideanSpace ℝ I
def stepEnergy (m : I → ℝ) (c : ℝ) (E : StateVec I → ℝ) (z : StateVec I) :=
  c * (∑ i, m i * (z i)^2) + E z

theorem step_bound (m : I → ℝ) (c m₀ : ℝ) (E : StateVec I → ℝ)
    (hc : 0 < c) (hm : ∀ i, m₀ ≤ m i) (z : StateVec I) (he : 0 ≤ E z) :
    c * m₀ * ‖z‖^2 ≤ stepEnergy m c E z := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact inertial_bound m (fun i => z i ^ 2) c m₀ _ hc.le hm (fun _ => sq_nonneg _) he

theorem step_exists (m : I → ℝ) (c m₀ : ℝ) (E : StateVec I → ℝ)
    (hc : 0 < c) (hm₀ : 0 < m₀) (hm : ∀ i, m₀ ≤ m i)
    (S : Set (StateVec I)) (hs : IsClosed S) (hne : S.Nonempty)
    (he : ∀ z ∈ S, 0 ≤ E z) (hcont : ContinuousOn E S) :
    ∃ z ∈ S, IsMinOn (stepEnergy m c E) S z := by
  obtain ⟨z₀,h₀⟩ := hne
  have hG : ContinuousOn (stepEnergy m c E) S := by
    unfold stepEnergy
    apply ContinuousOn.add _ hcont
    fun_prop
  have ht : Tendsto (fun z : StateVec I => c * m₀ * ‖z‖^2) (cocompact _) atTop := by
    exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_norm_cocompact_atTop).const_mul_atTop (mul_pos hc hm₀)
  apply hG.exists_isMinOn' hs h₀
  rw [eventually_inf_principal]
  filter_upwards [ht.eventually (eventually_ge_atTop (stepEnergy m c E z₀))] with z hz hzs
  exact hz.trans (step_bound m c m₀ E hc hm z (he z hzs))

-- A positive feasibility cap can be imposed before backtracking.
theorem armijo (f : ℝ → ℝ) (g σ β cap : ℝ) (hf : HasDerivAt f g 0) (hg : g < 0)
    (hs : 0 < σ) (hs1 : σ < 1) (hb : 0 < β) (hb1 : β < 1) (hc : 0 < cap) :
    ∀ᶠ n : ℕ in atTop, 0 < β^n ∧ β^n ≤ cap ∧
      f (β^n) ≤ f 0 + β^n * (σ*g) ∧ f (β^n) < f 0 := by
  have hlim : Tendsto (fun n : ℕ => β^n) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb1,
      Eventually.of_forall (fun n => pow_pos hb n)⟩
  have hslope := (hf.tendsto_slope_zero_right.comp hlim).eventually_lt_const
    (show g < σ*g by nlinarith)
  filter_upwards [hslope, (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb1).eventually_lt_const hc]
    with n hn ht
  have hp := pow_pos hb n
  simp only [Function.comp_apply, zero_add, smul_eq_mul] at hn
  have hstep := (inv_mul_lt_iff₀ hp).mp hn
  have hneg := mul_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg hs hg)
  exact ⟨hp, ht.le, by linarith, by linarith⟩

end DARC