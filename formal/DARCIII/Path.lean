import DARC.Mechanics

/-!
# Mechanics and one-sided error analysis

This module is independent of optics. It supplies the converse to the
straight-line clearance bound and the first-order room in an Armijo test.
-/

noncomputable section
open Filter Topology
namespace DARC.Optimisation

/-- At contact a strictly inward direction violates the constraint at an
arbitrarily short positive time, even if the far endpoint is clear. -/
theorem admissible_iff_segment (x v : Space3) (r : ℝ) :
    Admissible x v r ↔ ∃ cap : ℝ, 0 < cap ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ cap → r ≤ ‖x + t • v‖ := by
  refine ⟨pair_cap x v, ?_⟩
  rintro ⟨cap,hcap,hs⟩
  have h0 : r ≤ ‖x‖ := by simpa using hs 0 le_rfl hcap.le
  rcases h0.lt_or_eq with h|h
  · exact Or.inl h
  refine Or.inr ⟨h,?_⟩
  by_contra! hn
  let t := min cap (-inner ℝ x v / (‖v‖^2 + 1))
  have hp : 0 < t := lt_min hcap (div_pos (neg_pos.mpr hn) (by positivity))
  have ha : t * (‖v‖^2 + 1) ≤ -inner ℝ x v :=
    (le_div_iff₀ (by positivity : 0 < ‖v‖^2 + 1)).mp (min_le_right _ _)
  have hb : 2 * inner ℝ x v + t * ‖v‖^2 < 0 := by linarith
  have he := norm_add_sq_real x (t • v)
  rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hp] at he
  have hd : ‖x‖ ≤ ‖x + t • v‖ := h.ge.trans (hs t hp.le (min_le_left _ _))
  nlinarith only [he,pow_le_pow_left₀ (norm_nonneg x) hd 2,mul_neg_of_pos_of_neg hp hb]

private theorem right_steps {β : ℝ} (hb : 0 < β) (hb₁ : β < 1) :
    Tendsto (fun n : ℕ => β^n) atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb₁,
    Eventually.of_forall (fun n => pow_pos hb n)⟩

/-- The first-order margin is σg - g. A one-sided overestimate below
that rate can be paid for by the directional decrease. -/
theorem eventual_margin {f : ℝ → ℝ} {g σ β κ : ℝ} (hf : HasDerivAt f g 0)
    (hb : 0 < β) (hb₁ : β < 1) (hk : κ < σ * g - g) :
    ∀ᶠ n : ℕ in atTop, f (β^n) + κ * β^n < f 0 + β^n * (σ*g) := by
  have h := (hf.tendsto_slope_zero_right.comp (right_steps hb hb₁)).eventually_lt_const
    (show g < σ * g - κ by linarith)
  filter_upwards [h] with n hn
  simp only [Function.comp_apply, zero_add, smul_eq_mul] at hn
  have he := (inv_mul_lt_iff₀ (pow_pos hb n)).mp hn
  linarith

/-- The converse obstruction is about actual excess over the true energy.
A wide interval alone need not obstruct acceptance. -/
theorem eventual_shortfall {f : ℝ → ℝ} {g σ β κ : ℝ} (hf : HasDerivAt f g 0)
    (hb : 0 < β) (hb₁ : β < 1) (hk : σ * g - g < κ) :
    ∀ᶠ n : ℕ in atTop, f 0 + β^n * (σ*g) < f (β^n) + κ * β^n := by
  have h := (hf.tendsto_slope_zero_right.comp (right_steps hb hb₁)).eventually_const_lt
    (show σ * g - κ < g by linarith)
  filter_upwards [h] with n hn
  simp only [Function.comp_apply, zero_add, smul_eq_mul] at hn
  have he := (lt_inv_mul_iff₀ (pow_pos hb n)).mp hn
  linarith

end DARC.Optimisation
