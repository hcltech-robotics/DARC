import DARC.Dynamics
noncomputable section
open Filter
namespace DARC
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

-- For each tested pair x is the relative centre, v its relative step,
-- and r the sum of physical support radii plus any fixed clearance.
def Admissible (x v : Space3) (r : ℝ) : Prop :=
  r < ‖x‖ ∨ (r = ‖x‖ ∧ 0 ≤ inner ℝ x v)

theorem swept_clearance (x v : Space3) {r t : ℝ} (ht : 0 ≤ t)
    (h : t * ‖v‖ ≤ ‖x‖ - r) : r ≤ ‖x + t • v‖ := by
  have hh := norm_sub_norm_le x (-(t • v))
  rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at hh
  linarith

theorem touching_safe (x v : Space3) {t : ℝ} (ht : 0 ≤ t)
    (h : 0 ≤ inner ℝ x v) : ‖x‖ ≤ ‖x + t • v‖ := by
  have hh := norm_add_sq_real x (t • v)
  rw [real_inner_smul_right] at hh
  nlinarith [mul_nonneg ht h, sq_nonneg ‖t • v‖, norm_nonneg (x + t • v)]

theorem pair_cap (x v : Space3) {r : ℝ} (h : Admissible x v r) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ t : ℝ, 0 ≤ t → t ≤ cap → r ≤ ‖x + t • v‖ := by
  rcases h with h | ⟨he,hv⟩
  · have hd : 0 < ‖v‖ + 1 := by positivity
    refine ⟨(‖x‖ - r) / (‖v‖ + 1), div_pos (sub_pos.mpr h) hd, ?_⟩
    intro t ht hcap
    apply swept_clearance x v ht
    have := (le_div_iff₀ hd).mp hcap
    linarith
  · exact ⟨1, one_pos, fun _ ht _ => he ▸ touching_safe x v ht hv⟩

theorem eventual_safe_backtracking {P : Type} [Finite P] (x v : P → Space3) (r : P → ℝ)
    (had : ∀ p, Admissible (x p) (v p) (r p)) (f : ℝ → ℝ) (g σ β : ℝ)
    (hf : HasDerivAt f g 0) (hg : g < 0) (hs : 0 < σ) (hs1 : σ < 1)
    (hb : 0 < β) (hb1 : β < 1) :
    ∀ᶠ n : ℕ in atTop, 0 < β^n ∧ f (β^n) ≤ f 0 + β^n * (σ*g) ∧ f (β^n) < f 0 ∧
      ∀ p, ∀ t : ℝ, 0 ≤ t → t ≤ β^n → r p ≤ ‖x p + t • v p‖ := by
  have safe : ∀ᶠ n : ℕ in atTop, ∀ p, ∀ t : ℝ, 0 ≤ t → t ≤ β^n →
      r p ≤ ‖x p + t • v p‖ := by
    rw [eventually_all]
    intro p
    obtain ⟨cap,hc,hbound⟩ := pair_cap _ _ (had p)
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb1).eventually_lt_const hc]
      with n hn
    exact fun t ht htn => hbound t ht (htn.trans hn.le)
  filter_upwards [armijo f g σ β 1 hf hg hs hs1 hb hb1 one_pos, safe] with n ha hn
  exact ⟨ha.1,ha.2.2.1,ha.2.2.2,hn⟩

variable {P I : Type} [Fintype I]
def feasible (sep : P → StateVec I → Space3) (r : P → ℝ) :=
  ⋂ p, {z | r p ≤ ‖sep p z‖}

omit [Fintype I] in
theorem feasible_closed (sep : P → StateVec I → Space3) (r : P → ℝ)
    (h : ∀ p, Continuous (sep p)) : IsClosed (feasible sep r) :=
  isClosed_iInter fun p => isClosed_le continuous_const (h p).norm

theorem contact_minimum (sep : P → StateVec I → Space3) (r : P → ℝ)
    (h : ∀ p, Continuous (sep p)) (hne : (feasible sep r).Nonempty)
    (m : I → ℝ) (c m₀ : ℝ) (E : StateVec I → ℝ)
    (hc : 0 < c) (hm₀ : 0 < m₀) (hm : ∀ i, m₀ ≤ m i)
    (he : ∀ z ∈ feasible sep r, 0 ≤ E z) (hcont : ContinuousOn E (feasible sep r)) :
    ∃ z ∈ feasible sep r, IsMinOn (stepEnergy m c E) (feasible sep r) z :=
  step_exists m c m₀ E hc hm₀ hm _ (feasible_closed sep r h) hne he hcont

end DARC
