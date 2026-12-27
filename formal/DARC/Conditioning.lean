import DARC

noncomputable section
open Matrix
namespace DARC
variable {N K : Type} [Fintype N] [Fintype K] {d : ℕ}

-- Positive support spans in the dual formulation: no nonzero annihilator.
def Excites (μ : Measure N) (X : Cloud d N) : Prop :=
  ∀ v : Fin d → ℝ, v ≠ 0 → ∃ i, 0 < μ.weight i ∧ (v ᵥ* X) i ≠ 0

def response (μ : Measure N) (X : Cloud d N) (v : Fin d → ℝ) :=
  ∑ i, μ.weight i * ((v ᵥ* X) i)^2

theorem gram_response (μ : Measure N) (X : Cloud d N) (v : Fin d → ℝ) :
    v ⬝ᵥ (moment μ X *ᵥ v) = response μ X v := by
  unfold moment
  rw [← mulVec_mulVec, dotProduct_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  have e : (dualRows μ X *ᵥ v) i = μ.weight i * (v ᵥ* X) i := by
    simp only [mulVec, dualRows, of_apply, vecMul, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e]
  ring

theorem moment_pd (μ : Measure N) (X : Cloud d N) (h : Excites μ X) :
    (moment μ X).PosDef := by
  constructor
  · change (moment μ X)ᴴ = moment μ X
    rw [conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [moment, transpose_apply, mul_apply, dualRows, of_apply]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro v hv
    obtain ⟨i, hi, hx⟩ := h v hv
    rw [star_trivial, gram_response]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (μ.nonneg j) (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos hi (sq_pos_of_ne_zero hx)⟩

theorem rank_det (μ : Measure N) (X : Cloud d N) (h : Excites μ X) :
    0 < (moment μ X).det := (moment_pd μ X h).det_pos

def Lower (μ : Measure N) (X : Cloud d N) (ε : ℝ) : Prop :=
  ∀ v, ε * (∑ j, (v j)^2) ≤ response μ X v

theorem fit_noise (μ : Measure N) (X : Cloud d N) (inv : InverseAt μ X)
    (ε : ℝ) (h : Lower μ X ε) (Y Z : Cloud 3 N) :
    ε * (∑ a, ∑ b, ((fit μ X Y inv.B - fit μ X Z inv.B) a b)^2) ≤
      residualSq μ (Y - Z) := by
  let D := fit μ X (Y - Z) inv.B
  have e : fit μ X Y inv.B - fit μ X Z inv.B = D := by
    simp only [D, fit, Matrix.sub_mul]
  rw [e, Finset.mul_sum]
  have h1 : (∑ a, ε * ∑ b, (D a b)^2) ≤ residualSq μ (D * X) :=
    Finset.sum_le_sum fun a _ => h (D a)
  apply h1.trans
  have p := pythagoras μ X _ (normal_equation μ X (Y - Z) inv) (-D)
  change residualSq μ (D * X - (Y - Z) + -D * X) =
    residualSq μ (D * X - (Y - Z)) + residualSq μ (-D * X) at p
  rw [Matrix.neg_mul, show D * X - (Y - Z) + -(D * X) = -(Y - Z) by abel] at p
  simp only [residualSq, Matrix.neg_apply, neg_sq] at p
  exact (le_add_of_nonneg_left (residual_nonneg μ (D * X - (Y - Z)))).trans (le_of_eq p.symm)

theorem exists_lower (μ : Measure N) (X : Cloud d N) (h : Excites μ X) :
    ∃ ε : ℝ, 0 < ε ∧ Lower μ X ε := by
  let S := Metric.sphere (0 : Fin d → ℝ) 1
  let n := fun v : Fin d → ℝ => ∑ j, (v j)^2
  have nz : ∀ v ∈ S, v ≠ 0 := by
    intro v hv he
    simp [S, he] at hv
  have hn : ∀ v ∈ S, 0 < n v := by
    intro v hv
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (nz v hv)
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
  have scale (v : Fin d → ℝ) (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ S := by
    simp [S, norm_smul, norm_ne_zero_iff.mpr hv]
  by_cases hs : S.Nonempty
  · have hc : ContinuousOn (fun v => response μ X v / n v) S := by
      apply ContinuousOn.div
      · unfold response vecMul dotProduct
        fun_prop
      · unfold n
        fun_prop
      · exact fun v hv => (hn v hv).ne'
    obtain ⟨u,hu,hmin⟩ := (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn hs hc
    have hp : 0 < response μ X u := by
      rw [← gram_response, ← star_trivial u]
      simpa only [star_trivial] using (moment_pd μ X h).2 u (nz u hu)
    refine ⟨response μ X u / n u, div_pos hp (hn u hu), ?_⟩
    intro v
    by_cases hv : v = 0
    · simp [hv, response]
    have hs' := scale v hv
    have hle := (le_div_iff₀ (hn _ hs')).mp (hmin hs')
    have hn' (a : ℝ) : n (a • v) = a^2 * n v := by
      simp [n, mul_pow, Finset.mul_sum]
    have hr' (a : ℝ) : response μ X (a • v) = a^2 * response μ X v := by
      simp only [response, smul_vecMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    change response μ X u / n u * n (‖v‖⁻¹ • v) ≤ response μ X (‖v‖⁻¹ • v) at hle
    rw [hn', hr', mul_left_comm] at hle
    exact le_of_mul_le_mul_left hle (sq_pos_of_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv)))
  · refine ⟨1, one_pos, ?_⟩
    intro v
    by_cases hv : v = 0
    · simp [hv, response]
    exact (hs ⟨_,scale v hv⟩).elim

end DARC
