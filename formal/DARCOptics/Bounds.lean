import DARCOptics.Geometry

/-!
# A strain energy interval from optical changes

Let B be the reference tangent covariance and G = FᵀF the metric of the
mesh-free fit. The two observations are the trace and determinant of B and BG.
Their discriminants bound the missing material orientation. The gap identity
below is the key step. It does not require diagonalising either matrix.
-/

noncomputable section
open Matrix
namespace DARC.Optics

def Stats.disc (a : Stats) := a.tr^2 - 4 * a.det

/-- The squared ratio of the current to reference material area. -/
def areaRatioSq (a b : Stats) := b.det / a.det

def midpoint (a b : Stats) := a.tr * b.tr / (2 * a.det)
def radius (a b : Stats) := Real.sqrt (a.disc * b.disc) / (2 * a.det)

/-- Per-unit-stiffness bounds on the squared Frobenius norm of G − I. -/
def lower (a b : Stats) :=
  max 0 ((max 0 (|midpoint a b - 1| - radius a b))^2 + 1 - 2 * areaRatioSq a b)

def upper (a b : Stats) :=
  (|midpoint a b - 1| + radius a b)^2 + 1 - 2 * areaRatioSq a b

theorem gram_symm (F : ShellGradient) : gram F 1 0 = gram F 0 1 :=
  dotProduct_comm (F.col 1) (F.col 0)

theorem strain_identity (F : ShellGradient) :
    elastic 1 F = ((gram F).trace - 1)^2 + 1 - 2 * (gram F).det := by
  change 1 * (∑ i, ∑ j, ((gram F - 1) i j)^2) = _
  simp [Fin.sum_univ_succ, trace_fin_two, det_fin_two, gram_symm]
  ring

theorem ratio_exact {B : Cov2} (hb : B.PosDef) (G : Cov2) :
    areaRatioSq (stats B) (stats (B * G)) = G.det := by
  change (B * G).det / B.det = _
  rw [det_mul, mul_div_cancel_left₀ _ hb.det_pos.ne']

/-- The unobserved term is the square of the off-diagonal entry of BG − GB. -/
theorem gap_identity {B G : Cov2} (hb : B 1 0 = B 0 1) (hg : G 1 0 = G 0 1) :
    (stats B).disc * (stats (B * G)).disc -
      (B.trace * (B * G).trace - 2 * B.det * G.trace)^2 =
      4 * B.det * ((B * G - G * B) 0 1)^2 := by
  simp only [Stats.disc, stats, det_mul, det_fin_two, trace_fin_two, Matrix.sub_apply,
    mul_apply, Fin.sum_univ_two, hb, hg]
  ring

theorem trace_interval {B : Cov2} (hb : B.PosDef) {G : Cov2} (hg : G 1 0 = G 0 1) :
    |G.trace - midpoint (stats B) (stats (B * G))| ≤ radius (stats B) (stats (B * G)) := by
  have hd := hb.det_pos
  have hb2 : 0 < 2 * B.det := by positivity
  have hs : (B.trace * (B * G).trace - 2 * B.det * G.trace)^2 ≤
      (stats B).disc * (stats (B * G)).disc := by
    rw [← sub_nonneg, gap_identity (symmetric₂ hb) hg]
    positivity
  apply (le_div_iff₀ hb2).mpr
  rw [← abs_of_pos hb2, ← abs_mul]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have e : (G.trace - midpoint (stats B) (stats (B * G))) * (2 * B.det) =
      -(B.trace * (B * G).trace - 2 * B.det * G.trace) := by
    change (G.trace - B.trace * (B * G).trace / (2 * B.det)) * (2 * B.det) = _
    rw [sub_mul, div_mul_cancel₀ _ hb2.ne']
    ring
  rw [e, neg_sq]
  exact hs

private theorem square_interval {x m r : ℝ} (h : |x - m| ≤ r) :
    (max 0 (|m - 1| - r))^2 ≤ (x - 1)^2 ∧ (x - 1)^2 ≤ (|m - 1| + r)^2 := by
  have h₁ := abs_sub_abs_le_abs_sub (x - 1) (m - 1)
  have h₂ := abs_sub_abs_le_abs_sub (m - 1) (x - 1)
  rw [sub_sub_sub_cancel_right] at h₁ h₂
  rw [abs_sub_comm m x] at h₂
  have hl : max 0 (|m - 1| - r) ≤ |x - 1| :=
    max_le (abs_nonneg _) (by linarith)
  have hu : |x - 1| ≤ |m - 1| + r := by linarith
  rw [← sq_abs (x - 1)]
  exact ⟨(sq_le_sq₀ (le_max_left _ _) (abs_nonneg _)).mpr hl,
    (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hu)).mpr hu⟩

theorem energy_interval {B : Cov2} (hb : B.PosDef) (F : ShellGradient) :
    lower (stats B) (stats (B * gram F)) ≤ elastic 1 F ∧
    elastic 1 F ≤ upper (stats B) (stats (B * gram F)) := by
  have ⟨hl, hu⟩ := square_interval (trace_interval hb (gram_symm F))
  unfold lower upper
  refine ⟨max_le (elastic_nonneg _ zero_le_one _) ?_, ?_⟩
  · rw [strain_identity, ratio_exact hb]
    exact sub_le_sub (add_le_add_right hl 1) le_rfl
  · rw [strain_identity, ratio_exact hb]
    exact sub_le_sub (add_le_add_right hu 1) le_rfl

/-- Either circular tangent footprint makes the orientation ambiguity disappear. -/
theorem exact_of_round {B : Cov2} (hb : B.PosDef) (F : ShellGradient)
    (hr : (stats B).disc = 0 ∨ (stats (B * gram F)).disc = 0) :
    lower (stats B) (stats (B * gram F)) = elastic 1 F ∧
    upper (stats B) (stats (B * gram F)) = elastic 1 F := by
  have hz : radius (stats B) (stats (B * gram F)) = 0 := by
    rcases hr with h | h <;> simp [radius, h]
  have ⟨hl, hu⟩ := energy_interval hb F
  have he : upper (stats B) (stats (B * gram F)) ≤ lower (stats B) (stats (B * gram F)) := by
    simp only [upper, lower, hz, add_zero, sub_zero, max_eq_right (abs_nonneg (_ : ℝ))]
    exact le_max_right _ _
  exact ⟨le_antisymm hl (hu.trans he), le_antisymm (he.trans hl) hu⟩

end DARC.Optics
