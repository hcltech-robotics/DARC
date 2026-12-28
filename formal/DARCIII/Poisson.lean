import DARCIII.Range

/-!
# The stretching energy of an isotropic plate

The spatial congruence fixes the determinant of the metric and allows a
closed interval of traces. For the plate law the centre of the quadratic
in the trace moves from 1 to 1 + ν. We keep the Young modulus and thickness
in the density, so the bounds are energies per unit reference area.
-/

noncomputable section
open Matrix
namespace DARC.Optimisation.Poisson
open Optics

/-- Young's modulus, thickness and the Poisson ratio of the material. -/
structure Material where
  Y : ℝ
  H : ℝ
  ν : ℝ
  young : 0 < Y
  thickness : 0 < H
  lower_bound : -1 < ν
  upper_bound : ν < 1 / 2

variable (p : Material)

/-- The elastic prefactor for strain (G − I)/2. -/
def scale : ℝ := p.Y * p.H / (8 * (1 + p.ν))

theorem scale_pos : 0 < scale p := by
  have h : 0 < 1 + p.ν := by linarith [p.lower_bound]
  exact div_pos (mul_pos p.young p.thickness) (mul_pos (by norm_num) h)

private theorem denom_pos : 0 < 1 - p.ν := by linarith [p.upper_bound]

/-- Stretching term in a material frame orthonormal at rest. -/
def density (G : Cov2) : ℝ :=
  scale p * (Optimisation.density G + p.ν / (1 - p.ν) * (G.trace - 2)^2)

def cost (N : Cov2) : ℝ := density p (Nᵀ * N)

/-- In orthonormal material coordinates the Green strain is (G − I)/2.
The factor 1/8 in the metric formula includes the square of this half. -/
theorem strain_formula (G : Cov2) :
    let S := (2 : ℝ)⁻¹ • (G - 1)
    density p G = p.Y * p.H / (2 * (1 + p.ν)) *
      ((S * S).trace + p.ν / (1 - p.ν) * S.trace^2) := by
  let S := (2 : ℝ)⁻¹ • (G - 1)
  have ht : S.trace = (G.trace - 2) / 2 := by
    simp [S, trace_fin_two]
    ring
  have hs : Optimisation.density G = 4 * (S * S).trace := by
    simp [Optimisation.density, S, trace_fin_two, det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply]
    ring
  change density p G = p.Y * p.H / (2 * (1 + p.ν)) *
    ((S * S).trace + p.ν / (1 - p.ν) * S.trace^2)
  rw [density, scale, ht, hs]
  have hp : 0 < 1 + p.ν := by linarith [p.lower_bound]
  have hd := denom_pos p
  field_simp
  ring

/-- A zero Poisson ratio recovers the original energy up to stiffness. -/
theorem cost_at_zero (h : p.ν = 0) (N : Cov2) :
    cost p N = p.Y * p.H / 8 * Optimisation.cost N := by
  simp [cost, density, scale, h, Optimisation.cost]

/-- For determinant j, the energy is strictly increasing in the squared
distance q of the trace from 1 + ν. -/
def value (j q : ℝ) : ℝ := scale p * (q / (1 - p.ν) + 1 + p.ν - 2*j)

theorem completed_square (G : Cov2) :
    density p G = value p G.det ((G.trace - (1 + p.ν))^2) := by
  unfold density Optimisation.density value
  congr 1
  have h := denom_pos p
  field_simp
  ring

theorem value_strictMono (j : ℝ) : StrictMono (value p j) := by
  intro x y h
  unfold value
  apply mul_lt_mul_of_pos_left _ (scale_pos p)
  linarith only [div_lt_div_of_pos_right h (denom_pos p)]

private theorem value_surjective (j e : ℝ) : ∃ q, value p j q = e := by
  refine ⟨(e / scale p - 1 - p.ν + 2*j) * (1 - p.ν), ?_⟩
  rw [value, mul_div_cancel_right₀ _ (denom_pos p).ne']
  have hs := scale_pos p
  field_simp
  ring

/-- This also covers negative Poisson ratios. The isotropic part and the
traceless part of the strain have positive coefficients separately. -/
theorem cost_nonneg (N : Cov2) : 0 ≤ cost p N := by
  let G := Nᵀ * N
  have hg : G 1 0 = G 0 1 := by
    change (Nᵀ * N) 1 0 = (Nᵀ * N) 0 1
    rw [← flat_mul]
    exact gram_symm _
  have hdisc : 0 ≤ G.trace^2 - 4*G.det := by
    rw [trace_fin_two, det_fin_two, hg]
    nlinarith [sq_nonneg (G 0 0 - G 1 1), sq_nonneg (G 0 1)]
  have hd := denom_pos p
  have hp : 0 < 1 + p.ν := by linarith [p.lower_bound]
  change 0 ≤ density p G
  rw [completed_square, value]
  apply mul_nonneg (scale_pos p).le
  calc
    0 ≤ (G.trace^2 - 4 * G.det) / 2 +
        (1 + p.ν) * (G.trace - 2)^2 / (2 * (1 - p.ν)) := by positivity
    _ = _ := by field_simp; ring

/-- The optical trace interval with both axes of the final covariance
prescribed. The final rotation aligns the target and preserves the metric. -/
theorem trace_range {B D N : Cov2} (hb : B.PosDef) (hn : 0 < N.det)
    (hd : spread N B = D) (t : ℝ) :
    (∃ M : Cov2, 0 < M.det ∧ spread M B = D ∧ (Mᵀ * M).trace = t) ↔
      |t - midpoint (stats B) (stats D)| ≤ radius (stats B) (stats D) := by
  constructor
  · rintro ⟨M, _, hm, rfl⟩
    have h := trace_interval hb (gram_symm (flat * M))
    rw [flat_mul, ← spectrum, hm] at h
    exact h
  · intro ht
    have hs : stats (B * gram (flat * N)) = stats D := by rw [flat_mul, ← spectrum, hd]
    obtain ⟨F,hf,htr,hcov⟩ := realise_trace hb (flat_good hn) (t := t) (by rwa [hs])
    have hp : 0 < (planar F).det := by rw [planar_det hf]; exact area_pos hf
    have hh : stats (spread (planar F) B) = stats D := by
      rw [spectrum, planar_metric hf, same_stats auxiliary B 1 1 (flat_good hn) hf
        (hcov auxiliary 1 1), hs]
    obtain ⟨Q,hq,ho,hD⟩ := align (spread_pd hp hb) (hd ▸ spread_pd hn hb) hh
    refine ⟨Q * planar F, by rwa [det_mul, hq, one_mul], by rwa [← spread_compose], ?_⟩
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, ho, Matrix.one_mul,
      planar_metric hf, htr]

/-- Every intermediate distance is attained, including when c is interior. -/
private theorem square_range {m r c q : ℝ} (hr : 0 ≤ r) :
    (∃ t : ℝ, |t - m| ≤ r ∧ (t - c)^2 = q) ↔
      (max 0 (|m - c| - r))^2 ≤ q ∧ q ≤ (|m - c| + r)^2 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h₁ := abs_sub_abs_le_abs_sub (t - c) (m - c)
    have h₂ := abs_sub_abs_le_abs_sub (m - c) (t - c)
    rw [sub_sub_sub_cancel_right] at h₁ h₂
    rw [abs_sub_comm m t] at h₂
    rw [← sq_abs (t - c)]
    exact ⟨(sq_le_sq₀ (le_max_left _ _) (abs_nonneg _)).mpr
        (max_le (abs_nonneg _) (by linarith)),
      (sq_le_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg _) hr)).mpr (by linarith)⟩
  · rintro ⟨hl,hu⟩
    let d := Real.sqrt q
    have hd : d^2 = q := Real.sq_sqrt ((sq_nonneg _).trans hl)
    have hn : 0 ≤ d := Real.sqrt_nonneg _
    have h₁ : |m-c| - r ≤ d :=
      (le_max_right _ _).trans ((sq_le_sq₀ (le_max_left _ _) hn).mp (by rwa [hd]))
    have h₂ : d ≤ |m-c| + r :=
      (sq_le_sq₀ hn (add_nonneg (abs_nonneg _) hr)).mp (by rwa [hd])
    rcases le_total c m with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₁ h₂
      exact ⟨c+d, abs_le.mpr ⟨by linarith, by linarith⟩, by nlinarith⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₁ h₂
      exact ⟨c-d, abs_le.mpr ⟨by linarith, by linarith⟩, by nlinarith⟩

def lower (b d : Stats) : ℝ :=
  value p (areaRatioSq b d) ((max 0 (|midpoint b d - (1 + p.ν)| - radius b d))^2)

def upper (b d : Stats) : ℝ :=
  value p (areaRatioSq b d) ((|midpoint b d - (1 + p.ν)| + radius b d)^2)

private theorem on_fibre {B D M : Cov2} (hb : B.PosDef) (hm : spread M B = D) :
    cost p M = value p (areaRatioSq (stats B) (stats D)) (((Mᵀ * M).trace - (1 + p.ν))^2) := by
  rw [cost, completed_square, ← hm, spectrum, ratio_exact hb]

/-- The complete image of the oriented footprint fibre under the plate law. -/
theorem oriented_range {B D N : Cov2} (hb : B.PosDef) (hn : 0 < N.det)
    (hd : spread N B = D) (e : ℝ) :
    (∃ M : Cov2, 0 < M.det ∧ spread M B = D ∧ cost p M = e) ↔
      lower p (stats B) (stats D) ≤ e ∧ e ≤ upper p (stats B) (stats D) := by
  have hr : 0 ≤ radius (stats B) (stats D) :=
    div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hb.det_pos.le)
  obtain ⟨q, rfl⟩ := value_surjective p (areaRatioSq (stats B) (stats D)) e
  have hv := value_strictMono p (areaRatioSq (stats B) (stats D))
  rw [lower, upper, hv.le_iff_le, hv.le_iff_le, ← square_range hr]
  constructor
  · rintro ⟨M,hp,hm,he⟩
    rw [on_fibre p hb hm] at he
    exact ⟨_,(trace_range hb hn hd _).mp ⟨M,hp,hm,rfl⟩,hv.injective he⟩
  · rintro ⟨t,ht,hq⟩
    obtain ⟨M,hp,hm,htr⟩ := (trace_range hb hn hd t).mpr ht
    exact ⟨M,hp,hm, by rw [on_fibre p hb hm, htr, hq]⟩

/-- A map minimises the energy exactly at the least attainable distance
of the metric trace from 1 + ν. -/
theorem minimising_trace_iff {B D M : Cov2} (hb : B.PosDef) (hm : spread M B = D) :
    cost p M = lower p (stats B) (stats D) ↔
      |(Mᵀ * M).trace - (1 + p.ν)| =
        max 0 (|midpoint (stats B) (stats D) - (1 + p.ν)| - radius (stats B) (stats D)) := by
  rw [on_fibre p hb hm, lower, (value_strictMono p _).injective.eq_iff,
    ← sq_abs ((Mᵀ * M).trace - (1 + p.ν))]
  exact (sq_eq_sq₀ (abs_nonneg _) (le_max_left _ _))

/-- A positive prefactor and the shift of the quadratic do not change
which footprint pairs determine a unique energy. -/
theorem endpoints_eq_iff {B D N : Cov2} (hb : B.PosDef) (hn : 0 < N.det)
    (hd : spread N B = D) :
    lower p (stats B) (stats D) = upper p (stats B) (stats D) ↔
      (stats B).disc = 0 ∨ (stats D).disc = 0 := by
  have hr : 0 ≤ radius (stats B) (stats D) :=
    div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hb.det_pos.le)
  rw [lower, upper, (value_strictMono p _).injective.eq_iff,
    sq_eq_sq₀ (le_max_left _ _) (add_nonneg (abs_nonneg _) hr)]
  constructor
  · intro he
    have hz : radius (stats B) (stats D) = 0 := by
      have h := abs_nonneg (midpoint (stats B) (stats D) - (1 + p.ν))
      rcases max_choice (0 : ℝ)
          (|midpoint (stats B) (stats D) - (1 + p.ν)| - radius (stats B) (stats D)) with h' | h' <;>
        linarith
    apply (Optimisation.endpoints_eq_iff hb hn hd).mp
    have h := (Optimisation.oriented_range hb hn hd _).mp ⟨N,hn,hd,rfl⟩
    refine le_antisymm (h.1.trans h.2) ?_
    simp only [Optics.upper, Optics.lower, hz, add_zero, sub_zero,
      max_eq_right (abs_nonneg (_ : ℝ))]
    exact le_max_right _ _
  · intro h
    have hz : radius (stats B) (stats D) = 0 := by
      rcases h with h | h <;> simp [radius, h]
    rw [hz, sub_zero, add_zero, max_eq_right (abs_nonneg _)]

end DARC.Optimisation.Poisson
