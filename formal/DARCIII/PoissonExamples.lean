import DARCIII.Poisson

/-!
# Pulling a uniformly compressed sheet

The map from rest initially halves both lengths. A pull doubles one
length after an arbitrary in-plane turn. Specifying the two left Gram
matrices retains every possible turn.
-/

noncomputable section
open Matrix
namespace DARC.Optimisation.Poisson
open Optics

variable (p : Material)

private theorem left_gram_cost (N : Cov2) : cost p N = density p (N * Nᵀ) := by
  rw [cost, completed_square, completed_square, trace_mul_comm Nᵀ N,
    det_mul, det_mul, mul_comm (Nᵀ).det N.det]

private theorem half_start_pos {A : Cov2} (hA : A * Aᵀ = !![1/4,0;0,1/4]) :
    0 < cost p A := by
  have hp : 0 < 1 + p.ν := by linarith [p.lower_bound]
  have hm : 0 < 1 - p.ν := by linarith [p.upper_bound]
  have he : cost p A = scale p * (9 * (1 + p.ν) / (8 * (1 - p.ν))) := by
    rw [left_gram_cost, hA, completed_square, value]
    congr 1
    norm_num [trace_fin_two, det_fin_two]
    field_simp
    ring
  rw [he]
  exact mul_pos (scale_pos p) (by positivity)

/-- The fraction of the starting energy left after the pull. -/
theorem half_compression_ratio {A N : Cov2} (hA : A * Aᵀ = !![1/4,0;0,1/4])
    (hN : N * Nᵀ = !![1,0;0,1/4]) :
    cost p N / cost p A = 1 / (2 * (1 + p.ν)) := by
  apply (div_eq_iff (half_start_pos p hA).ne').mpr
  have hp : 0 < 1 + p.ν := by linarith [p.lower_bound]
  have hm : 0 < 1 - p.ν := by linarith [p.upper_bound]
  rw [left_gram_cost, left_gram_cost, hN, hA, completed_square, completed_square]
  norm_num [value, trace_fin_two, det_fin_two]
  field_simp
  ring

/-- The pull adds energy precisely below the threshold −1/2. -/
theorem half_compression_increase_iff {A N : Cov2} (hA : A * Aᵀ = !![1/4,0;0,1/4])
    (hN : N * Nᵀ = !![1,0;0,1/4]) :
    cost p A < cost p N ↔ p.ν < -1 / 2 := by
  have hd : 0 < 2 * (1 + p.ν) := by linarith [p.lower_bound]
  calc
    cost p A < cost p N ↔ 1 < cost p N / cost p A := by
      rw [lt_div_iff₀ (half_start_pos p hA), one_mul]
    _ ↔ p.ν < -1 / 2 := by
      rw [half_compression_ratio p hA hN, lt_div_iff₀ hd]
      constructor <;> intro h <;> linarith

end DARC.Optimisation.Poisson
