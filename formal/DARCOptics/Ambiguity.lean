import DARCOptics.Fibre
import DARCOptics.Minimal

/-!
# Two material maps with identical optics

This witness is realised on every certified linear stencil. The regular
affine fits differ, even though all detector pixels coincide for the same
centre, weight, normal stretch and reference covariance.
-/

noncomputable section
open Matrix
namespace DARC.Optics

def anisotropic : Cov2 := !![4,0;0,1]
def alternative : ShellGradient := !![0,-2;1/2,0;0,0]

theorem anisotropic_pd : anisotropic.PosDef := by
  have h : anisotropic = diagonal ![4,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

theorem alternative_regular : Regular alternative := by
  apply regular_of_gram_pos
  norm_num [alternative, gram, det_fin_two, mul_apply, Fin.sum_univ_succ]

theorem alternative_target (T : Chart) (v s : ℝ) :
    transported T anisotropic v alternative s = transported T anisotropic v flat s := by
  let R : Cov2 := !![0,-2;1/2,0]
  have hd : R.det = 1 := by norm_num [R, det_fin_two]
  have hp : R * anisotropic * Rᵀ = anisotropic := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [R, anisotropic, mul_apply, Fin.sum_univ_two,
      vecMul, dotProduct]
  have he : flat * R = alternative := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [flat, R, alternative, mul_apply, Fin.sum_univ_two]
  rw [← he]
  exact same_target _ _ _ _ _ hd hp

theorem ambiguity {N : Type} [Fintype N] (μ : DARC.Measure N)
    (X : Cloud 2 N) (inv : InverseAt μ X) (T : Chart) (v s w : ℝ) :
    let F := fit μ X (flat * X) inv.B
    let H := fit μ X (alternative * X) inv.B
    Regular F ∧ Regular H ∧ elastic 1 F = 0 ∧ elastic 1 H = 153 / 16 ∧
      lower (stats anisotropic) (stats (anisotropic * gram F)) = 0 ∧
      upper (stats anisotropic) (stats (anisotropic * gram F)) = 153 / 16 ∧
      ∀ i u, pixel w (transported T anisotropic v F s) i u =
        pixel w (transported T anisotropic v H s) i u := by
  dsimp only
  rw [affine_exact, affine_exact]
  refine ⟨flat_regular, alternative_regular, (elastic_zero_iff flat).mpr flat_gram,
    ?_, ?_, ?_, fun i u => by rw [alternative_target]⟩
  · norm_num [strain_identity, alternative, gram, det_fin_two, trace_fin_two,
      mul_apply, Fin.sum_univ_succ]
  all_goals
    have e : Real.sqrt 81 = 9 := by
      rw [show (81 : ℝ) = 9^2 from by norm_num, Real.sqrt_sq (by norm_num)]
    rw [flat_gram, Matrix.mul_one]
    norm_num [lower, upper, areaRatioSq, midpoint, radius, Stats.disc, stats,
      trace_fin_two, det_fin_two, anisotropic, e]

end DARC.Optics
