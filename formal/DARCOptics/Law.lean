import DARCOptics.Certificate
import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# From the fitted map to a Gaussian probability law

These moments are integrals against the actual probability measure. Both
the affine material map and the camera use the same pushforward operation.
-/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory
namespace DARC.Optics

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Law (n : ℕ) := MeasureTheory.Measure (Vec n)

namespace Law
variable {n m : ℕ} (μ : Law n)

def centre : Vec n := fun i => ∫ x, x i ∂μ

def cov : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => covariance (fun x => x i) (fun x => x j) μ

def push (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) : Law m :=
  μ.map fun x => A *ᵥ x + b

private theorem measurable_affine (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) :
    Measurable fun x => A *ᵥ x + b :=
  ((continuous_const.matrix_mulVec continuous_id).add continuous_const).measurable

variable [IsGaussian μ]

theorem gaussian_push (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) :
    IsGaussian (push μ A b) := by
  let L := A.mulVecLin.toContinuousLinearMap
  have h : push μ A b = (μ.map L).map (fun y => y + b) := by
    rw [MeasureTheory.Measure.map_map (by fun_prop) L.continuous.measurable]
    rfl
  rw [h]
  infer_instance

private theorem component_mem (i : Fin n) : MemLp (fun x => x i) 2 μ :=
  IsGaussian.memLp_dual μ (ContinuousLinearMap.proj i) 2 (by simp)

private theorem row_integrable (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    Integrable (fun x => (A *ᵥ x) i) μ :=
  IsGaussian.integrable_dual μ ((ContinuousLinearMap.proj i).comp
    A.mulVecLin.toContinuousLinearMap)

theorem centre_push (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) :
    centre (push μ A b) = A *ᵥ centre μ + b := by
  ext i
  rw [centre, push, integral_map (measurable_affine A b).aemeasurable
    (continuous_apply i).aestronglyMeasurable]
  simp only [Pi.add_apply]
  rw [integral_add (row_integrable μ A i) (integrable_const _)]
  simp only [integral_const, measureReal_univ_eq_one, one_smul, mulVec, dotProduct, centre]
  rw [integral_finset_sum _ (fun j _ => ((component_mem μ j).const_mul (A i j)).integrable
    (by simp))]
  simp only [integral_const_mul]

theorem cov_push (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) :
    cov (push μ A b) = A * cov μ * Aᵀ := by
  ext i j
  change covariance (fun x => x i) (fun x => x j) (push μ A b) = _
  rw [push, covariance_map_fun (continuous_apply i).aestronglyMeasurable
    (continuous_apply j).aestronglyMeasurable
    (measurable_affine A b).aemeasurable]
  simp only [Pi.add_apply]
  rw [covariance_add_const_left (row_integrable μ A i),
      covariance_add_const_right (row_integrable μ A j)]
  simp only [mulVec, dotProduct]
  rw [covariance_fun_sum_fun_sum (fun k => (component_mem μ k).const_mul (A i k))
      (fun k => (component_mem μ k).const_mul (A j k))]
  simp only [covariance_mul_left, covariance_mul_right, mul_apply, transpose_apply,
    Finset.sum_mul, cov, of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

end Law

/-- The new physical centre is an input. The fitted gradient acts on offsets. -/
def move (μ : Law 3) (q : Splat) (F : ShellGradient) (s : ℝ) (y : V3) :=
  let A := map3 q.chart F s
  Law.push μ A (y - A *ᵥ Law.centre μ)

def projectLaw (μ : Law 3) (i : Fin 3) := Law.push μ (camera i) 0

def observe (μ : Law 3) : Views := fun i => Law.cov (projectLaw μ i)

theorem observe_eq (μ : Law 3) [IsGaussian μ] : observe μ = views (Law.cov μ) := by
  ext i : 1
  rw [observe, projectLaw, Law.cov_push, project]

theorem pushforward (μ : Law 3) [IsGaussian μ] (q : Splat) (hc : Law.cov μ = q.source)
    {F : ShellGradient} (hf : Regular F) {s : ℝ} (hs : 0 < s) (y : V3) :
    let ν := move μ q F s y
    IsGaussian ν ∧ Law.centre ν = y ∧ Law.cov ν = q.target F s ∧ (Law.cov ν).PosDef ∧
      ∀ i, IsGaussian (projectLaw ν i) ∧ Law.centre (projectLaw ν i) = camera i *ᵥ y ∧
        Law.cov (projectLaw ν i) = views (q.target F s) i ∧ (Law.cov (projectLaw ν i)).PosDef := by
  let ν := move μ q F s y
  haveI hν : IsGaussian ν := Law.gaussian_push μ _ _
  have hy : Law.centre ν = y := by
    simp only [ν, move, Law.centre_push]
    abel
  have hcov : Law.cov ν = q.target F s := by
    simp only [ν, move, Law.cov_push, hc]
    rfl
  have hpd : (Law.cov ν).PosDef := hcov.symm ▸ q.target_pd hf hs
  refine ⟨hν, hy, hcov, hpd, fun i => ⟨Law.gaussian_push ν _ _, ?_, ?_, ?_⟩⟩
  · rw [projectLaw, Law.centre_push, hy, add_zero]
  · rw [projectLaw, Law.cov_push, project, hcov]
  · rw [projectLaw, Law.cov_push, project]
    exact view_pd hpd i

/-- The reading used by the optimiser can be formed directly from projected laws. -/
theorem observed_matches (μ : Law 3) [IsGaussian μ] (q : Splat) (hc : Law.cov μ = q.source)
    {F : ShellGradient} (hf : Regular F) {s : ℝ} (hs : 0 < s) (y : V3) :
    (Reading.mk (readout (observe μ) q.normalVar)
      (readout (observe (move μ q F s y)) (q.normalVar * s^2))).matches F := by
  obtain ⟨hg, _, hcov, _, _⟩ := pushforward μ q hc hf hs y
  haveI : IsGaussian (move μ q F s y) := hg
  rw [observe_eq, observe_eq, hc, hcov]
  exact q.read_matches hf s

end DARC.Optics
