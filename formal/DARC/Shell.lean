import DARC
import Mathlib.LinearAlgebra.CrossProduct

noncomputable section
open Matrix
namespace DARC
abbrev V3 := Fin 3 → ℝ

def triad (u v w : V3) : VolumeGradient := (Matrix.of ![u,v,w])ᵀ
def director (u v : V3) : V3 :=
  (Real.sqrt ((u ⨯₃ v) ⬝ᵥ (u ⨯₃ v)))⁻¹ • (u ⨯₃ v)

theorem cross_sq_pos {u v : V3} (h : LinearIndependent ℝ ![u,v]) :
    0 < (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) := by
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp (crossProduct_ne_zero_iff_linearIndependent.mpr h)))

theorem director_properties {u v : V3} (h : LinearIndependent ℝ ![u,v]) :
    u ⬝ᵥ director u v = 0 ∧ v ⬝ᵥ director u v = 0 ∧
    director u v ⬝ᵥ director u v = 1 := by
  have hp := cross_sq_pos h
  simp only [director, dotProduct_smul, dot_self_cross, dot_cross_self, mul_zero,
    smul_dotProduct, smul_eq_mul, true_and]
  rw [← mul_assoc, ← mul_inv, ← pow_two, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem triad_det (u v w : V3) : (triad u v w).det = w ⬝ᵥ (u ⨯₃ v) := by
  rw [triad, det_transpose, triple_product_permutation, triple_product_eq_det]
  rfl

theorem triad_move (Q : VolumeGradient) (u v w : V3) :
    Q * triad u v w = triad (Q *ᵥ u) (Q *ᵥ v) (Q *ᵥ w) := by
  ext i j
  fin_cases j <;> rfl

theorem orth_dot (Q : VolumeGradient) (hq : Qᵀ * Q = 1) (u v : V3) :
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
  rw [← vecMul_transpose Q u, ← dotProduct_mulVec, mulVec_mulVec, hq, one_mulVec]

theorem cross_move (Q : VolumeGradient) (hq : Qᵀ * Q = 1) (hd : Q.det = 1) (u v : V3) :
    (Q *ᵥ u) ⨯₃ (Q *ᵥ v) = Q *ᵥ (u ⨯₃ v) := by
  apply dotProduct_eq
  intro w
  obtain ⟨z,rfl⟩ : ∃ z, Q *ᵥ z = w :=
    ⟨Qᵀ *ᵥ w, by rw [mulVec_mulVec, Matrix.mul_eq_one_comm.mp hq, one_mulVec]⟩
  rw [dotProduct_comm, ← triad_det, ← triad_move, det_mul, hd, one_mul,
    triad_det, orth_dot Q hq, dotProduct_comm]

theorem director_move (Q : VolumeGradient) (hq : Qᵀ * Q = 1) (hd : Q.det = 1) (u v : V3) :
    director (Q *ᵥ u) (Q *ᵥ v) = Q *ᵥ director u v := by
  unfold director
  rw [cross_move Q hq hd, orth_dot Q hq, mulVec_smul]

-- Consistently oriented orthonormal reference chart.
structure Chart where
  a : V3
  b : V3
  ortho : (triad a b (director a b))ᵀ * triad a b (director a b) = 1
  oriented : (triad a b (director a b)).det = 1

def Chart.basis (T : Chart) := triad T.a T.b (director T.a T.b)
def completeShell (T : Chart) (u v : V3) (s : ℝ) :=
  triad u v (s • director u v) * T.basisᵀ

theorem completion_columns (T : Chart) (u v : V3) (s : ℝ) :
    completeShell T u v s * T.basis = triad u v (s • director u v) := by
  unfold completeShell
  rw [Matrix.mul_assoc, show T.basisᵀ * T.basis = 1 from T.ortho, Matrix.mul_one]

theorem completion_rigid (T : Chart) (Q : VolumeGradient) (hq : Qᵀ * Q = 1)
    (hd : Q.det = 1) : completeShell T (Q *ᵥ T.a) (Q *ᵥ T.b) 1 = Q := by
  rw [completeShell, one_smul, director_move Q hq hd, ← triad_move, Matrix.mul_assoc,
    show triad T.a T.b (director T.a T.b) * T.basisᵀ = 1 from Matrix.mul_eq_one_comm.mp T.ortho,
    Matrix.mul_one]

theorem completion_positive (T : Chart) {u v : V3} (h : LinearIndependent ℝ ![u,v])
    {s : ℝ} (hs : 0 < s) : 0 < (completeShell T u v s).det := by
  have hp := cross_sq_pos h
  rw [completeShell, det_mul, det_transpose, show T.basis.det = 1 from T.oriented,
    mul_one, triad_det, smul_dotProduct, director, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  exact mul_pos hs (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp)) hp)

theorem shell_covariance_pd (T : Chart) {u v : V3} (h : LinearIndependent ℝ ![u,v])
    {s : ℝ} (hs : 0 < s) (S : VolumeGradient) (hp : S.PosDef) :
    (completeShell T u v s * S * (completeShell T u v s)ᵀ).PosDef := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (completion_positive T h hs).ne')
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hp.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hu)

theorem completion_tangents (T : Chart) (F : ShellGradient) (s : ℝ) :
    let A := completeShell T (F.col 0) (F.col 1) s
    A *ᵥ T.a = F.col 0 ∧ A *ᵥ T.b = F.col 1 ∧
      A *ᵥ director T.a T.b = s • director (F.col 0) (F.col 1) := by
  have he := completion_columns T (F.col 0) (F.col 1) s
  exact ⟨congrArg (fun M => Matrix.col M 0) he, congrArg (fun M => Matrix.col M 1) he,
    congrArg (fun M => Matrix.col M 2) he⟩

end DARC
