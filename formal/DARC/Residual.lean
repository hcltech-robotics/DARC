import DARC

noncomputable section
open Matrix
namespace DARC
variable {N K : Type} [Fintype N] [Fintype K] {d : ℕ}

def stabilise (μ : Measure N) (X : Cloud d N) (Y : Cloud 3 N)
    (B : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) :=
  γ * residualSq μ (fit μ X Y B * X - Y)

theorem stabilise_nonneg (μ : Measure N) (X : Cloud d N) (Y : Cloud 3 N)
    (inv : InverseAt μ X) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ stabilise μ X Y inv.B γ := mul_nonneg hγ (residual_nonneg _ _)

theorem stabilise_affine (μ : Measure N) (X : Cloud d N) (A : Gradient d)
    (inv : InverseAt μ X) (γ : ℝ) : stabilise μ X (A * X) inv.B γ = 0 := by
  simp [stabilise, affine_exact, residualSq]

theorem residual_frame (μ : Measure N) (R : Cloud 3 N)
    (Q : VolumeGradient) (hq : Qᵀ * Q = 1) :
    residualSq μ (Q * R) = residualSq μ R := by
  have e : (Q * R)ᵀ * (Q * R) = Rᵀ * R := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hq, Matrix.one_mul]
  unfold residualSq
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (f := fun a i => μ.weight i * (R a i)^2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hi := congrArg (fun M : Matrix N N ℝ => M i i) e
  simpa only [mul_apply, transpose_apply, pow_two] using congrArg (μ.weight i * ·) hi

theorem stabilise_frame (μ : Measure N) (X : Cloud d N) (Y : Cloud 3 N)
    (inv : InverseAt μ X) (γ : ℝ) (Q : VolumeGradient) (hq : Qᵀ * Q = 1) :
    stabilise μ X (Q * Y) inv.B γ = stabilise μ X Y inv.B γ := by
  have e : fit μ X (Q * Y) inv.B * X - Q * Y = Q * (fit μ X Y inv.B * X - Y) := by
    simp only [fit, Matrix.mul_assoc, Matrix.mul_sub]
  unfold stabilise
  rw [e, residual_frame μ _ Q hq]

theorem stabilise_split (μ : Measure N) (s : Shares N K) (X : Cloud d N) (Y : Cloud 3 N)
    (inv : InverseAt μ X) (γ : ℝ) :
    stabilise (refineMeasure μ s) (copies K X) (copies K Y) inv.B γ =
      stabilise μ X Y inv.B γ := by
  unfold stabilise residualSq
  rw [split_fit]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact split_integral μ s (fun i => ((fit μ X Y inv.B * X - Y) a i)^2)

theorem stabilise_detect (μ : Measure N) (X : Cloud d N) (Y : Cloud 3 N)
    (inv : InverseAt μ X) {γ : ℝ} (hγ : 0 < γ) (i : N) (hi : 0 < μ.weight i)
    (a : Fin 3) (ha : (fit μ X Y inv.B * X) a i ≠ Y a i) :
    0 < stabilise μ X Y inv.B γ := by
  apply mul_pos hγ
  apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (μ.nonneg j) (sq_nonneg _))
  exact ⟨a, Finset.mem_univ _, Finset.sum_pos'
    (fun j _ => mul_nonneg (μ.nonneg j) (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos hi (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))⟩⟩

theorem invisible_mode (μ : Measure N) (X : Cloud d N) (inv : InverseAt μ X)
    (A : Gradient d) (U : Cloud 3 N) (hu : U * dualRows μ X = 0) (γ : ℝ) :
    stabilise μ X (A * X + U) inv.B γ = γ * residualSq μ U := by
  have he : fit μ X (A * X + U) inv.B = A := by
    unfold fit
    rw [Matrix.add_mul, hu, add_zero]
    exact affine_exact μ X inv A
  simp only [stabilise, he, sub_add_eq_sub_sub, sub_self, zero_sub,
    residualSq, Matrix.neg_apply, neg_sq]

end DARC