import DARC.Shell

noncomputable section
open Matrix
namespace DARC
variable {N K : Type} [Fintype N] [Fintype K]

-- The last three coefficients represent the two pure and one mixed second derivatives.
def liftChart (X : Cloud 2 N) : Cloud 5 N :=
  of fun a i => ![X 0 i, X 1 i, (X 0 i)^2 / 2, X 0 i * X 1 i, (X 1 i)^2 / 2] a

def secondForm (J : Gradient 5) : Fin 3 → ℝ := fun i =>
  director (J.col 0) (J.col 1) ⬝ᵥ J.col (![2,3,4] i)

def curvature (μ : Measure N) (X : Cloud 2 N) (Y : Cloud 3 N)
    (B : Matrix (Fin 5) (Fin 5) ℝ) :=
  secondForm (fit μ (liftChart X) Y B)

theorem quadratic_exact (μ : Measure N) (X : Cloud 2 N)
    (inv : InverseAt μ (liftChart X)) (J : Gradient 5) :
    curvature μ X (J * liftChart X) inv.B = secondForm J := by
  rw [curvature, affine_exact]

theorem curvature_frame (μ : Measure N) (X : Cloud 2 N) (Y : Cloud 3 N)
    (inv : InverseAt μ (liftChart X)) (Q : VolumeGradient) (hq : Qᵀ * Q = 1)
    (hd : Q.det = 1) : curvature μ X (Q * Y) inv.B = curvature μ X Y inv.B := by
  have e : fit μ (liftChart X) (Q * Y) inv.B = Q * fit μ (liftChart X) Y inv.B := by
    simp only [fit, Matrix.mul_assoc]
  unfold curvature
  rw [e]
  funext i
  let J := fit μ (liftChart X) Y inv.B
  change director (Q *ᵥ J.col 0) (Q *ᵥ J.col 1) ⬝ᵥ (Q *ᵥ J.col (![2,3,4] i)) = _
  rw [director_move Q hq hd, orth_dot Q hq]
  rfl

theorem curvature_split (μ : Measure N) (X : Cloud 2 N) (Y : Cloud 3 N)
    (inv : InverseAt μ (liftChart X)) (s : Shares N K) :
    curvature (refineMeasure μ s) (copies K X) (copies K Y) inv.B =
      curvature μ X Y inv.B := by
  exact congrArg secondForm (split_fit μ s (liftChart X) Y inv)

-- Isotropic illustrative density in a fixed orthonormal material chart.
def bend (k h : ℝ) (rest now : V3) : ℝ :=
  k * h^3 * ((now 0 - rest 0)^2 + 2 * (now 1 - rest 1)^2 + (now 2 - rest 2)^2)

theorem bend_nonneg {k h : ℝ} (hk : 0 ≤ k) (hh : 0 ≤ h) (r y : V3) :
    0 ≤ bend k h r y := by unfold bend; positivity

theorem bend_rest (k h : ℝ) (r : V3) : bend k h r r = 0 := by simp [bend]

theorem bend_thickness (k h t : ℝ) (r y : V3) :
    bend k (t*h) r y = t^3 * bend k h r y := by unfold bend; ring

theorem bend_objective (μ : Measure N) (X : Cloud 2 N) (Y : Cloud 3 N)
    (inv : InverseAt μ (liftChart X)) (Q : VolumeGradient) (hq : Qᵀ * Q = 1)
    (hd : Q.det = 1) (k h : ℝ) (r : V3) :
    bend k h r (curvature μ X (Q * Y) inv.B) = bend k h r (curvature μ X Y inv.B) := by
  rw [curvature_frame μ X Y inv Q hq hd]

theorem bend_split (μ : Measure N) (X : Cloud 2 N) (Y : Cloud 3 N)
    (inv : InverseAt μ (liftChart X)) (s : Shares N K) (k h : ℝ) (r : V3) :
    bend k h r (curvature (refineMeasure μ s) (copies K X) (copies K Y) inv.B) =
      bend k h r (curvature μ X Y inv.B) := by rw [curvature_split]

end DARC