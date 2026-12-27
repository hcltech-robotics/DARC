import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! DARC. Finite material quadrature and local linear mechanics over ℝ.
    Columns are material neighbours. No rendered quantities enter the fit. -/
noncomputable section
open scoped BigOperators Matrix
namespace DARC

variable {N K : Type} [Fintype N] [Fintype K]

structure Measure (N : Type) where
  weight : N → ℝ
  nonneg : ∀ i, 0 ≤ weight i

def integrate (μ : Measure N) (f : N → ℝ) : ℝ :=
  ∑ i, μ.weight i * f i

theorem integrate_nonneg (μ : Measure N) (f : N → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ integrate μ f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (hf i)

theorem mass_pos (μ : Measure N) (ρ : N → ℝ) (hρ : ∀ i, 0 < ρ i)
    (active : ∃ i, 0 < μ.weight i) : 0 < integrate μ ρ := by
  obtain ⟨i, hi⟩ := active
  exact Finset.sum_pos' (fun j _ => mul_nonneg (μ.nonneg j) (hρ j).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (hρ i)⟩

def shellMass (area : Measure N) (ρ h : N → ℝ) :=
  integrate area (fun i => ρ i * h i)

def solidMass (volume : Measure N) (ρ : N → ℝ) := integrate volume ρ

theorem shellMass_pos (area : Measure N) (ρ h : N → ℝ)
    (hr : ∀ i, 0 < ρ i) (hh : ∀ i, 0 < h i) (ha : ∃ i, 0 < area.weight i) :
    0 < shellMass area ρ h :=
  mass_pos area _ (fun i => mul_pos (hr i) (hh i)) ha

structure Shares (N K : Type) [Fintype K] where
  frac : N → K → ℝ
  nonneg : ∀ i k, 0 ≤ frac i k
  normalized : ∀ i, ∑ k, frac i k = 1

def refineMeasure (μ : Measure N) (s : Shares N K) : Measure (N × K) where
  weight p := μ.weight p.1 * s.frac p.1 p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) (s.nonneg p.1 p.2)

theorem split_integral (μ : Measure N) (s : Shares N K) (f : N → ℝ) :
    integrate (refineMeasure μ s) (fun p => f p.1) = integrate μ f := by
  unfold integrate
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ k, μ.weight i * s.frac i k * f i) = μ.weight i * f i
  rw [← Finset.sum_mul, ← Finset.mul_sum, s.normalized, mul_one]

theorem split_mass (μ : Measure N) (s : Shares N K) (ρ : N → ℝ) :
    solidMass (refineMeasure μ s) (fun p => ρ p.1) = solidMass μ ρ :=
  split_integral μ s ρ

variable {d : ℕ}
abbrev Cloud (d : ℕ) (N : Type) := Matrix (Fin d) N ℝ
abbrev Gradient (d : ℕ) := Matrix (Fin 3) (Fin d) ℝ
abbrev ShellGradient := Gradient 2
abbrev VolumeGradient := Gradient 3

-- X contains rest offsets in material coordinates. Y contains spatial offsets.
def dualRows (μ : Measure N) (X : Cloud d N) : Matrix N (Fin d) ℝ :=
  Matrix.of fun j a => μ.weight j * X a j

def moment (μ : Measure N) (X : Cloud d N) := X * dualRows μ X

-- Explicit two-sided inverse certificate, avoiding any convention at singular M.
structure InverseAt (μ : Measure N) (X : Cloud d N) where
  B : Matrix (Fin d) (Fin d) ℝ
  left : B * moment μ X = 1
  right : moment μ X * B = 1

def fromDet (μ : Measure N) (X : Cloud d N) (h : (moment μ X).det ≠ 0) :
    InverseAt μ X where
  B := (moment μ X)⁻¹
  left := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)
  right := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)

def fit (μ : Measure N) (X : Cloud d N) (Y : Cloud 3 N)
    (B : Matrix (Fin d) (Fin d) ℝ) : Gradient d :=
  Y * dualRows μ X * B

theorem affine_exact (μ : Measure N) (X : Cloud d N) (inv : InverseAt μ X)
    (A : Gradient d) : fit μ X (A * X) inv.B = A := by
  unfold fit
  rw [Matrix.mul_assoc A X, Matrix.mul_assoc A, show X * dualRows μ X = moment μ X from rfl,
    inv.right, Matrix.mul_one]

theorem affine_of_det (μ : Measure N) (X : Cloud d N)
    (h : (moment μ X).det ≠ 0) (A : Gradient d) :
    fit μ X (A * X) (moment μ X)⁻¹ = A :=
  affine_exact μ X (fromDet μ X h) A

theorem translated_exact (μ : Measure N) (P C : Cloud d N) (T : Cloud 3 N)
    (inv : InverseAt μ (P - C)) (A : Gradient d) :
    fit μ (P - C) ((A * P + T) - (A * C + T)) inv.B = A := by
  have e : (A * P + T) - (A * C + T) = A * (P - C) := by
    rw [Matrix.mul_sub]
    abel
  rw [e]
  exact affine_exact μ (P - C) inv A

theorem normal_equation (μ : Measure N) (X : Cloud d N) (Y : Cloud 3 N)
    (inv : InverseAt μ X) :
    (fit μ X Y inv.B * X - Y) * dualRows μ X = 0 := by
  rw [Matrix.sub_mul, Matrix.mul_assoc (fit μ X Y inv.B) X]
  change Y * dualRows μ X * inv.B * moment μ X - Y * dualRows μ X = 0
  rw [Matrix.mul_assoc (Y * dualRows μ X), inv.left, Matrix.mul_one, sub_self]

def copies (K : Type) (X : Cloud d N) : Cloud d (N × K) :=
  Matrix.of fun a p => X a p.1

theorem split_cross {m : ℕ} (μ : Measure N) (s : Shares N K)
    (X : Cloud d N) (Y : Cloud m N) :
    copies K Y * dualRows (refineMeasure μ s) (copies K X) = Y * dualRows μ X := by
  ext a b
  simp only [Matrix.mul_apply, copies, dualRows, Matrix.of_apply]
  have h := split_integral μ s (fun i => Y a i * X b i)
  unfold integrate at h
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

theorem split_moment (μ : Measure N) (s : Shares N K) (X : Cloud d N) :
    moment (refineMeasure μ s) (copies K X) = moment μ X :=
  split_cross μ s X X

def splitInverse (μ : Measure N) (s : Shares N K) (X : Cloud d N)
    (inv : InverseAt μ X) : InverseAt (refineMeasure μ s) (copies K X) where
  B := inv.B
  left := by rw [split_moment]; exact inv.left
  right := by rw [split_moment]; exact inv.right

theorem split_fit (μ : Measure N) (s : Shares N K) (X : Cloud d N)
    (Y : Cloud 3 N) (inv : InverseAt μ X) :
    fit (refineMeasure μ s) (copies K X) (copies K Y) inv.B = fit μ X Y inv.B := by
  unfold fit
  rw [split_cross]

def residualSq (μ : Measure N) (R : Cloud 3 N) : ℝ :=
  ∑ a, ∑ i, μ.weight i * (R a i)^2

theorem residual_nonneg (μ : Measure N) (R : Cloud 3 N) :
    0 ≤ residualSq μ R :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (μ.nonneg i) (sq_nonneg _)

theorem orthogonal_row (μ : Measure N) (X : Cloud d N) (R : Cloud 3 N)
    (h : R * dualRows μ X = 0) (D : Gradient d) (a : Fin 3) :
    ∑ i, μ.weight i * R a i * (D * X) a i = 0 := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  calc
    _ = D a b * (R * dualRows μ X) a b := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [dualRows, Matrix.of_apply]
      ring
    _ = 0 := by rw [h]; simp

theorem pythagoras (μ : Measure N) (X : Cloud d N) (R : Cloud 3 N)
    (h : R * dualRows μ X = 0) (D : Gradient d) :
    residualSq μ (R + D * X) = residualSq μ R + residualSq μ (D * X) := by
  unfold residualSq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hz := orthogonal_row μ X R h D a
  calc
    _ = (∑ i, μ.weight i * (R a i)^2) + (∑ i, μ.weight i * ((D * X) a i)^2) +
        2 * (∑ i, μ.weight i * R a i * (D * X) a i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.add_apply]
      ring
    _ = _ := by rw [hz, mul_zero, add_zero]

theorem least_squares (μ : Measure N) (X : Cloud d N) (Y : Cloud 3 N)
    (inv : InverseAt μ X) (A : Gradient d) :
    residualSq μ (fit μ X Y inv.B * X - Y) ≤ residualSq μ (A * X - Y) := by
  have e : A * X - Y =
      fit μ X Y inv.B * X - Y + (A - fit μ X Y inv.B) * X := by
    rw [Matrix.sub_mul]
    abel
  rw [e, pythagoras μ X _ (normal_equation μ X Y inv)]
  exact le_add_of_nonneg_right (residual_nonneg _ _)

def strain (F : Gradient d) := Fᵀ * F - (1 : Matrix (Fin d) (Fin d) ℝ)
def elastic (k : ℝ) (F : Gradient d) : ℝ :=
  k * ∑ a, ∑ b, (strain F a b)^2

theorem elastic_nonneg (k : ℝ) (hk : 0 ≤ k) (F : Gradient d) : 0 ≤ elastic k F :=
  mul_nonneg hk (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem rigid_zero (k : ℝ) (F : Gradient d) (h : Fᵀ * F = 1) :
    elastic k F = 0 := by simp [elastic, strain, h]

theorem objective (Q : VolumeGradient) (h : Qᵀ * Q = 1) (F : Gradient d) :
    strain (Q * F) = strain F := by
  unfold strain
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, h, Matrix.one_mul]

theorem frame_energy (μ : Measure N) (X : Cloud d N) (Y : Cloud 3 N)
    (inv : InverseAt μ X) (Q : VolumeGradient) (h : Qᵀ * Q = 1) (k : ℝ) :
    elastic k (fit μ X (Q * Y) inv.B) = elastic k (fit μ X Y inv.B) := by
  have e : fit μ X (Q * Y) inv.B = Q * fit μ X Y inv.B := by
    simp only [fit, Matrix.mul_assoc]
  rw [e]
  unfold elastic
  simp only [objective Q h]

theorem total_nonneg (μ : Measure N) (k : N → ℝ) (hk : ∀ i, 0 ≤ k i)
    (F : N → Gradient d) : 0 ≤ integrate μ (fun i => elastic (k i) (F i)) :=
  integrate_nonneg μ _ (fun i => elastic_nonneg _ (hk i) _)

-- Quadratic growth relative to the inertial prediction on active degrees of freedom.
theorem inertial_bound (mass r2 : N → ℝ) (c m E : ℝ)
    (hc : 0 ≤ c) (hm : ∀ i, m ≤ mass i) (hr : ∀ i, 0 ≤ r2 i) (he : 0 ≤ E) :
    c * m * (∑ i, r2 i) ≤ c * (∑ i, mass i * r2 i) + E := by
  rw [mul_assoc, Finset.mul_sum]
  apply le_add_of_le_of_nonneg _ he
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hm i) (hr i)) hc

-- A shell maps intrinsic 2D covariance to 3D. A full ambient covariance needs
-- a separately supplied 3D map, including its through-thickness response.
theorem transport_psd (F : Gradient d) (S : Matrix (Fin d) (Fin d) ℝ)
    (h : S.PosSemidef) : (F * S * Fᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    h.mul_mul_conjTranspose_same F

end DARC
