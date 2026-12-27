import DARCOptics.Orientation
import DARCOptics.Ambiguity

/-!
# Fixed material properties and changing highlights

A fixed local reflectance function rotates with the fitted frame. Its value
can change for fixed world directions, even without strain. A co-deforming
microscopic graph is a second, more specific constitutive assumption.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics

def mirror (F : ShellGradient) (l : V3) :=
  let n := director (F.col 0) (F.col 1)
  (2 * (n ⬝ᵥ l)) • n - l

theorem mirror_law {F : ShellGradient} (hf : Regular F) (l : V3) :
    let n := director (F.col 0) (F.col 1)
    mirror F l ⬝ᵥ mirror F l = l ⬝ᵥ l ∧ n ⬝ᵥ mirror F l = n ⬝ᵥ l ∧
      (∀ v, v ⬝ᵥ n = 0 → v ⬝ᵥ mirror F l = -(v ⬝ᵥ l)) := by
  have h := (director_properties hf).2.2
  simp only [mirror, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, h, dotProduct_comm l (director _ _)]
  refine ⟨by ring,by ring,fun v hv => ?_⟩
  rw [hv, mul_zero, zero_sub]

/-- Response for arbitrary invariant local material law b. The material
axes are the first tangent, its orthogonal complement and the normal. -/
def fixedResponse (b : V3 → V3 → ℝ) (F : ShellGradient) (l v : V3) :=
  b (localDir F l) (localDir F v)

theorem basis_rotates {R : VolumeGradient} (hr : Rᵀ * R = 1) (hd : R.det = 1)
    (F : ShellGradient) : basis (R * F) = R * basis F := by
  have hg : gram (R * F) = gram F := by
    rw [gram, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hr, Matrix.one_mul, gram]
  have hc (i : Fin 2) : (R * F).col i = R *ᵥ F.col i := rfl
  rw [basis, basis, frame, hc, hc, director_move R hr hd, ← mulVec_smul,
    ← triad_move, Matrix.mul_assoc, planar, hg]
  rfl

theorem fixed_rotation (b : V3 → V3 → ℝ) {R : VolumeGradient} (hr : Rᵀ * R = 1)
    (hd : R.det = 1) (F : ShellGradient) (l v : V3) :
    fixedResponse b (R * F) l v = fixedResponse b F (Rᵀ *ᵥ l) (Rᵀ *ᵥ v) := by
  simp only [fixedResponse, localDir, basis_rotates hr hd, transpose_mul, mulVec_mulVec]

theorem fixed_corotation (b : V3 → V3 → ℝ) {R : VolumeGradient} (hr : Rᵀ * R = 1)
    (hd : R.det = 1) (F : ShellGradient) (l v : V3) :
    fixedResponse b (R * F) (R *ᵥ l) (R *ᵥ v) = fixedResponse b F l v := by
  rw [fixed_rotation b hr hd, mulVec_mulVec, mulVec_mulVec, hr, one_mulVec, one_mulVec]

namespace Highlight

def tilt : VolumeGradient := !![4/5,0,3/5;0,1,0;-3/5,0,4/5]
def lamp : V3 := ![0,0,1]

theorem tilt_ortho : tiltᵀ * tilt = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tilt, mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem tilt_det : tilt.det = 1 := by
  rw [det_fin_three]
  change 4/5 * 1 * (4/5) - 4/5 * 0 * 0 - 0 * 0 * (4/5) + 0 * 0 * (-3/5) +
    3/5 * 0 * 0 - 3/5 * 1 * (-3/5) = (1:ℝ)
  norm_num

theorem flat_basis : basis flat = 1 := by
  have he : planar flat = 1 := by
    rw [planar, flat_gram]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [chol, Matrix.one_apply]
  have hx : flat.col 0 ⨯₃ flat.col 1 = lamp := by
    ext i
    fin_cases i <;> norm_num [lamp, flat, cross_apply, col] <;> rfl
  rw [basis, he, inv_one, block_one, Matrix.mul_one, frame, director, hx]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lamp, dotProduct, Fin.sum_univ_succ, triad, flat, col, Matrix.one_apply]

/-- The mirror direction changes at zero strain. -/
theorem glint_moves :
    elastic 1 (tilt * flat) = 0 ∧ mirror flat lamp = lamp ∧
      mirror (tilt * flat) lamp = ![24/25,0,7/25] := by
  have h : gram (tilt * flat) = 1 := by
    rw [gram, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc tiltᵀ, tilt_ortho,
      Matrix.one_mul]
    exact flat_gram
  have hn : director (flat.col 0) (flat.col 1) = lamp := by
    rw [← basis_normal flat_regular, flat_basis]
    ext i
    fin_cases i <;> simp [lamp, Matrix.col_apply]
  have hc (i : Fin 2) : (tilt * flat).col i = tilt *ᵥ flat.col i := rfl
  refine ⟨(elastic_zero_iff _).mpr h,?_,?_⟩
  · rw [mirror,hn]
    ext i
    fin_cases i <;> norm_num [lamp, dotProduct, Fin.sum_univ_succ]
  · rw [mirror,hc,hc,director_move tilt tilt_ortho tilt_det, hn]
    ext i
    fin_cases i <;> norm_num [lamp, tilt, mulVec, dotProduct, Fin.sum_univ_succ]

theorem stretch_basis : basis (flat * stretchAxis) = 1 := by
  have hg : gram (flat * stretchAxis) = !![4,0;0,1] := by
    rw [gram, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc flatᵀ, show flatᵀ * flat = 1 from flat_gram,
      Matrix.one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [stretchAxis, mul_apply, Fin.sum_univ_two]
  have h : Regular (flat * stretchAxis) := by
    apply regular_of_gram_pos
    rw [hg]
    norm_num [det_fin_two]
  have he : planar (flat * stretchAxis) = stretchAxis := by
    rw [planar, hg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [chol, stretchAxis, det_fin_two, show Real.sqrt 4 = 2 by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hn : director ((flat * stretchAxis).col 0) ((flat * stretchAxis).col 1) = lamp := by
    have e : (flat * stretchAxis).col 0 ⨯₃ (flat * stretchAxis).col 1 = ![0,0,2] := by
      ext i
      fin_cases i <;> norm_num [stretchAxis, flat, cross_apply, col, mul_apply, Fin.sum_univ_two] <;> rfl
    rw [director,e]
    ext i
    fin_cases i <;> norm_num [lamp, dotProduct, Fin.sum_univ_succ, show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have eq := basis_frame h 1
  rw [he, frame, hn] at eq
  have hB : IsUnit (block stretchAxis 1).det := by
    rw [block_det, stretchAxis_det]
    norm_num
  have hfr : triad ((flat * stretchAxis).col 0) ((flat * stretchAxis).col 1) ((1:ℝ) • lamp) =
      block stretchAxis 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [triad, col, flat, stretchAxis, block, lamp, mul_apply, Fin.sum_univ_two]
  rw [hfr] at eq
  have ep := congrArg (fun x => x * (block stretchAxis 1)⁻¹) eq
  simpa only [Matrix.mul_assoc, mul_nonsing_inv _ hB, Matrix.mul_one] using ep

/-- Exactly the same body motion gives two distinct predictions under
two different interpretations of a fixed material. -/
theorem fixed_or_attached (b : V3 → V3 → ℝ) (l v : V3)
    {P : Cov2} (hp : P.PosDef) (f : ℝ) :
    fixedResponse b (flat * stretchAxis) l v = fixedResponse b flat l v ∧
    normalReturn (roughness stretchAxis (1/2) P) f = 8 * normalReturn P f := by
  refine ⟨?_,double_area_gloss stretchAxis_det hp f⟩
  simp only [fixedResponse, localDir, stretch_basis, flat_basis]

/-- With old slope variance 1/16 on each axis, a fixed oblique
half-vector at slope (1/2,0) is much less likely after the same stretch.
Even a twofold increase in the other geometric factors cannot compensate. -/
theorem oblique_dimmer {k₀ k₁ : ℝ} (hk : 0 < k₀) (hb : k₁ ≤ 2 * k₀) :
    let P : Cov2 := (1/16 : ℝ) • (1 : Cov2)
    let p : Vec 2 := ![1/2,0]
    specularGain stretchAxis (1/2) P p p k₀ k₁ < 1 := by
  let P : Cov2 := (1/16 : ℝ) • (1 : Cov2)
  let p : Vec 2 := ![1/2,0]
  have hi : P⁻¹ = (16:ℝ) • (1 : Cov2) := by
    apply Matrix.inv_eq_right_inv
    dsimp only [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have he : (quad P p - quad P (pullSlope stretchAxis (1/2) p)) / 2 = -30 := by
    rw [quad, quad, hi]
    norm_num [p, pullSlope, stretchAxis, mulVec, dotProduct, Fin.sum_univ_two]
  change specularGain stretchAxis (1/2) P p p k₀ k₁ < 1
  rw [specularGain,he,stretchAxis_det, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_iff₀ (exp_pos _), one_mul]
  have h1 := (div_le_iff₀ hk).mpr hb
  linarith [Real.add_one_le_exp 30]

end Highlight
end DARC.Optics
