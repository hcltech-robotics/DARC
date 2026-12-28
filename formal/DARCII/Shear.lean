import DARCII.Correspondence

/-!
# The unsheared normal is a real restriction

Here only, allow an unknown tangent component in the image of the unit
normal. Keep the same optical law for the tangent map and relief. Even
a fully known reference covariance with a nonzero mixed column then
admits a second step with exactly the same optical output.
-/

noncomputable section
open Matrix
namespace DARC.Optics.Signed
open DARC.Optics.Symmetry

/-- The first two columns still map the tangent plane into itself. -/
def withShear (M : Cov2) (s : ℝ) (d : Vec 2) : Cov3 :=
  !![M 0 0,M 0 1,d 0; M 1 0,M 1 1,d 1; 0,0,s]

theorem shear_det (M : Cov2) (s : ℝ) (d : Vec 2) :
    (withShear M s d).det = M.det * s := by
  simp [withShear,det_fin_three,det_fin_two]
  ring

def compensator (M : Cov2) (S : Cov3) : Vec 2 :=
  (2 / normalVar S) • (M *ᵥ mixedColumn S)

private def turn (b : Vec 2) (v : ℝ) := withShear (-1) 1 ((2/v) • b)

private theorem turn_preserves (C : Cov2) (b : Vec 2) {v : ℝ} (hv : v ≠ 0) :
    carry (turn b v) (assemble C b v) = assemble C b v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn,withShear,carry,assemble,mul_apply,Fin.sum_univ_succ] <;>
    field_simp <;> ring

private theorem turned (M : Cov2) (s : ℝ) (S : Cov3) :
    withShear (-M) s (compensator M S) =
    block M s * turn (mixedColumn S) (normalVar S) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [withShear,compensator,block,turn,mul_apply,mulVec,dotProduct,
      Fin.sum_univ_succ] <;> ring

theorem compensated_covariance (M : Cov2) (s : ℝ) {S : Cov3} (hs : S.PosDef) :
    carry (withShear (-M) s (compensator M S)) S = advanceCov M s S := by
  have h := turn_preserves (front S) (mixedColumn S) (normal_positive hs).ne'
  rw [reassemble hs] at h
  rw [turned, advanceCov]
  calc
    _ = carry (block M s) (carry (turn (mixedColumn S) (normalVar S)) S) := by
      simp only [carry, transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [h]

theorem shear_nonzero {M : Cov2} (hm : 0 < M.det) {S : Cov3}
    (hs : S.PosDef) (hb : mixedColumn S ≠ 0) : compensator M S ≠ 0 := by
  have hu : IsUnit M := by
    rw [isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hm.ne'
  have hi := mulVec_injective_of_isUnit hu
  have hn : M *ᵥ mixedColumn S ≠ 0 := fun he => hb (hi (he.trans (mulVec_zero M).symm))
  exact smul_ne_zero (div_ne_zero (by norm_num) (normal_positive hs).ne') hn

/-- Signed recovery can fail even with known S, known s, distinct tangent
maps of positive determinant, and all rays. This concerns the enlarged
model in which the normal can shear and the slope law remains tangential. -/
theorem free_shear_obstruction {M : Cov2} (hm : 0 < M.det) {s : ℝ} (ht : 0 < s)
    {S : Cov3} (hs : S.PosDef) (hb : mixedColumn S ≠ 0) (h : ℝ) (P : Cov2) :
    ∃ d : Vec 2, d ≠ 0 ∧ -M ≠ M ∧ 0 < (-M).det ∧ 0 < (withShear (-M) s d).det ∧
      carry (withShear (-M) s d) S = advanceCov M s S ∧
      roughness (-M) h P = roughness M h P := by
  have hn : (-M).det = M.det := by simp [det_fin_two]
  have hne : -M ≠ M := by
    intro e
    let g := liftMap M hm
    have hrev : g * halfTurn = g := mat_injective ((reverse_mat g).trans e)
    exact halfTurn_ne_one (mul_left_cancel (hrev.trans (mul_one g).symm))
  exact ⟨_,shear_nonzero hm hs hb,hne,hn.symm ▸ hm,
    by rw [shear_det,hn]; exact mul_pos hm ht,
    compensated_covariance M s hs,roughness_reversal hm h P⟩

end DARC.Optics.Signed
