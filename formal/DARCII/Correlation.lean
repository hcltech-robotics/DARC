import DARCII.Decoder

/-!
# A signed channel in a full three-dimensional extinction covariance

The normal component of a point is measured along an externally oriented
normal. The mixed column can be nonzero even for a centred Gaussian.
Its normalisation removes an unknown positive normal stretch. This
stretch is independent of the microscopic relief scale in Part I.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics.Signed
open DARC.Optics.Symmetry

abbrev Cov3 := VolumeGradient

def front (S : Cov3) : Cov2 := views S 0
def mixedColumn (S : Cov3) : Vec 2 := ![S 0 2, S 1 2]
def normalVar (S : Cov3) : ℝ := S 2 2
def direction (S : Cov3) : Vec 2 := (√(normalVar S))⁻¹ • mixedColumn S

def assemble (C : Cov2) (b : Vec 2) (v : ℝ) : Cov3 :=
  !![C 0 0, C 0 1, b 0; C 1 0, C 1 1, b 1; b 0, b 1, v]

theorem front_pd {S : Cov3} (hs : S.PosDef) : (front S).PosDef := view_pd hs 0

theorem normal_positive {S : Cov3} (hs : S.PosDef) : 0 < normalVar S := by
  simpa [normalVar, dotProduct, mulVec, Fin.sum_univ_succ] using
    hs.2 ![0,0,1] (by simp)

theorem symmetric_entry {S : Cov3} (hs : S.PosDef) (i j : Fin 3) : S j i = S i j := by
  simpa only [star_trivial] using hs.isHermitian.apply i j

theorem reassemble {S : Cov3} (hs : S.PosDef) :
    assemble (front S) (mixedColumn S) (normalVar S) = S := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact symmetric_entry hs _ _

theorem direction_zero_iff {S : Cov3} (hs : S.PosDef) :
    direction S = 0 ↔ mixedColumn S = 0 :=
  smul_eq_zero_iff_right (inv_ne_zero (Real.sqrt_pos.mpr (normal_positive hs)).ne')

theorem zero_iff_block {S : Cov3} (hs : S.PosDef) :
    mixedColumn S = 0 ↔ S = block (front S) (normalVar S) := by
  constructor
  · intro h
    calc
      S = assemble (front S) (mixedColumn S) (normalVar S) := (reassemble hs).symm
      _ = _ := by rw [h]; rfl
  · intro e
    rw [e]
    ext i
    fin_cases i <;> rfl

/-- The physical update in oriented local coordinates. -/
def advanceCov (M : Cov2) (s : ℝ) (S : Cov3) := carry (block M s) S

theorem advance_pd {M : Cov2} {s : ℝ} {S : Cov3}
    (hm : 0 < M.det) (hs : 0 < s) (hp : S.PosDef) : (advanceCov M s S).PosDef :=
  carry_pd hp (by rw [block_det]; exact mul_pos hm hs)

theorem front_advance (M : Cov2) (s : ℝ) (S : Cov3) :
    front (advanceCov M s S) = spread M (front S) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [front, views, axes, advanceCov, carry, block, spread, mul_apply, vecMul, dotProduct, Fin.sum_univ_succ] <;>
    ring

theorem mixed_advance (M : Cov2) (s : ℝ) (S : Cov3) :
    mixedColumn (advanceCov M s S) = s • (M *ᵥ mixedColumn S) := by
  ext i
  fin_cases i <;>
    simp [mixedColumn, advanceCov, carry, block, mul_apply, mulVec, vecMul, dotProduct,
      Fin.sum_univ_succ] <;> ring

theorem normal_advance (M : Cov2) (s : ℝ) (S : Cov3) :
    normalVar (advanceCov M s S) = s^2 * normalVar S := by
  simp [normalVar, advanceCov, carry, block, mul_apply, vecMul, dotProduct, Fin.sum_univ_succ]
  ring

/-- Positive normal stretch cancels, including when it is not known to the observer. -/
theorem direction_advance (M : Cov2) {s : ℝ} (hs : 0 < s) (S : Cov3) :
    direction (advanceCov M s S) = M *ᵥ direction S := by
  rw [direction, normal_advance, mixed_advance, direction, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hs.le, _root_.mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hs.ne',
    mul_one, mulVec_smul]

def readStretch (S T : Cov3) := √(normalVar T) / √(normalVar S)

theorem stretch_advance {S : Cov3} (hp : S.PosDef) (M : Cov2) {s : ℝ} (hs : 0 < s) :
    readStretch S (advanceCov M s S) = s := by
  rw [readStretch, normal_advance, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le,
    mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (normal_positive hp)).ne']

theorem decode_covariance {S : Cov3} (hp : S.PosDef) (hb : mixedColumn S ≠ 0)
    {M : Cov2} (hm : 0 < M.det) {s : ℝ} (hs : 0 < s) :
    let T := advanceCov M s S
    decode (front S) (front T) (direction S) (direction T) = M := by
  exact decode_of_fit (front_pd hp) hm (mt (direction_zero_iff hp).mp hb)
    (front_advance M s S).symm (direction_advance M hs S).symm

/-- A block-diagonal spatial model loses the sign in the entire 3D covariance,
so adding cameras cannot distinguish the two maps in that model. -/
theorem zero_mixed_reversal {S : Cov3} (hp : S.PosDef) (hb : mixedColumn S = 0)
    (M : Cov2) (s : ℝ) : advanceCov (-M) s S = advanceCov M s S := by
  rw [(zero_iff_block hp).mp hb]
  simp only [advanceCov, carry, block_transpose, block_mul, transpose_neg, neg_mul, mul_neg, neg_neg]

/-- Converse for a regular positive step, with no isotropy assumption. -/
theorem reversal_iff {S : Cov3} (hp : S.PosDef) {M : Cov2} (hm : 0 < M.det)
    {s : ℝ} (hs : 0 < s) :
    advanceCov (-M) s S = advanceCov M s S ↔ mixedColumn S = 0 := by
  constructor
  · intro e
    have h := congrArg direction e
    rw [direction_advance _ hs, direction_advance _ hs] at h
    by_contra nz
    have impossible : -M = M := signed_tag hm (Or.inr rfl)
      (mt (direction_zero_iff hp).mp nz) h
    have z : M = 0 := by
      ext i j
      have he := congrArg (fun A : Cov2 => A i j) impossible
      change -(M i j) = M i j at he
      change M i j = 0
      linarith
    simp [z] at hm
  · intro hb
    exact zero_mixed_reversal hp hb M s

end DARC.Optics.Signed
