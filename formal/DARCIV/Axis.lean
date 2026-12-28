import DARCIV.Quadratic

/-! Choosing the azimuth of the tilt. The second detector axis is the
unchanged tangent direction. Angles are measured in a supplied oriented
material frame, not recovered from a photograph. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV


structure Axis where
  x : ℝ
  y : ℝ
  unit : x^2 + y^2 = 1

def len (b : Vec 2) := √(b 0 ^ 2 + b 1 ^ 2)

theorem len_pos {b : Vec 2} (hb : b ≠ 0) : 0 < len b := by
  apply Real.sqrt_pos.mpr
  by_contra! h
  have e : b 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (b 1)])
  have f : b 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (b 0)])
  apply hb
  ext i
  fin_cases i <;> assumption

theorem len_sq (b : Vec 2) : len b ^ 2 = b 0 ^ 2 + b 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

def aim (b : Vec 2) (hb : b ≠ 0) : Axis :=
  ⟨b 0 / len b,b 1 / len b,by
    rw [div_pow,div_pow,← add_div,← len_sq]
    exact div_self (pow_ne_zero _ (len_pos hb).ne')⟩

theorem map_nonzero {M : Cov2} (hm : 0 < M.det) {b : Vec 2} (hb : b ≠ 0) :
    M *ᵥ b ≠ 0 := by
  intro e
  apply hb
  apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hm.ne'))
  rw [e,mulVec_zero]

namespace Axis
variable (u : Axis)

def component (b : Vec 2) := u.x*b 0 + u.y*b 1

theorem best {b : Vec 2} (hb : b ≠ 0) :
    (aim b hb).component b = len b := by
  have h := len_pos hb
  simp only [component,aim]
  field_simp
  nlinarith [len_sq b]

theorem bounded (b : Vec 2) : |u.component b| ≤ len b := by
  have e : (u.component b)^2 + (u.y*b 0-u.x*b 1)^2 = len b ^ 2 := by
    rw [component,len_sq]
    linear_combination (b 0 ^ 2 + b 1 ^ 2) * u.unit
  have h : 0 ≤ len b := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (u.y*b 0-u.x*b 1),sq_abs (u.component b)]

def R : Cov2 := !![u.y,u.x;-u.x,u.y]
theorem R_det : u.R.det = 1 := by
  simp [R,det_fin_two]
  nlinarith [u.unit]

theorem orthogonal : u.Rᵀ * u.R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R,mul_apply,Fin.sum_univ_two] <;>
    nlinarith [u.unit]

def pose : Pose where
  axes := block u.R 1
  origin := 0
  ortho := by
    rw [block_transpose,block_mul,u.orthogonal,one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block]
  oriented := by rw [block_det,u.R_det,one_mul]

def rotate (p : Pose) : Pose where
  axes := p.axes * u.pose.axes
  origin := p.origin
  ortho := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc p.axesᵀ,p.ortho,
      Matrix.one_mul,u.pose.ortho]
  oriented := by rw [det_mul,p.oriented,u.pose.oriented,one_mul]

def detector (d : Detector) (a : Tilt) : Detector :=
  ⟨oblique (u.rotate d.pose) a,d.pitch,d.pos⟩

theorem change_frame (p : Pose) (S : Cov3) :
    localCov (u.rotate p) S = localCov u.pose (localCov p S) := by
  simp only [localCov,rotate,transpose_mul,Matrix.mul_assoc]

theorem spatial (S : Cov3) :
    front (localCov u.pose S) = spread u.Rᵀ (front S) := by
  have h : localCov u.pose S = advanceCov u.Rᵀ 1 S := by
    simp only [localCov,pose,advanceCov,carry,block_transpose,transpose_transpose]
  rw [h,front_advance]

theorem channel (S : Cov3) :
    (localCov u.pose S) 1 2 = u.component (mixedColumn S) := by
  simp [localCov,pose,component,mixedColumn,R,block,mul_apply,Fin.sum_univ_succ]

def residual (a : Tilt) (D F : Cov2) := F 0 1 - a.c * spread u.Rᵀ D 0 1

theorem measured (a : Tilt) {S : Cov3} (hS : S.PosDef) :
    u.residual a (front S) (tilted a (localCov u.pose S)) =
      a.t * u.component (mixedColumn S) := by
  have hr : (localCov u.pose S).PosDef := u.pose.rotated_pd hS
  rw [residual,(tilted_entries a hr).2,← u.spatial,u.channel]
  change a.c * (localCov u.pose S) 0 1 + _ - a.c * (localCov u.pose S) 0 1 = _
  ring

/-- Realised as four registered rays in a specific calibrated detector. -/
theorem raw_measured (d : Detector) (a : Tilt) {S : Cov3} (hS : S.PosDef)
    {w : ℝ} (hw : 0 < w) (y : V3) :
    let cam := u.detector d a
    u.residual a (d.read (d.raw w S y)) (cam.read (cam.raw w S y)) =
      a.t * u.component (mixedColumn (localCov d.pose S)) := by
  dsimp only
  rw [d.exact hS hw,(u.detector d a).exact hS hw]
  change u.residual a (front (localCov d.pose S))
    ((oblique (u.rotate d.pose) a).footprint S) = _
  rw [oblique_footprint,u.change_frame]
  exact u.measured a (d.pose.rotated_pd hS)

theorem transported (a : Tilt) (p : Reference) {v : Trial} (h : v.regular) :
    u.residual a (front (v.image p)) (tilted a (localCov u.pose (v.image p))) =
      a.t * v.s * u.component (v.M *ᵥ mixedColumn p.S) := by
  rw [u.measured a (Trial.pd h p),Trial.image,mixed_advance]
  simp only [component,Pi.smul_apply,smul_eq_mul]
  ring

/-- At a fixed tilt and scale the two predicted residuals are opposite.
Maximise their difference in this off-diagonal channel alone. -/
theorem optimal_separation (a : Tilt) (s : ℝ) {b : Vec 2} (hb : b ≠ 0) :
    |2 * a.t * s * u.component b| ≤ |2 * a.t * s * (aim b hb).component b| := by
  rw [best hb,abs_mul,abs_mul (2*a.t*s) (len b),abs_of_nonneg (len_pos hb).le]
  exact mul_le_mul_of_nonneg_left (u.bounded b) (abs_nonneg _)

end Axis
end DARCIV
