import DARCIV.Geometry

/-! Known initial spatial covariance, unknown positive bulk stretch. One
additional view gives two explicit candidate lifts, before any angular test.
The off-diagonal element of the target footprint need not vanish. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV


structure Reference where
  S : Cov3
  pd : S.PosDef
  live : mixedColumn S ≠ 0

def Reference.r (p : Reference) := radiusSq (front p.S) (direction p.S)

theorem Reference.positive (p : Reference) : 0 < p.r :=
  radius_pos (front_pd p.pd) (mt (direction_zero_iff p.pd).mp p.live)

@[ext] structure Trial where
  M : Cov2
  s : ℝ

def Trial.regular (v : Trial) := 0 < v.M.det ∧ 0 < v.s
def Trial.image (v : Trial) (p : Reference) := advanceCov v.M v.s p.S

theorem Trial.pd {v : Trial} (h : v.regular) (p : Reference) :
    (v.image p).PosDef := advance_pd h.1 h.2 p.pd

def Reference.inverse (p : Reference) (T : Cov3) : Trial :=
  ⟨materialMap p.S T, readStretch p.S T⟩

theorem Reference.inverse_image (p : Reference) {v : Trial} (h : v.regular) :
    p.inverse (v.image p) = v := by
  exact Trial.ext (decode_covariance p.pd p.live h.1 h.2) (stretch_advance p.pd v.M h.2)

theorem invariant_radius (p : Reference) {v : Trial} (h : v.regular) :
    radiusSq (front (v.image p)) (direction (v.image p)) = p.r := by
  rw [Trial.image,front_advance,direction_advance _ h.2,radius_transport (front_pd p.pd) h.1]
  rfl

def metricValue (D : Cov2) (x y : ℝ) :=
  D⁻¹ 0 0 * x^2 + (D⁻¹ 0 1 + D⁻¹ 1 0)*x*y + D⁻¹ 1 1 * y^2

theorem radius_identity3 {T : Cov3} (h : T.PosDef) :
    radiusSq (front T) (direction T) * normalVar T =
      metricValue (front T) (T 0 2) (T 1 2) := by
  rw [radius_formula (front_pd h),direction,mulVec_smul,smul_dotProduct,dotProduct_smul]
  have hv := normal_positive h
  have hh : 0 < √(normalVar T) := Real.sqrt_pos.mpr hv
  have hp : (√(normalVar T))⁻¹ * (√(normalVar T))⁻¹ * normalVar T = 1 := by
    rw [← pow_two,inv_pow,Real.sq_sqrt hv.le,inv_mul_cancel₀ hv.ne']
  simp only [smul_eq_mul]
  rw [← mul_assoc,mul_right_comm _ _ (normalVar T),hp,one_mul]
  simp [mixedColumn,metricValue,dotProduct,mulVec,Fin.sum_univ_two]
  ring

/-- D is the front footprint and F is the first extra footprint. -/
structure Record where
  src : Reference
  a : Tilt
  D : Cov2
  F : Cov2

namespace Record
variable (z : Record)

def fits (v : Trial) :=
  v.regular ∧ front (v.image z.src) = z.D ∧ tilted z.a (v.image z.src) = z.F

def y := (z.F 0 1 - z.a.c*z.D 0 1) / z.a.t

def depth (x : ℝ) :=
  (z.F 0 0 - z.a.c^2*z.D 0 0 - 2*z.a.c*z.a.t*x)/z.a.t^2

def lift (x : ℝ) := z.src.inverse (assemble z.D ![x,z.y] (z.depth x))

/-- Coefficients after multiplying by the positive invariant r. -/
def qa := z.a.t^2 * z.D⁻¹ 0 0
def qb := 2*z.a.c*z.a.t*z.src.r +
  z.a.t^2*(z.D⁻¹ 0 1+z.D⁻¹ 1 0)*z.y
def qc := z.a.t^2*z.D⁻¹ 1 1*z.y^2 + z.src.r*(z.a.c^2*z.D 0 0 - z.F 0 0)
def disc := z.qb^2 - 4*z.qa*z.qc
def high := (-z.qb + √z.disc) / (2*z.qa)
def low := (-z.qb - √z.disc) / (2*z.qa)

variable {z} {v : Trial}

theorem read_y (h : z.fits v) : z.y = (v.image z.src) 1 2 := by
  have t := (tilted_entries z.a (Trial.pd h.1 z.src)).2
  rw [y,← h.2.2,← h.2.1,t]
  change (_ - z.a.c * (v.image z.src) 0 1) / z.a.t = _
  exact (div_eq_iff z.a.sin_ne).mpr (by ring)

theorem read_depth (h : z.fits v) :
    z.depth ((v.image z.src) 0 2) = normalVar (v.image z.src) := by
  have t := (tilted_entries z.a (Trial.pd h.1 z.src)).1
  rw [depth,← h.2.2,← h.2.1,t]
  change (_ - z.a.c^2 * (v.image z.src) 0 0 - _) / _ = (v.image z.src) 2 2
  exact (div_eq_iff (pow_ne_zero _ z.a.sin_ne)).mpr (by ring)

theorem lift_recovers (h : z.fits v) : z.lift ((v.image z.src) 0 2) = v := by
  rw [lift,read_y h,read_depth h,← h.2.1]
  change z.src.inverse (assemble _ (mixedColumn (v.image z.src)) _) = _
  rw [reassemble (Trial.pd h.1 z.src),z.src.inverse_image h.1]

theorem leading_pos (h : z.fits v) : 0 < z.qa := by
  have hd : z.D.PosDef := h.2.1 ▸ front_pd (Trial.pd h.1 z.src)
  have h0 : 0 < z.D⁻¹ 0 0 := by
    simpa [dotProduct,mulVec,Fin.sum_univ_two] using hd.inv.2 ![1,0] (by simp)
  exact mul_pos (sq_pos_of_ne_zero z.a.sin_ne) h0

theorem quadratic (h : z.fits v) :
    let x := (v.image z.src) 0 2
    z.qa*x^2 + z.qb*x + z.qc = 0 := by
  have e := radius_identity3 (Trial.pd h.1 z.src)
  rw [invariant_radius z.src h.1,h.2.1,← read_y h,← read_depth h] at e
  have g := (div_eq_iff (pow_ne_zero 2 z.a.sin_ne)).mp
    (show (z.F 0 0 - z.a.c^2*z.D 0 0 - 2*z.a.c*z.a.t*((v.image z.src) 0 2))/z.a.t^2 =
      normalVar (v.image z.src) from read_depth h)
  rw [read_depth h,metricValue] at e
  dsimp only [qa,qb,qc]
  linear_combination -z.a.t^2 * e - z.src.r * g

theorem square_identity (h : z.fits v) :
    (2*z.qa*((v.image z.src) 0 2) + z.qb)^2 = z.disc := by
  unfold disc
  linear_combination 4*z.qa*(quadratic h)

theorem roots (h : z.fits v) :
    (v.image z.src) 0 2 = z.high ∨ (v.image z.src) 0 2 = z.low := by
  have e := congrArg Real.sqrt (square_identity h)
  rw [Real.sqrt_sq_eq_abs] at e
  have pos := leading_pos h
  have ne : 2*z.qa ≠ 0 := by positivity
  rcases le_total 0 (2*z.qa*((v.image z.src) 0 2) + z.qb) with hp|hn
  · rw [abs_of_nonneg hp] at e
    left
    rw [high,eq_div_iff ne]
    linarith
  · rw [abs_of_nonpos hn] at e
    right
    rw [low,eq_div_iff ne]
    linarith

theorem two_lifts (h : z.fits v) : v = z.lift z.high ∨ v = z.lift z.low := by
  rcases roots h with a|b
  · exact Or.inl ((lift_recovers h).symm.trans (congrArg z.lift a))
  · exact Or.inr ((lift_recovers h).symm.trans (congrArg z.lift b))

end Record
end DARCIV
