import DARCIV.Gate

/-! A two-dimensional quadratic on a known circle is a constant plus
one squared linear reading. The direction of that reading is computed
in advance. The separate zero-pivot branch also covers a scalar form.
This is an exact identity, without a floating-point conditioning claim. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

open DARC.Optics.Symmetry

structure Form where
  a : ℝ
  b : ℝ
  d : ℝ

namespace Form
variable (q : Form)

def eval (v : Vec 2) := q.a*v 0^2 + 2*q.b*v 0*v 1 + q.d*v 1^2
def low := (q.a+q.d-√((q.a-q.d)^2+4*q.b^2))/2
def pick : Vec 2 := if q.a = q.low then ![0,1] else ![q.a-q.low,q.b]
def weight := if q.a = q.low then q.d-q.low else (q.a-q.low)⁻¹

theorem rank : (q.a-q.low)*(q.d-q.low) = q.b^2 := by
  unfold low
  have e := Real.sq_sqrt (by positivity : 0 ≤ (q.a-q.d)^2+4*q.b^2)
  linear_combination e/4

theorem live : q.pick ≠ 0 := by
  intro e
  unfold pick at e
  split at e
  · have m := congrFun e 1
    norm_num at m
  · rename_i h
    exact sub_ne_zero.mpr h (congrFun e 0)

theorem reduce (v : Vec 2) :
    q.eval v = q.low*(v ⬝ᵥ v) + q.weight*(q.pick ⬝ᵥ v)^2 := by
  have e := q.rank
  by_cases h : q.a = q.low
  · have b : q.b = 0 := sq_eq_zero_iff.mp (by simpa [h] using e.symm)
    rw [weight,pick,if_pos h,if_pos h]
    simp [eval,h,b,dotProduct,Fin.sum_univ_two]
    ring
  · rw [weight,pick,if_neg h,if_neg h]
    simp [eval,dotProduct,Fin.sum_univ_two]
    have hn := sub_ne_zero.mpr h
    field_simp
    linear_combination (v 1)^2 * e

end Form

namespace Side

def gramTrace (F : Cov2) := (Fᵀ * F).trace
def coefficients (X Y : Cov2) : Form :=
  ⟨gramTrace X,(Xᵀ*Y).trace,gramTrace Y⟩

theorem trace_expansion (X Y : Cov2) (v : Vec 2) :
    gramTrace (v 0 • X + v 1 • Y) = (coefficients X Y).eval v := by
  simp [gramTrace,Form.eval,coefficients,trace_fin_two,mul_apply,Fin.sum_univ_two]
  ring

def turn : Cov2 := !![0,-1;1,0]
def back (p : Reference) (A : Motion) := (adapted (front p.S) (direction p.S))⁻¹ * mat A
def form (p : Reference) (D : Cov2) (A : Motion) :=
  coefficients (chol D * back p A) (chol D * turn * back p A)

theorem turn_split (v : Vec 2) : adapted 1 v = v 0 • (1 : Cov2) + v 1 • turn := by
  rw [adapted_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn]

theorem trace_formula (p : Reference) (A : Motion) {v : Trial} (hv : v.regular)
    {D : Cov2} (hd : front (v.image p) = D) :
    gramTrace (v.M * mat A) =
      (form p D A).eval (whiten D (direction (v.image p))) := by
  have hp := front_pd (Trial.pd hv p)
  have eq : decode (front p.S) (front (v.image p)) (direction p.S)
      (direction (v.image p)) = v.M := decode_covariance p.pd p.live hv.1 hv.2
  rw [hd] at hp eq
  conv_lhs => rw [← eq]
  rw [decode,adapted_chol hp,turn_split,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
    Matrix.mul_smul,Matrix.mul_assoc _ _ (mat A),Matrix.add_mul,Matrix.smul_mul,
    Matrix.smul_mul,trace_expansion]
  rfl


/-- Physical tangent covector before Euclidean normalisation. -/
def aimVec (D : Cov2) (q : Form) := ((chol D)⁻¹)ᵀ *ᵥ q.pick

theorem aim_ne {D : Cov2} (hd : D.PosDef) (q : Form) : aimVec D q ≠ 0 := by
  apply map_nonzero _ q.live
  rw [det_transpose,det_nonsing_inv,Ring.inverse_eq_inv]
  exact inv_pos.mpr (tangent_factor hd).1

def axis (D : Cov2) (q : Form) : Axis :=
  if h : aimVec D q ≠ 0 then aim _ h else ⟨0,1,by norm_num⟩

theorem component {D : Cov2} (hd : D.PosDef) (q : Form) (b : Vec 2) :
    q.pick ⬝ᵥ whiten D b = len (aimVec D q) * (axis D q).component b := by
  have nz := aim_ne hd q
  have eq : q.pick ⬝ᵥ whiten D b = aimVec D q ⬝ᵥ b := by
    rw [whiten,dotProduct_mulVec,aimVec,←vecMul_transpose _ q.pick,transpose_transpose]
  rw [eq,axis,dif_pos nz]
  have h := len_pos nz
  simp [aim,Axis.component,dotProduct,Fin.sum_univ_two]
  field_simp

def value (p : Reference) (D : Cov2) (q : Form) (t : ℝ) :=
  q.low * p.r + q.weight * (len (aimVec D q)*t)^2

theorem read_trace (p : Reference) (A : Motion) {v : Trial} (hv : v.regular)
    {D : Cov2} (hd : front (v.image p) = D) :
    let q := form p D A
    value p D q ((axis D q).component (direction (v.image p))) = gramTrace (v.M * mat A) := by
  have pd : D.PosDef := hd ▸ front_pd (Trial.pd hv p)
  have r := invariant_radius p hv
  rw [hd] at r
  dsimp only
  rw [trace_formula p A hv hd,Form.reduce,component pd]
  unfold radiusSq at r
  rw [r]
  rfl

end Side
end DARCIV
