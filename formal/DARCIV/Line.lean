import DARCIV.Axis

/-! A representative of the unsigned pair computed from the first calibrated
record. Polarisation is performed on the measured forms, with no extra camera
and no arbitrary choice of eigenvector. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV


/-- Front spatial and calibrated angular forms, with signed positive area.
C,K are the reference forms, D,L the target forms. -/
structure Front where
  C : Cov2
  K : Cov2
  D : Cov2
  L : Cov2
  area : ℝ

namespace Front
def independent (f : Front) := (instrument f.C f.K).det ≠ 0
def fits (f : Front) (M : Cov2) := Joint.fits f.C f.K f.D f.L f.area M

def readNorm (f : Front) (b : Vec 2) (U : Cov2) :=
  b ⬝ᵥ (metricOfPair f.C f.K (spread U f.D) (spread U f.L)
    (U.det*f.area) *ᵥ b)

variable {f : Front} {M : Cov2}
theorem norm_correct (hc : f.C.PosDef) (hk : f.K.PosDef) (hi : f.independent)
    (hm : 0 < M.det) (h : f.fits M) (b : Vec 2) {U : Cov2} (hu : 0 < U.det) :
    f.readNorm b U = (U *ᵥ M *ᵥ b) ⬝ᵥ (U *ᵥ M *ᵥ b) := by
  have hu' : 0 < (U*M).det := by rw [det_mul]; positivity
  rw [readNorm,← h.2.1,← h.2.2,← h.1,spread_compose,spread_compose,← det_mul,
      metric_of_pair hu' hc hk hi,← mulVec_mulVec,dotProduct_mulVec,
      vecMul_transpose,mulVec_mulVec]

def shear : Cov2 := !![1,1;0,1]

/-- Recover (x²,xy,y²) of M b. -/
def squareData (f : Front) (b : Vec 2) : ℝ × ℝ × ℝ :=
  let n := f.readNorm b 1
  let xx := (f.readNorm b stretchAxis - n) / 3
  let yy := n - xx
  (xx,(f.readNorm b shear - n - yy)/2,yy)

theorem square_correct (hc : f.C.PosDef) (hk : f.K.PosDef) (hi : f.independent)
    (hm : 0 < M.det) (h : f.fits M) (b : Vec 2) :
    let v := M *ᵥ b
    f.squareData b = (v 0 ^ 2,v 0*v 1,v 1 ^ 2) := by
  have a : 0 < stretchAxis.det := by rw [stretchAxis_det]; norm_num
  have j : 0 < shear.det := by norm_num [shear,det_fin_two]
  have i : 0 < (1 : Cov2).det := by simp
  dsimp only [squareData]
  rw [norm_correct hc hk hi hm h b a,norm_correct hc hk hi hm h b i,
    norm_correct hc hk hi hm h b j,one_mulVec]
  generalize M *ᵥ b = v
  simp [shear,stretchAxis,dotProduct,mulVec,Fin.sum_univ_two]
  refine ⟨?_,?_,?_⟩ <;> ring

def chooseSign (r : ℝ × ℝ × ℝ) : Vec 2 :=
  if r.1 = 0 then ![0,√r.2.2] else ![√r.1,r.2.1/√r.1]

theorem sign_pair (v : Vec 2) :
    let d := chooseSign (v 0^2,v 0*v 1,v 1^2)
    d = v ∨ d = -v := by
  dsimp only [chooseSign]
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs]
  by_cases hx : v 0 = 0
  · rw [if_pos (by rw [hx]; norm_num)]
    rcases le_total 0 (v 1) with hy|hy
    · left
      ext i
      fin_cases i <;> simp [hx,abs_of_nonneg hy]
    · right
      ext i
      fin_cases i <;> simp [hx,abs_of_nonpos hy]
  · rw [if_neg (pow_ne_zero 2 hx)]
    rcases lt_or_gt_of_ne hx with hn|hp
    · right
      ext i
      fin_cases i <;> simp [abs_of_neg hn]
      field_simp
    · left
      ext i
      fin_cases i <;> simp [abs_of_pos hp,hx]

def representative (f : Front) (b : Vec 2) : Cov2 :=
  decode f.C f.D b (chooseSign (f.squareData b))

theorem representative_correct (hc : f.C.PosDef) (hk : f.K.PosDef)
    (hi : f.independent) (hm : 0 < M.det) (h : f.fits M)
    {b : Vec 2} (hb : b ≠ 0) :
    f.representative b = M ∨ f.representative b = -M := by
  rw [representative,square_correct hc hk hi hm h]
  rcases sign_pair (M *ᵥ b) with e|e
  · left
    exact decode_of_fit hc hm hb h.2.1 e.symm
  · right
    have hn : 0 < (-M).det := by
      rw [show (-M).det = M.det by simp [det_fin_two]]
      exact hm
    have eq : spread (-M) f.C = f.D := by
      simpa only [spread,transpose_neg,neg_mul,mul_neg,neg_neg] using h.2.1
    apply decode_of_fit hc hn hb eq
    rw [neg_mulVec]
    exact e.symm

end Front
end DARCIV
